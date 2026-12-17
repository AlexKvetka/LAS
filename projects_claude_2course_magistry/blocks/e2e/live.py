"""Offline splitter adapter and fixed-step search audit for the 2HDM run."""
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'contracts'))
import replay
import run
from contracts import assess, jsonl

SPLIT = HERE.parent / 'split/split.py'
ARTICLE = SPLIT.parent / 'data/raw/hep-ph_0605184v2/main.tex'
SEARCH = [sys.executable, '-B', str(HERE.parent / 'search/search.py')]
SPLITTER = [sys.executable, '-B', str(Path(__file__).resolve())]
REF_NAMES = {
    'PotentialParameters': 'TwoHiggsDoublet.PotentialParameters',
    'PotentialIsStable': 'TwoHiggsDoublet.PotentialIsStable',
    'potential': 'TwoHiggsDoublet.potential',
    'massTermReduced': 'TwoHiggsDoublet.massTermReduced',
    'quarticTermReduced': 'TwoHiggsDoublet.quarticTermReduced',
    'TwoHiggsDoublet': 'TwoHiggsDoublet',
    'EuclideanSpace': 'EuclideanSpace',
    'Fin': 'Fin',
}
SOLVER_NAMES = {
    'potentialIsStable_iff_exists_forall_forall_reduced', 'potentialIsStable_of_strong',
    'quarticTermReduced_nonneg_of_potentialIsStable',
    'massTermReduced_pos_of_quarticTermReduced_zero_potentialIsStable',
    'forall_reduced_exists_not_potentialIsStable',
}
IDENTIFIERS = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")


def article():
    tex = ARTICLE.read_text(encoding='utf-8', errors='replace')
    section = r'\section{Stability}' + tex.split(r'\section{Stability}', 1)[1].split(r'\section', 1)[0]
    section = re.sub(r'(?m)^[ \t]*%.*\n', '', section)
    section = re.sub(r'(?<!\\)%.*', '', section)
    return [dict(doc_id=replay.DOC, text=section.strip(), file=str(ARTICLE),
                 name='hep-ph/0605184v2 Sect.4', evidence='local LaTeX, full Sect. 4 including 4.1')]


def split(rows):
    """Keep live boundaries. Link a saved reference only for a unique whole-step text match."""
    generated = run.command([sys.executable, '-B', str(SPLIT)], rows)
    expected = {' '.join(s['text_span'].strip('«»').split()): s['id'] for s in replay.steps()
                if s['id'] in replay.references()}
    texts = [' '.join(row.get('text', '').split()) for row in generated]
    for row, text in zip(generated, texts):
        if text in expected and texts.count(text) == 1:
            step = expected[text]
            row = dict(row, step_id=f'{row["doc_id"]}/{step}', reference_name=f'inputs.yaml#{step}')
        yield row


def coverage(source, out):
    """Measure explicit constant names in ref_lean after retrieval."""
    assess(3, source, out)
    contexts = {replay.ident(row): row.get('context', []) for row in out}
    audit = []
    for step, statement in replay.references().items():
        tokens = set(re.findall(r'[A-Za-z_][A-Za-z_0-9]*', statement))
        needed = {name for token, name in REF_NAMES.items() if token in tokens}
        context = contexts.get(step, [])
        found = needed.intersection(entry['name'] for entry in context)
        texts = [entry[field] for entry in context for field in ('name', 'type', 'docstring')]
        mentioned = set(IDENTIFIERS.findall('\n'.join(texts)))
        solvers = SOLVER_NAMES.intersection(name.rsplit('.', 1)[-1] for name in mentioned)
        compact = lambda text: ''.join(text.replace('TwoHiggsDoublet.', '').split())
        target = compact(statement)
        matches = [entry['name'] for entry in context
                   if any(target in compact(entry[field]) for field in ('type', 'docstring'))]
        audit.append(dict(step=step, needed=sorted(needed), found=sorted(found),
                          missing=sorted(needed - found), mentioned=sorted(needed & mentioned),
                          verbatim_matches=matches, solver_mentions=sorted(solvers), context=context))
    return audit


if __name__ == '__main__':
    print(jsonl(split([json.loads(line) for line in sys.stdin])), end='')
