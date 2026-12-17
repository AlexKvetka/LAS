"""Replay of November 2HDM artifacts as blocks 1-6 (a stitched run, not a live one).

replay.py <block> <model>   JSONL stdin -> JSONL stdout
"""
import json
import sys
from functools import lru_cache
from pathlib import Path

import yaml

LAS = Path('/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks')
E2 = LAS / 'las_v2/e2'
HARNESS = LAS / 'las_v2/lean_cache'
DOC = 'source:hep-ph0605184v2'
KINDS = {'definition': 'definition', 'imported_premise': 'assumption', 'computation': 'derivation'}


@lru_cache
def steps():
    return yaml.safe_load((LAS / '20years/v2_steps.yaml').read_text())['steps']


@lru_cache
def inputs():
    return yaml.safe_load((E2 / 'inputs.yaml').read_text())


def load(path):
    return json.loads(path.read_text())


@lru_cache
def references():
    return {s['id']: s['ref_lean'] for s in inputs()['steps']}


@lru_cache
def candidates(model):
    name = model.removeprefix('claude-').split('-')[0]
    return {c['step_id']: c for c in load(E2 / f'candidates_{name}.json')}


@lru_cache
def harness():
    tasks = load(HARNESS / 'harness2_kernel/tasks_run1.json')
    results = load(HARNESS / 'harness2_out/out/results.json')
    return ({r['id']: r for r in tasks}, {r['id']: r for r in results})


def article():
    """Glued manual quotes of Sect. 4, NOT the article text itself."""
    return [dict(doc_id=DOC, text='\n'.join(s['text_span'] for s in steps()),
                 file=str(LAS / '20years/v2_steps.yaml'), name='hep-ph/0605184v2 Sect.4',
                 evidence='manual split v2_steps.yaml')]


def ident(row):
    return row['step_id'].rsplit('/', 1)[-1]


def abstain(key, value, reason):
    return {key: value, 'status': 'abstain', 'reason': reason}


def block1(rows, model):
    refs = {s['id'] for s in inputs()['steps']}
    offset = 0
    for s in steps():
        end = offset + len(s['text_span'])
        yield dict(step_id=f"{DOC}/{s['id']}", doc_id=DOC, span=[offset, end], text=s['text_span'],
                   kind=KINDS.get(s['kind'], 'claim'),
                   reference_name=f"inputs.yaml#{s['id']}" if s['id'] in refs else None)
        offset = end + 1


def block2(rows, model):
    # No article notation CLI is available; archived translators had no notation table.
    for r in rows:
        yield dict(step_id=r['step_id'], symbols=[])


def block3(rows, model):
    data = inputs()
    prepared = {s['id']: s['contexts'] for s in data['steps']}
    texts = data['meta']['contexts']
    for r in rows:
        if ident(r) not in prepared:
            yield abstain('step_id', r['step_id'], 'no_context_prepared')
            continue
        yield dict(step_id=r['step_id'], context=[
            dict(name=n, type=texts[n], docstring='', source='manual inputs.yaml', rank=i)
            for i, n in enumerate(prepared[ident(r)], 1)])


def block4(rows, model):
    found = candidates(model)
    original = {s['id']: s['text_span'] for s in steps()}
    for r in rows:
        step = ident(r)
        c = found.get(step)
        if c is None:
            yield abstain('step_id', r['step_id'], 'no_saved_translation')
            continue
        # The original prompts used a curated claim and manual context for that claim.
        text = ' '.join(original[step].split())
        if ' '.join(r['text'].split()) not in (text, text.strip('«»')):
            yield abstain('step_id', r['step_id'], 'saved_translation_input_mismatch')
            continue
        # tokens=0 where the old run did not record them (Claude)
        yield dict(step_id=r['step_id'], attempt_id=f"{r['step_id']}/{model}",
                   lean_type=c['lean_statement'] or None, tokens=c.get('gen_tokens') or 0,
                   evidence=f'E2:candidates:{model}:manual_context')


def split_attempt(attempt_id):
    step, model = attempt_id.rsplit('/', 1)
    return step.rsplit('/', 1)[-1], model


def block5(rows, model):
    checked = {(r['step_id'], r['model']): r for n in (1, 2) for r in load(E2 / f'run{n}_out/out/results.json')}
    tasks, results = harness()
    for r in rows:
        key = split_attempt(r['attempt_id'])
        res = checked.get(key)
        if res is None:
            yield abstain('attempt_id', r['attempt_id'], 'no_saved_typecheck')
            continue
        candidate = candidates(model).get(key[0])
        if key[1] != model or candidate is None or candidate['lean_statement'] != r['lean_type']:
            yield abstain('attempt_id', r['attempt_id'], 'saved_typecheck_input_mismatch')
            continue
        eq = f'EQ_{key[0]}_{model}'
        task = tasks.get(eq, {})
        matches = (task.get('statement') == r['lean_type'] and
                   task.get('ref_statement') == references().get(key[0]) and
                   r['reference_name'] == f'inputs.yaml#{key[0]}')
        ok = results.get(eq, {}).get('ok') if matches else None
        strict = 'unknown' if ok is None or not res['elaborates'] else ok
        yield dict(attempt_id=r['attempt_id'], typechecks=res['elaborates'], errors=res['errors'],
                   strict_equivalent=strict, judge='none')


def block6(rows, model, live=False):
    tasks, saved = harness()
    for r in rows:
        step, chosen_model = split_attempt(r['attempt_id'])
        ref = references().get(step)
        eq = f'EQ_{step}_{chosen_model}'
        task = tasks.get(eq, {})
        # Saved proofs are of the REFERENCE; usable only through a proved equivalence.
        if (chosen_model != model or r['attempt_id'].rpartition('/')[0] != r['step_id']
                or ref is None or task.get('statement') != r['lean_type']
                or task.get('ref_statement') != ref or not saved.get(eq, {}).get('ok')):
            yield abstain('step_id', r['step_id'], 'proof_not_attempted')
            continue
        refutation = tasks.get('REFUTE_S08', {})
        if (step == 'S08_suf' and saved.get('REFUTE_S08', {}).get('ok')
                and refutation.get('statement') == f'¬ ({ref})' and refutation.get('proof', '').strip()):
            yield dict(step_id=r['step_id'], status='refuted',
                       proof=f"harness2:REFUTE_S08 + {eq}\n{refutation['proof']}")
            continue
        pr = f'PR_{step}'
        done = saved.get(pr, {}).get('ok', False)
        # Preserve the historical control; live transfer requires the exact checked proposition.
        if live and tasks.get(pr, {}).get('statement') != ref:
            done = False
        yield dict(step_id=r['step_id'], status='closed_by_library' if done else 'unproven',
                   proof=f'harness2:{pr} + {eq}' if done else None)


if __name__ == '__main__':
    number, model = sys.argv[1], sys.argv[2]
    received = [json.loads(line) for line in sys.stdin]
    kwargs = {'live': True} if number == '6' and '--live' in sys.argv[3:] else {}
    for row in globals()[f'block{number}'](received, model, **kwargs):
        print(json.dumps(row, ensure_ascii=False))
