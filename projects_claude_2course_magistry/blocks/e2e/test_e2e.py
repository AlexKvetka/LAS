"""Positive control: the stitched run must reproduce the published November numbers."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / 'contracts'), str(HERE)]
import replay
import run
import live

# model: (typechecks, equivalent) from E2_run2_report.md and E2_equiv_prove_report.md
PUBLISHED = {'stepfun-7b': (6, 4, 2), 'atf-8b': (6, 6, 3),
             'claude-sonnet': (8, 7, 5), 'claude-haiku': (8, 7, 5)}


def chain(model):
    config = {str(i): [sys.executable, str(HERE / 'replay.py'), str(i), model] for i in range(1, 7)}
    return run.run(replay.article(), config)['steps']


def test_published_numbers():
    for model, expected in PUBLISHED.items():
        rows = chain(model)
        assert len(rows) == len(replay.steps())
        assert all(r['status'] and (r['lost_at'] or r['status'] in {'closed_by_library', 'refuted'})
                   for r in rows)
        typed = sum(bool(a['lean']) and a['lean']['outcome'] == 'accepted' for r in rows for a in r['attempts'])
        closed = sum(r['status'] == 'closed_by_library' for r in rows)
        assert (typed, sum(r['meaning_checked'] for r in rows), closed) == expected, model
        s08 = next(r for r in rows if r['id'].endswith('/S08_suf'))
        if model == 'stepfun-7b':
            assert (s08['lost_at'], s08['reason']) == (5, 'strict_different')
        else:
            assert s08['meaning_checked'] and s08['lost_at'] is None
            assert s08['status'] == 'refuted' and 'REFUTE_S08' in s08['proof']


def test_saved_refutation_requires_selected_statement():
    model = 'claude-sonnet'
    step = f'{replay.DOC}/S08_suf'
    row = dict(step_id=step, attempt_id=f'{step}/{model}', lean_type='False', context=[])
    assert next(replay.block6([row], model))['status'] == 'abstain'
    task = replay.harness()[0]['REFUTE_S08']
    assert task['statement'] == f'¬ ({replay.references()["S08_suf"]})'


def test_live_split_links_only_the_whole_matching_reference():
    docs = live.article()
    rows = list(live.split(docs))
    assert [r['reference_name'] for r in rows if 'reference_name' in r] == ['inputs.yaml#D01_stable']
    for row in rows:
        start, end = row['span']
        assert docs[0]['text'][start:end] == row['text']
