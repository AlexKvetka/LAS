"""Validate control results, then score paired P50 attempts."""
import argparse
from collections import Counter
from pathlib import Path
import random
from statistics import mean

from build import ARMS, BLOCKS, HERE, OUT, p11, write


def batches(rows, out):
    out.mkdir(parents=True, exist_ok=True)
    header = {'physlib_commit': p11.PHYS_REV, 'rows': rows}
    strict = {**header, 'prelude': (BLOCKS / 'p28/prelude.lean').read_text()}
    for name, batch in [('lean', header), ('strict', strict)]:
        write(out / f'{name}_batch.json', {**batch, 'batch_id': p11.digest(batch)})


def statement(task, key, answer):
    return dict(id=key, name=task['name'], file=task['file'],
                original=task['lean_type'], lean_type=answer)


def control_rows(tasks):
    donors = sorted(tasks, key=lambda r: (len(r['lean_type']), r['id']))
    rows = []
    for i, task in enumerate(tasks, 1):
        donor = next(r for r in donors if r['area'] != task['area'])
        rows.extend((statement(task, f'own-{i:02d}', task['lean_type']),
                     {**statement(task, f'foreign-{i:02d}', donor['lean_type']),
                      'donor': donor['id']}))
    return rows


def results(folder):
    lean = p11.read_json(folder / 'lean_batch.json')
    accepted = p11.checked_results(p11.read_json(folder / 'lean/results.json'), lean,
                                   {row['id']: row for row in lean['rows']})
    strict = p11.read_json(folder / 'strict_batch.json')
    result = p11.read_json(folder / 'strict/summary.json')
    if (result['failure'] or any(result[key] != strict[key]
                                  for key in ('batch_id', 'physlib_commit'))):
        raise ValueError('Strict check failed or used a different batch')
    expected = {r['id']: r for r in strict['rows']}
    verdicts = p11.by_id(result['results'], expected, 'strict result')
    if (verdicts.keys() != accepted.keys() or verdicts.keys() != expected.keys()
            or any(r['verdict'] not in ('эквивалентно', 'не установлено')
                   for r in verdicts.values())):
        raise ValueError('Incomplete or invalid strict results')
    return {k: {'accepted': r['accepted'],
                'strict': verdicts[k]['verdict'] == 'эквивалентно',
                'lean_errors': r['errors'], 'strict_reason': verdicts[k]['reason']}
            for k, r in accepted.items()}


def eligibility(tasks, controls):
    expected = {f'{kind}-{i:02d}' for i in range(1, len(tasks) + 1) for kind in ('own', 'foreign')}
    if controls.keys() != expected:
        raise ValueError('Control results do not cover the selected tasks')
    if any(r['strict'] for k, r in controls.items() if k.startswith('foreign-')):
        raise ValueError('A foreign reference passed strict equivalence')
    return {task['id']: {'eligible': own['accepted'] and own['strict'],
                         'own': own, 'foreign': controls[f'foreign-{i:02d}']}
            for i, task in enumerate(tasks, 1) for own in [controls[f'own-{i:02d}']]}


def prepare_answers(out, answers_root):
    plan = p11.read_json(out / 'plan.json')
    tasks = {r['id']: r for r in p11.read_json(out / 'tasks.json')}
    verified_controls(out, list(tasks.values()))
    manifest = p11.read_json(out / 'shards/manifest.json')
    answers = {}
    for variant in manifest.values():
        for slug, expected in variant['shards'].items():
            path = answers_root / slug / 'answers.jsonl'
            checked = p11.checked_answers(p11.read_jsonl(path),
                                         {k: {'prompt_id': v} for k, v in expected.items()})
            if checked.keys() != expected.keys() or any(r.get('output_tokens') is None for r in checked.values()):
                raise ValueError(f'{slug}: missing model answer or generation failed')
            answers.update(checked)
    batches([statement(tasks[row['task_id']], row['id'], answers[row['id']]['lean_type'])
             for row in plan], out / 'answers')


def verified_controls(out, tasks, *, freeze=False):
    expected = control_rows(tasks)
    if any(p11.read_json(out / 'controls' / f'{check}_batch.json')['rows'] != expected
           for check in ('lean', 'strict')):
        raise ValueError('Controls do not match the selected tasks and reference answers')
    validated = eligibility(tasks, results(out / 'controls'))
    frozen = out / 'eligibility.json'
    if freeze and not frozen.exists():
        write(frozen, validated)
    elif not frozen.exists() or p11.read_json(frozen) != validated:
        raise ValueError('Missing or changed pre-generation control decisions')
    return validated


def difference(values, draws=10000):
    if not values:
        return dict(pairs=0, delta=None, ci95=None)
    rng = random.Random(0)
    sample = sorted(mean(rng.choices(values, k=len(values))) for _ in range(draws))
    return dict(pairs=len(values), delta=mean(values),
                ci95=[sample[round(q * (draws - 1))] for q in (0.025, 0.975)])


def summarize(tasks, plan, gate, answers):
    planned = {(r['task_id'], r['arm']): r['id'] for r in plan}
    if (len(planned) != len(plan) or set(planned) != {(r['id'], arm) for r in tasks for arm in ARMS}
            or len(answers) != len(plan) or set(planned.values()) != answers.keys()):
        raise ValueError('Need one checked answer per task and arm')
    report = {}
    for cohort, rows in [('all', tasks), ('self_contained', [r for r in tasks if r['self_contained']])]:
        ids = [r['id'] for r in rows if gate[r['id']]['eligible']]
        report[cohort] = dict(selected=len(rows), eligible=len(ids), excluded=len(rows) - len(ids),
                              foreign_accepted=sum(gate[r['id']]['foreign']['accepted'] for r in rows),
                              foreign_strict=0)
        for metric in ('accepted', 'strict'):
            values = {arm: [answers[planned[key, arm]][metric] for key in ids] for arm in ARMS}
            report[cohort][metric] = {
                **{arm: dict(n=sum(v), N=len(v), rate=mean(v) if v else None) for arm, v in values.items()},
                'vars_minus_plain': difference([b - a for a, b in zip(values['plain'], values['vars'])])}
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', choices=['controls', 'gate', 'answers', 'report'])
    parser.add_argument('--results', type=Path, default=OUT / 'shards')
    opts = parser.parse_args()
    tasks = p11.read_json(OUT / 'tasks.json')
    if opts.stage == 'controls':
        batches(control_rows(tasks), OUT / 'controls')
    elif opts.stage == 'gate':
        gate = verified_controls(OUT, tasks, freeze=True)
        print(dict(Counter('eligible' if r['eligible'] else 'excluded' for r in gate.values())))
    elif opts.stage == 'answers':
        prepare_answers(OUT, opts.results)
    else:
        gate = verified_controls(OUT, tasks)
        table = summarize(tasks, p11.read_json(OUT / 'plan.json'), gate, results(OUT / 'answers'))
        selection = p11.read_json(OUT / 'selection.json')
        table['self_contained'].update(reviewed=selection['self_reviewed'],
                                       duplicate_ids=selection['self_duplicate'])
        write(OUT / 'report.json', table)
        print(table)
