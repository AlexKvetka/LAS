"""Apply the complete results of the P49 CPU reference checker."""

import argparse
from pathlib import Path

from build import HERE, P31, read_json, read_rows, reference_batch, write_report, write_rows


def decisions(batch, result):
    if result['batch_id'] != batch['batch_id']:
        raise ValueError('Results are for a different batch')
    rows = result['results']
    by_id = {row['id']: row for row in rows}
    if len(by_id) != len(rows) or by_id.keys() != {row['id'] for row in batch['rows']}:
        raise ValueError('Results must cover every batch ID exactly once')
    verdicts = {}
    for key, row in by_id.items():
        checked, accepted = row['reference_ok'], row['accepted']
        if accepted is True and type(checked) is bool:
            verdicts[key] = (checked, row['reference_errors'])
        elif accepted is False and checked is None and row['errors']:
            # P11 leaves reference_ok null when the candidate fails. P49 uses
            # the same type in both slots, so a candidate failure rejects it.
            verdicts[key] = (False, row['errors'])
        else:
            raise ValueError(f'Invalid reference verdict for {key}')
    return verdicts


def apply(result, directory=HERE):
    tasks_path, rejected_path = directory / 'tasks_v2.jsonl', directory / 'rejected.jsonl'
    tasks, rejects = read_rows(tasks_path), read_rows(rejected_path)
    failed_before = {r['id']: r for r in rejects if r['reason'] == 'reference_not_elaborated'}
    original = failed_before | {r['id']: r for r in tasks}
    commit = read_json(P31 / 'out/lean_batch.json')['physlib_commit']
    verdicts = decisions(reference_batch(original.values(), commit), result)
    accepted, failed = [], []
    for row in sorted(original.values(), key=lambda r: (r['flags']['split'] != 'validation', r['module'], r['name'])):
        ok, errors = verdicts[row['id']]
        clean = {k: v for k, v in row.items() if k not in ('reason', 'reference_errors')}
        clean['flags'] = {**clean['flags'], 'lean_reference': 'verified' if ok else 'failed'}
        if ok:
            accepted.append(clean)
        else:
            failed.append({**clean, 'reason': 'reference_not_elaborated', 'reference_errors': errors})
    rejected = [r for r in rejects if r['id'] not in failed_before] + failed
    write_rows(rejected_path, rejected)
    write_rows(tasks_path, accepted)
    write_report(accepted, rejected, directory)
    print(f'Получено {len(verdicts)} · принято {len(accepted)} · '
          f'отброшено {len(failed)} (reference_not_elaborated)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('results', type=Path)
    args = parser.parse_args()
    try:
        apply(read_json(args.results))
    except (KeyError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
