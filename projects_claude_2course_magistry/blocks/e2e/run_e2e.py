"""Run the offline 2HDM replay or the live splitter and search experiment."""
import argparse
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'contracts'))
sys.path.insert(0, str(HERE))
import replay
import run
import live
from contracts import jsonl

MODELS = ('stepfun-7b', 'atf-8b', 'claude-sonnet', 'claude-haiku')


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')


def experiment(out, docs, overrides, strict_transfer=False):
    out.mkdir(exist_ok=True)
    lines = ['| модель | шагов | поиск | перевод | тайпчек | эквив. эталону | closed_by_library | refuted |',
             '|---|---|---|---|---|---|---|---|']
    losses = []
    results = {}
    shared = {}

    def execute(argv, rows):
        if argv not in (live.SPLITTER, live.SEARCH):
            return run.command(argv, rows)
        key = (tuple(argv), jsonl(rows))
        if key not in shared:
            shared[key] = run.command(argv, rows)
            if argv == live.SPLITTER:
                (out / 'split.jsonl').write_text(jsonl(shared[key]), encoding='utf-8')
        return shared[key]

    for model in MODELS:
        config = {str(i): [sys.executable, '-B', str(HERE / 'replay.py'), str(i), model]
                  for i in range(1, 7)}
        config.update(overrides)
        if strict_transfer:
            config['6'].append('--live')
        result = run.run(docs, config, execute=execute)
        write_json(out / f'{model}.json', result)
        results[model] = result['steps']
        rows = result['steps']
        attempts = [a for r in rows for a in r['attempts']]
        counts = result['counts']
        lines.append('| {} | {} | {} | {} | {} | {} | {} | {} |'.format(
            model, len(rows), counts['3']['accepted'], sum(bool(a['term']) for a in attempts),
            sum(bool(a['lean']) and a['lean']['outcome'] == 'accepted' for a in attempts),
            sum(r['meaning_checked'] for r in rows),
            sum(r['status'] == 'closed_by_library' for r in rows), result['refuted_count']))
        lost = Counter((r['lost_at'], r['reason']) for r in rows if r['lost_at'])
        losses.append(f'\n**{model}**: ' + '; '.join(f'блок {b} {why}: {n}' for (b, why), n in sorted(lost.items())))
        for row in rows:
            step = row['id'].rsplit('/', 1)[-1]
            if row['lost_at'] and step in replay.references():
                losses.append(f"- {step}: блок {row['lost_at']}, {row['reason']}")
    table = '\n'.join(lines + losses) + '\n'
    (out / 'table.md').write_text(table, encoding='utf-8')
    print(table)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--live', action='store_true')
    args = parser.parse_args()
    out = HERE / 'out'
    if not args.live:
        experiment(out, replay.article(), {})
        return

    out = out / 'live'
    out.mkdir(parents=True, exist_ok=True)
    # Hold segmentation fixed in a second arm so all 84 manual steps have a loss record.
    queries = [dict(step_id=row['step_id'], text=row['text'], symbols=[])
               for row in replay.block1([], '')]
    search_rows = run.command(live.SEARCH, queries)
    write_json(out / 'coverage.json', live.coverage(queries, search_rows))
    search_file = out / 'fixed-search.jsonl'
    search_file.write_text(jsonl(search_rows), encoding='utf-8')
    fixed = experiment(out / 'fixed', replay.article(), {'3': ['cat', str(search_file)]},
                       strict_transfer=True)
    gold_losses = [{'step': row['id'].rsplit('/', 1)[-1],
                    **{model: {key: rows[i][key] for key in ('status', 'lost_at', 'reason')}
                       for model, rows in fixed.items()}}
                   for i, row in enumerate(fixed[MODELS[0]])]
    write_json(out / 'gold-steps.json', gold_losses)
    experiment(out, live.article(), {'1': live.SPLITTER, '3': live.SEARCH},
               strict_transfer=True)


if __name__ == '__main__':
    main()
