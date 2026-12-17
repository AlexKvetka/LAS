"""Run an explicitly configured reviewer per task and save model verdicts separately."""

import argparse
from collections import Counter
import json
import math
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

from build import HERE, read_json, read_rows, write_rows


def review(row, prompt, command, directory, timeout):
    request = prompt + '\n\n' + json.dumps({k: row[k] for k in ('docstring', 'lean_type')}, ensure_ascii=False)
    output = directory / 'response.json'
    output.unlink(missing_ok=True)
    try:
        subprocess.run([part.replace('{output}', str(output)) for part in command], input=request,
                       capture_output=True, encoding='utf-8', errors='replace', check=True,
                       timeout=timeout, cwd=directory)
    except subprocess.TimeoutExpired:
        return {'error': 'timeout'}
    except (OSError, subprocess.CalledProcessError):
        return {'error': 'model_command_failed'}
    try:
        verdict = read_json(output)
        if (isinstance(verdict, dict) and verdict.get('verdict') in
                ('self_contained', 'not_self_contained', 'unsure')
                and isinstance(verdict.get('reason'), str) and verdict['reason'].strip()):
            return {'verdict': verdict['verdict'], 'reason': verdict['reason'].strip()}
    except (OSError, ValueError):
        pass
    return {'error': 'invalid_model_response'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tasks', type=Path, nargs='?', default=HERE / 'tasks_v2.jsonl')
    parser.add_argument('--command', required=True, help='Command with an {output} argument placeholder')
    parser.add_argument('--timeout', type=float, default=120)
    args = parser.parse_args()
    try:
        command = shlex.split(args.command)
    except ValueError as error:
        parser.error(str(error))
    if not any('{output}' in part for part in command) or not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error('Expected {output} and a positive timeout')
    output = HERE / 'review_verdicts.jsonl'
    if args.tasks.resolve() == output:
        parser.error('Output would overwrite the input')
    prompt = (HERE / 'review_prompt.md').read_text(encoding='utf-8')
    rows = []
    with TemporaryDirectory(prefix='.review-', dir=HERE) as temp:
        for row in read_rows(args.tasks):
            result = review(row, prompt, command, Path(temp), args.timeout)
            rows.append({'id': row['id'], 'source': 'model', **result})
    write_rows(output, rows)
    failures = Counter(row['error'] for row in rows if 'error' in row)
    print(f'Получено {len(rows)} · принято {len(rows) - sum(failures.values())} · '
          f'отброшено {sum(failures.values())} {dict(failures)}')
    return int(bool(failures))


if __name__ == '__main__':
    raise SystemExit(main())
