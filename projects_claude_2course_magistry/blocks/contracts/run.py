"""Run the seven JSONL blocks and report every step and loss."""
import argparse
from functools import partial
import json
from io import StringIO
from pathlib import Path
import subprocess

from contracts import (
    ATTEMPT, DOC, IN_KEY, STEP, abstains, assess, counts, fixture, index, jsonl,
    next_input, read_jsonl, require, string, validate,
)


def stub(block, rows):
    key = IN_KEY[block]
    examples = index(fixture(block, 'in'), key)
    outputs = fixture(block, 'out')
    result = []
    for row in rows:
        ident = row[key]
        if examples.get(ident) == row:
            result.extend(r for r in outputs if r[key] == ident)
        else:
            result.append({key: ident, 'status': 'abstain', 'reason': 'no_fixture'})
    return result


def verdict(kind, ident, evidence, outcome, details):
    return dict(id=f'{ident}/{kind}', attempt_id=ident, evidence=evidence,
                outcome=outcome, details=details)


def assemble(history):
    docs = index(history[0]['in'], DOC)
    active = lambda batch: [r for r in batch['out'] if not abstains(r)]
    steps = index(active(history[0]), STEP)
    reports = {}
    for ident, step in steps.items():
        doc = docs[step[DOC]]
        source = dict(id=doc[DOC], file=doc.get('file', 'article'),
                      name=doc.get('name', doc[DOC]), evidence=doc.get('evidence', 'block:1'))
        reports[ident] = dict(id=ident, source_id=doc[DOC], source=source,
                              kind=step['kind'], attempts=[])

    contexts = {r[STEP]: [c['name'] for c in r['context']] for r in history[3]['in']}
    checked = index(active(history[4]), ATTEMPT)
    for row in active(history[3]):
        ident, step = row[ATTEMPT], row[STEP]
        review = checked.get(ident)
        evidence = row.get('evidence', 'block:4')
        attempt = dict(id=ident, step_id=step, evidence=evidence,
                       term=row['lean_type'], context=None, missing_deps=None,
                       retrieved_context=contexts[step],
                       lean_errors=[], usage=dict(input_tokens=None, output_tokens=row['tokens']),
                       reused_from=None, lean=None, strict=None, judge=None)
        if review is not None:
            evidence = review.get('evidence', 'block:5')
            attempt['lean_errors'] = review['errors']
            attempt['lean'] = verdict('lean', ident, evidence,
                                      'accepted' if review['typechecks'] else 'rejected', review)
            if review['typechecks']:
                strict = 'эквивалентно' if review['strict_equivalent'] is True else 'не установлено'
                attempt['strict'] = verdict('strict', ident, evidence, strict, review)
            judge = {'same': 'equivalent', 'different': 'different', 'unsure': 'unknown'}
            if review['judge'] in judge:
                attempt['judge'] = verdict('judge', ident, evidence, judge[review['judge']], review)
        reports[step]['attempts'].append(attempt)

    reached = {b['block']: index(b['in'], IN_KEY[b['block']]) for b in history}
    discarded = {b['block']: assess(b['block'], b['in'], b['out']) for b in history}
    proofs = index(active(history[5]), STEP)
    for ident, report in reports.items():
        status = 'abstain'
        if ident not in reached[3]:
            block, reason = 2, discarded[2][ident]
        elif ident not in reached[4]:
            block, reason = 3, discarded[3][ident]
        elif ident not in reached[6]:
            attempts = report['attempts']
            sent = [a['id'] for a in attempts if a['id'] in reached[5]]
            if sent:
                block = 5
                reason = ', '.join(sorted({discarded[5][a] for a in sent}))
                if all(a in checked and not checked[a]['typechecks'] for a in sent):
                    status = 'not_formalized'
            else:
                block, reason = 4, discarded[4][ident]
                if attempts:
                    status = 'not_formalized'
        else:
            block, reason = 6, discarded[6].get(ident)
            if ident in proofs:
                proof = proofs[ident]
                status = proof['status']
                report['proof'] = proof['proof']
        selected = reached[6].get(ident)
        meaning_checked = selected is not None and checked[selected[ATTEMPT]]['strict_equivalent'] is True
        report.update(status=status, lost_at=block if reason else None, meaning_checked=meaning_checked,
                      reason=reason or status)
    return list(reports.values())


def command(argv, rows):
    result = subprocess.run(argv, input=jsonl(rows), stdout=subprocess.PIPE, check=True,
                            encoding='utf-8')
    return read_jsonl(StringIO(result.stdout))


def validate_report(history, reports):
    validate(7, 'out', reports)
    steps = {r[STEP] for r in history[0]['out'] if not abstains(r)}
    require(set(index(reports, 'id')) == steps, 'Block 7: missing or unknown step status')
    attempts = {r[ATTEMPT] for r in history[3]['out'] if not abstains(r)}
    require({a['id'] for r in reports for a in r['attempts']} == attempts,
            'Block 7: missing or unknown attempt')


def run(docs, config, *, execute=command):
    require(isinstance(config, dict), 'Config must map block numbers to commands')
    blocks = {str(i): partial(stub, i) for i in range(1, 7)}
    blocks['7'] = assemble
    for block, argv in config.items():
        require(block in blocks and isinstance(argv, list) and bool(argv)
                and all(map(string, argv)), f'Invalid command for block {block}')
        blocks[block] = partial(execute, argv)

    history, stats = [], {}
    inputs = docs
    for block in range(1, 7):
        validate(block, 'in', inputs)
        outputs = blocks[str(block)](inputs)
        stats[str(block)] = counts(len(inputs), assess(block, inputs, outputs))
        history.append({'block': block, 'in': inputs, 'out': outputs})
        inputs = next_input(history)
    validate(7, 'in', history)
    reports = blocks['7'](history)
    validate_report(history, reports)
    if '7' in config:
        generated = index(assemble(history), 'id')
        for row in reports:
            step = generated[row['id']]
            row.setdefault('lost_at', step['lost_at'])
            row['meaning_checked'] = step['meaning_checked']
    stats['7'] = counts(len(reports), {})
    proof_counts = {key: dict(proved=0, closed_by_library=0)
                    for key in ('meaning_checked', 'meaning_unchecked')}
    for row in reports:
        bucket = proof_counts['meaning_checked' if row['meaning_checked'] else 'meaning_unchecked']
        if row['status'] in bucket:
            bucket[row['status']] += 1
    return {'steps': reports, 'counts': stats, 'proof_counts': proof_counts,
            'refuted_count': sum(row['status'] == 'refuted' for row in reports)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, help='Block 1 input JSONL')
    parser.add_argument('--config', type=Path, help='JSON object mapping block numbers to argv')
    args = parser.parse_args()
    try:
        if args.input:
            with args.input.open(encoding='utf-8') as stream:
                docs = read_jsonl(stream)
        else:
            docs = fixture(1, 'in')
        config = json.loads(args.config.read_text(encoding='utf-8')) if args.config else {}
        print(json.dumps(run(docs, config), ensure_ascii=False, indent=2))
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f'{exc}\n')


if __name__ == '__main__':
    main()
