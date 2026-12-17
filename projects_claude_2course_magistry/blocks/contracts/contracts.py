"""JSONL contracts for blocks 1–7."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from p20 import schema

fields, require, string = schema.fields, schema.require, schema.nonempty
DOC, STEP, ATTEMPT = 'doc_id', 'step_id', 'attempt_id'
KINDS = ('claim', 'derivation', 'definition', 'assumption')
PROOFS = ('proved', 'closed_by_library', 'unproven', 'refuted')
SOURCE = lambda x: string(x) and x.startswith('source:') and string(x[7:])
TEXT = lambda x: isinstance(x, str)
NAT = lambda x: type(x) is int and x >= 0
NULL_TEXT = lambda x: x is None or string(x)
BOOL = lambda x: type(x) is bool


def objects(value, checks):
    if not isinstance(value, list):
        return False
    for item in value:
        fields(item, **checks)
    return True


def span(value):
    return (isinstance(value, list) and len(value) == 2
            and all(map(NAT, value)) and value[0] < value[1])


SYMBOLS = lambda x: objects(x, dict(symbol=string, meaning=string,
                                   lean_type=NULL_TEXT, defined_in_step=string))
CONTEXT = lambda x: objects(x, dict(name=string, type=string, docstring=TEXT,
                                   source=string, rank=lambda n: NAT(n) and n > 0))
STEP_FIELDS = dict(step_id=string, doc_id=SOURCE, span=span, text=string,
                   kind=lambda x: x in KINDS)
SCHEMAS = {
    1: (dict(doc_id=SOURCE, text=string), STEP_FIELDS),
    2: (dict(STEP_FIELDS, article_text=string), dict(step_id=string, symbols=SYMBOLS)),
    3: (dict(step_id=string, text=string, symbols=SYMBOLS), dict(step_id=string, context=CONTEXT)),
    4: (dict(step_id=string, text=string, symbols=SYMBOLS, context=CONTEXT),
        dict(step_id=string, attempt_id=string, lean_type=NULL_TEXT, tokens=NAT)),
    5: (dict(attempt_id=string, lean_type=string, reference_name=NULL_TEXT),
        dict(attempt_id=string, typechecks=BOOL, errors=schema.strings,
             strict_equivalent=lambda x: BOOL(x) or x == 'unknown',
             judge=lambda x: x in ('same', 'different', 'unsure', 'none'))),
    6: (dict(step_id=string, attempt_id=string, lean_type=string, context=CONTEXT),
        dict(step_id=string, status=lambda x: x in PROOFS, proof=NULL_TEXT)),
}
IN_KEY = {1: DOC, 2: STEP, 3: STEP, 4: STEP, 5: ATTEMPT, 6: STEP}
OUT_KEY = IN_KEY.copy()
OUT_KEY.update({1: STEP, 4: ATTEMPT})


def read_jsonl(lines):
    rows = []
    for number, line in enumerate(lines, 1):
        try:
            rows.append(json.loads(line))
        except ValueError as exc:
            raise ValueError(f'Line {number}: {exc}') from exc
    return rows


def jsonl(rows):
    return ''.join(json.dumps(row, ensure_ascii=False) + '\n' for row in rows)


def fixture(block, side):
    with (HERE / 'fixtures' / f'{block}.{side}.jsonl').open(encoding='utf-8') as stream:
        return read_jsonl(stream)


def index(rows, key):
    result = {r[key]: r for r in rows}
    require(len(result) == len(rows), f'Duplicate {key}')
    return result


def abstains(row):
    return row.get('status') == 'abstain'


def parent(identifier):
    return identifier.rpartition('/')[0]


def check_id(identifier, key):
    if key == DOC:
        require(SOURCE(identifier), f'Invalid {DOC}: {identifier!r}')
    else:
        owner = parent(identifier)
        schema.link({'id': identifier, 'parent': owner}, owner, 'parent')
        check_id(owner, DOC if key == STEP else STEP)


def validate(block, side, rows):
    if block == 7:
        if side == 'in':
            validate_history(rows)
        else:
            schema.validate(rows)
        return
    primary = (IN_KEY if side == 'in' else OUT_KEY)[block]
    for row in rows:
        if side == 'out' and isinstance(row, dict) and abstains(row):
            fields(row, reason=string, **{IN_KEY[block]: string})
            require(primary == IN_KEY[block] or primary not in row,
                    'Abstain must identify the input')
        else:
            fields(row, **SCHEMAS[block][side == 'out'])
        for key in (DOC, STEP, ATTEMPT):
            if key in row:
                fields(row, **{key: string})
                check_id(row[key], key)
        for child, owner in ((STEP, DOC), (ATTEMPT, STEP)):
            if child in row and owner in row:
                schema.link({'id': row[child], owner: row[owner]}, row[owner], owner)
        if 'symbols' in row:
            fields(row, symbols=SYMBOLS)
            for item in row['symbols']:
                definition = item['defined_in_step']
                check_id(definition, STEP)
                require(parent(definition) == parent(row[STEP]), 'Cross-document symbol reference')
        for key, check in (('synthetic', BOOL), ('evidence', string), ('file', string),
                           ('name', string), ('reference_name', NULL_TEXT)):
            if key in row:
                fields(row, **{key: check})
        if block == 2 and side == 'in':
            start, end = row['span']
            require(row['article_text'][start:end] == row['text'] and end <= len(row['article_text']),
                    f'Invalid span for {row[STEP]}')
        if block == 5 and side == 'out' and not abstains(row):
            require(row['typechecks'] or row["strict_equivalent"] is not True,
                    'Strict equivalence requires a successful typecheck')
        if block == 6 and side == 'out' and row.get('status') == 'refuted':
            fields(row, proof=string)
    if side == 'in':
        index(rows, primary)
    else:
        index([r for r in rows if not abstains(r)], primary)
        index([r for r in rows if abstains(r)], IN_KEY[block])


def loss(block, input_row, outputs):
    if not outputs:
        return 'missing_output'
    if abstains(outputs[0]):
        return outputs[0]['reason']
    if block == 4 and not any(r['lean_type'] is not None for r in outputs):
        return 'empty_translation'
    if block == 5:
        row = outputs[0]
        strict = row['strict_equivalent']
        has_reference = input_row['reference_name'] is not None
        require(has_reference or strict is not True,
                f'Strict equivalence requires a reference_name for {row[ATTEMPT]}')
        if not row['typechecks']:
            return 'typecheck_failed'
        if has_reference and strict is not True:
            return 'strict_different' if strict is False else 'strict_unknown'
    if block == 6 and outputs[0]['status'] == 'unproven':
        return 'unproven'
    return None


def assess(block, inputs, outputs):
    validate(block, 'in', inputs)
    validate(block, 'out', outputs)
    key = IN_KEY[block]
    groups = {r[key]: [] for r in inputs}
    for row in outputs:
        ident = row[key]
        require(ident in groups, f'Block {block}: dangling {key} {ident!r}')
        groups[ident].append(row)
        if block == 2:
            for item in row.get('symbols', []):
                require(item['defined_in_step'] in groups, 'Dangling defined_in_step')
    for ident, group in groups.items():
        require(len(group) == 1 or not any(map(abstains, group)),
                f'Conflicting abstain for {ident}')
    if block == 1:
        docs = index(inputs, DOC)
        for row in outputs:
            if not abstains(row):
                start, end = row['span']
                text = docs[row[DOC]]['text']
                require(end <= len(text) and row['text'] == text[start:end],
                        f'Invalid span for {row[STEP]}')
    return {row[key]: reason for row in inputs if (reason := loss(block, row, groups[row[key]]))}


def next_input(history):
    batch = history[-1]
    block = batch['block']
    inputs = index(batch['in'], IN_KEY[block])
    outputs = [r for r in batch['out'] if not abstains(r)]
    if block == 1:
        return [dict(r, article_text=inputs[r[DOC]]['text']) for r in outputs]
    if block in (2, 3):
        keys = ('text',) if block == 2 else ('text', 'symbols')
        return [dict(r, **{k: inputs[r[STEP]][k] for k in keys}) for r in outputs]
    if block == 4:
        ref = {r[STEP]: r.get('reference_name') for r in history[1]['in']}
        return [{ATTEMPT: r[ATTEMPT], 'lean_type': r['lean_type'], 'reference_name': ref[r[STEP]]}
                for r in outputs if r['lean_type'] is not None]
    if block == 5:
        translations = index([r for r in history[3]['out'] if not abstains(r)], ATTEMPT)
        contexts = index(history[3]['in'], STEP)
        accepted = {}
        for row in outputs:
            ident = row[ATTEMPT]
            if loss(5, inputs[ident], [row]) is None:
                attempt = translations[ident]
                step = attempt[STEP]
                accepted.setdefault(step, {STEP: step, ATTEMPT: ident,
                                           'lean_type': attempt['lean_type'],
                                           'context': contexts[step]['context']})
        return list(accepted.values())
    return history


def validate_history(history):
    require(len(history) == 6, 'Block 7 expects six input/output batches')
    for number, batch in enumerate(history, 1):
        fields(batch, block=lambda x: type(x) is int and x == number,
               **{side: lambda x: isinstance(x, list) for side in ('in', 'out')})
        if number > 1:
            require(batch['in'] == next_input(history[:number - 1]),
                    f'Inconsistent input for block {number}')
        assess(number, batch['in'], batch['out'])


def counts(received, losses):
    return dict(received=received, accepted=received - len(losses), discarded=len(losses),
                discarded_by_reason=dict(Counter(losses.values())))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest='action', required=True)
    check = sub.add_parser('check')
    check.add_argument('block', type=int, choices=range(1, 8))
    check.add_argument('side', choices=('in', 'out'))
    check.add_argument('file', type=Path)
    args = parser.parse_args()
    try:
        with args.file.open(encoding='utf-8') as stream:
            rows = read_jsonl(stream)
        validate(args.block, args.side, rows)
    except (OSError, ValueError) as exc:
        parser.exit(1, f'{exc}\n')


if __name__ == '__main__':
    main()
