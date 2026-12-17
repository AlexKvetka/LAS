"""Extract a notation table for each step in a block 2 JSONL batch."""
from collections import defaultdict
from dataclasses import dataclass
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from contracts import contracts


COMMANDS = dict(zip(
    'alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma tau upsilon phi chi psi omega'.split(),
    'αβγδεζηθικλμνξοπρστυφχψω', strict=True))
COMMANDS.update({name.capitalize(): char.upper() for name, char in COMMANDS.items()})
COMMANDS.update(zip(('varepsilon', 'vartheta', 'varphi', 'varrho', 'varpi', 'varsigma',
                     'partial', 'nabla', 'infty', 'times', 'cdot', 'le', 'leq', 'ge',
                     'geq', 'neq', 'to', 'in', 'sum', 'prod', 'int', 'sqrt'),
                    'ϵϑϕϱϖς∂∇∞×⋅≤≤≥≥≠→∈∑∏∫√', strict=True))
SUBSCRIPT = '₀-₉ₐ-ₜᵢⱼ'
INDEX = rf"(?:[_^](?:\{{[A-Za-z0-9, +−-]+\}}|[A-Za-z0-9]+)|[{SUBSCRIPT}⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻ⁿ]+)*"
SYMBOL = rf"(?:\\mathbb\{{[NZQRCH]\}}|\\[A-Za-z]+|[A-Za-z][A-Za-z0-9]*|[Α-Ωα-ωϐ-Ͽℕℤℚℝℂℍ∞∇∂𝑨-𝒵]|[0-9]+(?=[⁰¹²³⁴⁵⁶⁷⁸⁹])){INDEX}['′″]*"
TOKEN = re.compile(rf"(?:(?=\\)|(?<![\w\\]))(?:{SYMBOL})(?!\w)")
BASE = re.compile(r'[A-Za-z]+')
MATH = re.compile(r'(?<!\\)(\$\$?)(?!\$)(.+?)\1|\\\((.+?)\\\)|\\\[(.+?)\\\]|`([^`\n]+)`', re.S)
MARK = r'[$`]*'
WRAPPED = rf'{MARK}(?P<symbol>{SYMBOL}){MARK}'
DEFINITION = re.compile(
    rf'(?<!\w)(?i:let|where|пусть|где)\s+{WRAPPED}'
    r'(?:[ \t]*(?:[—–:]|-(?=\s))[ \t]*|[ \t]+(?i:be|denotes?|is|means?|это)[ \t]+)'
    r'(?P<meaning>[^.!?;,:\n]+)'
    rf'|(?<!\w)(?P<standalone>{MARK}{SYMBOL}{MARK})\s*'
    r'(?:[—–]\s+|(?i:\s+denotes?\s+))(?P<gloss>[^.!?;,:\n]+)'
)
BREAK = re.compile(r'[.!?;,\n](?:\s|$)|\n')
DISCOURSE = re.compile(r'\s+(?:and|then|with|и|а|тогда|причём)\s+', re.I)
TYPES = {'ℕ': 'натуральные числа', 'ℤ': 'целые числа', 'ℚ': 'рациональные числа',
         'ℝ': 'вещественные числа', 'ℂ': 'комплексные числа', 'ℍ': 'кватернионы'}
TYPE_WORDS = (
    ('ℕ', r'natural number|натуральн\w+ числ\w+'),
    ('ℤ', r'integer|цел\w+ числ\w+'),
    ('ℚ', r'rational number|рациональн\w+ числ\w+'),
    ('ℝ', r'real number|вещественн\w+ числ\w+|действительн\w+ числ\w+'),
    ('ℂ', r'complex number|комплексн\w+ числ\w+'),
)
SUBSCRIPTS = str.maketrans('₀₁₂₃₄₅₆₇₈₉ₐₑₒₓᵢⱼₖₘₙₚₛₜ', '0123456789aeoxijkmnpst')
BLACKBOARD = dict(zip('NZQRCH', TYPES, strict=True))


@dataclass(frozen=True)
class Definition:
    offset: int
    end: int
    meaning: str
    lean_type: str | None


def spelling(raw):
    if raw.startswith('\\mathbb{'):
        return BLACKBOARD[raw[8]] + raw[10:]
    if raw.startswith('\\'):
        command = re.match(r'\\[A-Za-z]+', raw)[0]
        head = COMMANDS.get(command[1:])
        return head + raw[len(command):] if head else None
    return raw


def symbol_key(symbol):
    symbol = re.sub(r'([_^])\{([^{}]+)\}', r'\1\2', symbol)
    symbol = re.sub(rf'[{SUBSCRIPT}]+', lambda m: '_' + m[0].translate(SUBSCRIPTS), symbol)
    return symbol.replace('′', "'")


def explicit_type(meaning):
    value = meaning.strip(' $`')
    if value.startswith('\\mathbb{') and TOKEN.fullmatch(value):
        value = spelling(value)
    if value in TYPES or value in {'Type', 'Prop', 'Nat', 'Int', 'Rat', 'Real', 'Complex', 'Bool'}:
        return value
    for lean_type, phrase in TYPE_WORDS:
        if re.fullmatch(rf'(?:(?:a|an|the)\s+)?(?:(?:positive|negative|nonnegative)\s+)?(?:{phrase})',
                        value, flags=re.I):
            return lean_type
    return None


def definitions(article):
    found = defaultdict(list)
    for match in DEFINITION.finditer(article):
        field = 'symbol' if match['symbol'] is not None else 'standalone'
        raw = match[field].strip('$`')
        symbol = spelling(raw)
        meaning = DISCOURSE.split(match['meaning'] or match['gloss'], maxsplit=1)[0].strip()
        if not symbol or not meaning:
            continue
        if (re.fullmatch(r'[a-zA-Z]{2,}', symbol)
                and raw == match[field] and not symbol.isupper()):
            continue
        offset = match.start(field) + len(match[field]) - len(match[field].lstrip('$`'))
        found[symbol_key(symbol)].append(Definition(
            offset, offset + len(raw), meaning, explicit_type(meaning)))
    return found


def occurrences(text, end, known):
    spans = ((m.start(), m.end()) for m in MATH.finditer(text))
    left, right = next(spans, (len(text), len(text)))
    for match in TOKEN.finditer(text):
        symbol = spelling(match[0])
        if symbol is None:
            continue
        while right <= match.start():
            left, right = next(spans, (len(text), len(text)))
        in_math = left <= match.start() < right
        key = symbol_key(symbol)
        base = BASE.match(symbol)
        defined = any(d.end <= end for d in known.get(key, ()))
        if base and not in_math and not defined:
            if len(base[0]) > 1 and base.end() == len(symbol.rstrip("'′″")):
                continue
            if symbol in {'a', 'I'} and not re.match(r'\s*(?:[=<>≤≥(]|∈)', text[match.end():]):
                continue
        yield match, symbol, key


def surrounding(text, match):
    left = max((m.end() for m in BREAK.finditer(text, 0, match.start())), default=0)
    boundary = BREAK.search(text, match.end())
    right = boundary.start() if boundary else len(text)
    return text[max(left, match.start() - 50):min(right, match.end() + 50)].strip()


def extract_step(row, article_definitions, document_rows):
    start, end = row['span']
    text = row['text']
    symbols = {}
    for match, symbol, key in occurrences(text, end, article_definitions):
        if key in symbols:
            continue
        known = article_definitions.get(key, ())
        definition = next((d for d in reversed(known) if d.end <= start + match.end()), None)
        if definition is None:
            definition = next((d for d in known if start <= d.offset and d.end <= end), None)
        owner = row['step_id']
        if definition and not start <= definition.offset < end:
            owner = next((step['step_id'] for step in document_rows
                          if step['span'][0] <= definition.offset < step['span'][1]), owner)
        symbols[key] = {
            'symbol': symbol,
            'meaning': definition.meaning if definition else TYPES.get(symbol) or surrounding(text, match),
            'lean_type': definition.lean_type if definition else 'Type' if symbol in TYPES else None,
            'defined_in_step': owner,
        }
    if not symbols:
        return {'step_id': row['step_id'], 'status': 'abstain', 'reason': 'no_symbols'}
    return {'step_id': row['step_id'], 'symbols': list(symbols.values())}


def process(rows):
    # ID strings only identify rows. Extraction uses the text and spans.
    documents = defaultdict(list)
    for row in rows:
        documents[row['doc_id'], row['article_text']].append(row)
    for group in documents.values():
        group.sort(key=lambda r: r['span'])
    contexts = {key: definitions(key[1]) for key in documents}
    for row in rows:
        key = row['doc_id'], row['article_text']
        yield extract_step(row, contexts[key], documents[key])


def main():
    try:
        rows = contracts.read_jsonl(sys.stdin)
        keys = (*contracts.STEP_FIELDS, 'article_text')
        inputs = [{k: row[k] for k in keys} for row in rows]
        outputs = list(process(inputs))
        losses = contracts.assess(2, inputs, outputs)
    except (KeyError, TypeError, ValueError) as exc:
        print(f'Invalid block 2 input: {exc}', file=sys.stderr)
        return 1
    sys.stdout.write(contracts.jsonl(outputs))
    print(json.dumps(contracts.counts(len(inputs), losses), ensure_ascii=False), file=sys.stderr)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
