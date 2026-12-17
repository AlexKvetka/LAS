"""Блок 1: разбиение LaTeX-текста на шаги правилами. stdin: {doc_id,text} JSONL; stdout: шаги; stderr: счётчики."""
import json, re, sys
from collections import Counter

ENV = r'(?:equation|align|alignat|gather|multline|eqnarray|subequations)\*?'
MATH = re.compile(r'\\begin\{(%s)\}.*?\\end\{\1\}|\\be\b.*?\\ee\b|\\bea\b.*?\\eea\b|\\\[.*?\\\]|\$\$.*?\$\$|\$[^$]*\$'
                  r'|\\footnote\{(?:[^{}]|\{[^{}]*\})*\}' % ENV, re.S)
HEADING = re.compile(r'\\(?:(?:sub)*section\*?\{(?:[^{}]|\{[^{}]*\})*\}|label\{[^}]*\}|maketitle|newpage'
                     r'|bigskip|medskip|noindent|vspace\*?\{[^}]*\})')
ABBR = re.compile(r'(?:\b(?:e\.g|i\.e|cf|Eqs?|eqs?|Refs?|Sec|Fig|vs|resp|al|Dr|Mr)|\b[A-Z])\.$')
CYRILLIC_WORD = re.compile(r'[А-Яа-яЁё]{2}')
RU_ABBR = re.compile(r'\b(?:(?i:т\.\s*[едпкч]|и\s+др|см|рис|напр|стр)|[А-ЯЁ])\.$')
SENTENCE_END = re.compile(r'[.?!](?=\s+[A-Z\\$])')
RU_SENTENCE_END = re.compile(r'[.?!](?=\s+(?:[«„“(]*[А-ЯЁA-Z]|[\\$]))')
DISPLAY_END = re.compile(r'(?:\\end\{%s\}|\\ee|\\eea|\\\]|\$\$)$' % ENV)
CUES = (
    ('skip', r'^(?:in (?:this|the next|the following) (?:section|paper)|we (?:now )?(?:turn|discuss|review|will)'
             r'|there are different ways|by way of motivation|for (?:a )?(?:review|details))|\?$'),
    ('derivation', r'\b(?:thus|hence|therefore|it follows|we (?:find|get|obtain|have)|this (?:gives|implies|means|leads)'
                   r'|inserting|substituting|solving|from \(?\\?(?:eq)?ref|we can (?:then )?(?:write|rewrite))\b|^(?:so|then)\b'),
    ('assumption', r'^(?:let|suppose|assume|consider|in the case|for the case|if we)\b|\bwe (?:assume|require|restrict|impose|take)\b'),
    ('definition', r'\b(?:we (?:can )?(?:define|denote|introduce|call)|is (?:defined|called|the space)|defined (?:as|by)'
                   r'|by an? [^.]{0,30} we mean)\b|\\equiv|:='),
)
RU_CUES = (
    ('skip', r'^(?:рассмотрим\b(?!.*[:=$]|.*\b(?:случай|когда|при условии|такой)\b)|см\.|например,\s+см\.'
             r'|(?:далее|ниже|в этой статье|в следующем разделе)\s+(?:мы\s+)?'
             r'(?:обсудим|рассмотрим|опишем|изложим)\b)'),
    ('derivation', r'^(?:следовательно|таким образом|значит|отсюда)\b'
                   r'|\b(?:получаем|подставляя|откуда следует|из этого следует)\b'),
    ('assumption', r'^(?:пусть|предположим|допустим|положим|рассмотрим)\b'),
    ('definition', r'\b(?:определим|обозначим|введ[её]м|назов[её]м|называется|определяется)\b'),
)


def kind(text):
    plain = re.sub(r'\s+', ' ', HEADING.sub('', text)).strip().lower()
    if CYRILLIC_WORD.search(MATH.sub('', plain)):
        for name, pattern in RU_CUES:
            if re.search(pattern, plain):
                return name
    for name, pattern in CUES:
        if re.search(pattern, plain):
            return name
    return 'claim'


def trim(text, a, b):
    """Убирает по краям пробелы и команды-заголовки."""
    b = min(b, len(text))
    a = min(a, b)
    while True:
        while a < b and text[a].isspace():
            a += 1
        while b > a and text[b - 1].isspace():
            b -= 1
        m = HEADING.match(text, a, b)
        if not m:
            return a, b
        a = m.end()


def boundaries(text):
    masked = list(text)
    for m in MATH.finditer(text):
        masked[m.start():m.end()] = 'M' * (m.end() - m.start())
    masked = ''.join(masked)
    russian = CYRILLIC_WORD.search(masked)
    cuts = {0, len(text)}
    for m in re.finditer(r'\n[ \t]*\n', masked):                 # абзац
        after = text[m.end():].lstrip()
        if not after[:1].islower():
            cuts.add(m.end())
    sentence_end = RU_SENTENCE_END if russian else SENTENCE_END
    for m in sentence_end.finditer(masked):
        tail = masked[max(0, m.start() - 6):m.end()]
        ru_tail = masked[max(0, m.start() - 24):m.end()]
        if not ABBR.search(tail) and not (russian and RU_ABBR.search(ru_tail)):
            cuts.add(m.end())
    for m in MATH.finditer(text):                                # точка внутри выносной формулы
        body = m.group()
        if DISPLAY_END.search(body) and re.search(r'\.\s*(?:\\(?:nn|nonumber)\s*|\\label\{[^}]*\}\s*|\\end\{\w+\*?\}\s*|\\ee\w?|\\\]|\$\$)*$', body):
            if text[m.end():].lstrip()[:1].isupper():
                cuts.add(m.end())
    for m in re.finditer(r'\\(?:sub)*section', masked):
        cuts.add(m.start())
    return sorted(cuts)


def segments(text):
    cuts = boundaries(text)
    for a, b in zip(cuts, cuts[1:]):
        a, b = trim(text, a, b)
        if a < b:
            yield a, b, kind(text[a:b])


def main():
    count = Counter()
    for line in sys.stdin:
        doc = json.loads(line)
        count['docs'] += 1
        number = 0
        for a, b, label in segments(doc['text']):
            count['segments'] += 1
            step = doc['text'][a:b]
            if label == 'skip' or not (re.search(r'[A-Za-z]{2}', step)
                                       or CYRILLIC_WORD.search(MATH.sub('', step))):
                count['dropped_not_a_step'] += 1
                continue
            number += 1
            count['steps'] += 1
            print(json.dumps({'step_id': f"{doc['doc_id']}/d{number:03d}", 'doc_id': doc['doc_id'],
                              'span': [a, b], 'text': step, 'kind': label}, ensure_ascii=False))
        if not number:
            print(json.dumps({'doc_id': doc['doc_id'], 'status': 'abstain', 'reason': 'no_steps'}))
            count['abstain'] += 1
    print(json.dumps(count), file=sys.stderr)


if __name__ == '__main__':
    main()
