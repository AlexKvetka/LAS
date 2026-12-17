import json
from split import segments
from evaluate import parse, score

T = ('Let $x$ be real. We define\n\\begin{equation}\ny = x^2.\n\\end{equation}\nHence $y\\geq 0$, see e.g. '
     'Ref. [1].\n')


def test_sentences_and_display():
    got = [(T[a:b][:6], k) for a, b, k in segments(T)]
    assert got == [('Let $x', 'assumption'), ('We def', 'definition'), ('Hence ', 'derivation')]


def test_parse_rejects_changed_text():
    assert parse('⟦claim⟧A b. ⟦skip⟧C.', 'A b. C.') == [(0, 4, 'claim')]
    try:
        parse('⟦claim⟧A B.', 'A b.')
    except ValueError:
        return
    raise AssertionError


def test_score_controls():
    gold = {'d': [(a, b, k) for a, b, k in segments(T)]}
    assert score(gold, gold, {'d': T})['total']['f1'] == 1
    shifted = {'d': [(a + 25, b + 25, k) for a, b, k in gold['d']]}
    assert score(gold, shifted, {'d': T})['total']['f1'] < 0.5


def test_russian_sentence_boundaries_and_kinds():
    text = ('Пусть $x$ положителен, см. рис. 2. Обозначим квадрат через $y$. '
            'Следовательно, $y$ положителен. Рассмотрим случай $x=1$. Ёмкость равна двум.')
    assert [(text[a:b], label) for a, b, label in segments(text)] == [
        ('Пусть $x$ положителен, см. рис. 2.', 'assumption'),
        ('Обозначим квадрат через $y$.', 'definition'),
        ('Следовательно, $y$ положителен.', 'derivation'),
        ('Рассмотрим случай $x=1$.', 'assumption'),
        ('Ёмкость равна двум.', 'claim'),
    ]


def test_cli_russian_fixtures_and_english_baseline():
    from pathlib import Path
    import subprocess
    import sys

    here = Path(__file__).resolve().parent
    fixtures = here.parent / 'contracts/fixtures'

    def split_file(path):
        return subprocess.check_output([sys.executable, str(here / 'split.py')], input=path.read_bytes())

    actual = [json.loads(row) for row in split_file(fixtures / '1.in.jsonl').splitlines()]
    expected = [json.loads(row) for row in (fixtures / '1.out.jsonl').read_bytes().splitlines()]
    keys = ('doc_id', 'span', 'text', 'kind')
    assert [{k: row[k] for k in keys} for row in actual] == [
        {k: row[k] for k in keys} for row in expected
    ]
    assert split_file(here / 'data/docs.jsonl') == (here / 'data/steps_rules.jsonl').read_bytes()
