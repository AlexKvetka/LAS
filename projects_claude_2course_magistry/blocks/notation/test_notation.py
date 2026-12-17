import json
import subprocess
import sys

from notation import contracts, process


def step(doc_id, article, text, number, kind='claim'):
    start = article.index(text)
    return {'doc_id': doc_id, 'step_id': f'{doc_id}/{number}', 'article_text': article,
            'span': [start, start + len(text)], 'text': text, 'kind': kind}


def test_linked_definitions_indices_and_types():
    intro = 'Пусть m — масса частицы.'
    description = r'Let $v_{1}$ be a real number.'
    statement = r'Тогда $v₁ + m ≥ \alpha_i$ над $\mathbb{R}$.'
    article = f'{intro} {description} {statement}'
    doc = 'source:system'
    rows = [step(doc, article, statement, 'result'), step(doc, article, intro, 'mass', 'definition'),
            step(doc, article, description, 'velocity', 'definition')]
    outputs = list(process(rows))
    assert contracts.assess(2, rows, outputs) == {}
    symbols = {s['symbol']: s for s in outputs[0]['symbols']}
    assert symbols['m'] == {'symbol': 'm', 'meaning': 'масса частицы',
                            'lean_type': None, 'defined_in_step': f'{doc}/mass'}
    assert symbols['v₁']['lean_type'] == 'ℝ'
    assert symbols['v₁']['defined_in_step'] == f'{doc}/velocity'
    assert {'α_i', 'ℝ'} <= symbols.keys()
    assert '≥' not in symbols
    assert symbols['α_i']['defined_in_step'] == rows[0]['step_id']
    assert symbols['ℝ']['lean_type'] == 'Type'


def test_unlinked_context_and_no_future_definition():
    article = 'Пусть q — заряд электрона. Число q сравнивается с x. Пусть x — координата.'
    row = step('source:system', article, 'Число q сравнивается с x.', 'result')
    outputs = list(process([row]))
    assert contracts.assess(2, [row], outputs) == {}
    symbols = {s['symbol']: s for s in outputs[0]['symbols']}
    assert symbols['q']['meaning'] == 'заряд электрона'
    assert symbols['q']['defined_in_step'] == row['step_id']
    assert symbols['x']['meaning'] == row['text'].rstrip('.')


def test_cli_contract_and_no_reference_leak():
    plain = 'This is a paragraph about conservation.'
    doc = 'source:gamma_sigma'
    article = 'Let q: ℕ. ' + plain
    rows = [step(doc, article, 'Let q: ℕ.', 'definition', 'definition'),
            step(doc, article, plain, 'prose')]

    def run(records):
        proc = subprocess.run([sys.executable, '-B', 'notation.py'], text=True,
                              input=contracts.jsonl(records), capture_output=True, check=True)
        return contracts.read_jsonl(proc.stdout.splitlines()), json.loads(proc.stderr)

    outputs, counts = run(rows)
    changed = [dict(row, reference_name='Fake αζ', lean_type='Imaginary') for row in rows]
    assert run(changed) == (outputs, counts)
    assert contracts.assess(2, changed, outputs) == {rows[1]['step_id']: 'no_symbols'}
    assert outputs[0]['symbols'][0]['lean_type'] == 'ℕ'
    assert counts == {'received': 2, 'accepted': 1, 'discarded': 1,
                      'discarded_by_reason': {'no_symbols': 1}}


def test_operators_and_command_after_letter():
    from notation import definitions, extract_step
    text = r'Then $H\psi = E\psi$.'
    row = {'step_id': 'source:t/d1', 'span': [0, len(text)], 'text': text}
    found = [s['symbol'] for s in extract_step(row, definitions(text), [row])['symbols']]
    assert found == ['H', 'ψ', 'E']
