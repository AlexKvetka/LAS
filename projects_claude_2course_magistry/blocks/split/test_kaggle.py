import json
from pathlib import Path
import runpy
import subprocess
import sys

import pytest

from evaluate import load, parse, score

HERE = Path(__file__).resolve().parent
CONTRACTS = HERE.parent / 'contracts'
FIXTURES = CONTRACTS / 'fixtures'


def read_rows(path):
    return [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines()]


def check_contract(output):
    subprocess.run([sys.executable, str(CONTRACTS / 'contracts.py'), 'check', '1', 'out',
                    str(output / 'steps_llm.jsonl')], check=True)


@pytest.fixture
def kernel(tmp_path):
    make = runpy.run_path(str(HERE / 'kaggle/make.py'))
    package = tmp_path / 'pkg'
    make['build'](package)
    metadata = json.loads((package / 'kernel-metadata.json').read_text(encoding='utf-8'))
    assert metadata['id'] == 'OWNER/split-llm'
    assert metadata['is_private'] and metadata['enable_gpu'] and metadata['enable_internet']
    built = runpy.run_path(str(package / metadata['code_file']))
    assert built['GUIDE'] == (HERE / 'GUIDE.md').read_text(encoding='utf-8')
    assert built['DOCS'] == [
        {key: row[key] for key in ('doc_id', 'text')} for row in read_rows(HERE / 'data/docs.jsonl')
    ]
    return built


def test_chunks_preserve_text_and_prefer_paragraphs(kernel):
    text = 'Первый.\r\n\r\nВторой.\n\nДлинный абзац ' + 'x' * 30 + '\n'
    chunks = list(kernel['chunks'](text, 16))
    assert chunks[0] == (0, 'Первый.\r\n\r\n')
    assert chunks[1] == (len(chunks[0][1]), 'Второй.\n\n')
    assert ''.join(piece for _, piece in chunks) == text
    for offset, piece in chunks:
        assert 0 < len(piece) <= 16
        assert piece == text[offset:offset + len(piece)]


def test_score_controls_and_counted_failures(kernel, tmp_path):
    assumption = 'Пусть натуральное число n положительно.'
    definition = 'Определим последовательность a_n = n + 1.'
    skip = 'Подробности программы вычислений приведены ниже.'
    claim = 'Последовательность строго возрастает.'
    text = f'{assumption} {definition} {skip}\n\n{claim}'
    marked = f'⟦assumption⟧{assumption} ⟦definition⟧{definition} ⟦skip⟧{skip}\n\n⟦claim⟧{claim}'
    doc_id = 'source:control'
    docs = [dict(doc_id=doc_id, text=text)]
    gold = {doc_id: parse(marked, text)}
    first = [dict(start=anchor, kind=kind) for anchor, kind in
             [(assumption, 'assumption'), (definition, 'definition'), (skip, 'skip')]]
    response = json.dumps(first, ensure_ascii=False)
    ideal = tmp_path / 'ideal'

    def fake(system, excerpt):
        assert kernel['GUIDE'] in system
        if excerpt.startswith(assumption):
            return response
        assert read_rows(ideal / 'raw.jsonl')[0]['response'] == response
        return json.dumps([dict(start=claim, kind='claim')])

    kernel['run'](docs, kernel['GUIDE'], fake, ideal, chunk_chars=text.index(claim))
    check_contract(ideal)
    predicted = load(ideal / 'steps_llm.jsonl')
    assert predicted == gold
    assert score(gold, predicted, {doc_id: text})['total']['f1'] == 1.0

    damaged = tmp_path / 'damaged'
    bad = iter([json.dumps([first[0], dict(start='нет в тексте', kind='definition'),
                            dict(start=definition, kind=[]), first[2]]), 'not JSON'])
    counts = kernel['run'](docs, kernel['GUIDE'], lambda *_: next(bad), damaged,
                           chunk_chars=text.index(claim))
    assert score(gold, load(damaged / 'steps_llm.jsonl'), {doc_id: text})['total']['f1'] < 1.0
    assert counts['unmatched_starts'] == counts['unparsed_responses'] == counts['invalid_entries'] == 1
    assert counts['chunks_without_steps'] == 1
    assert json.loads((damaged / 'counts.json').read_text()) == counts
    check_contract(damaged)


def test_fake_generator_on_contract_fixtures_and_probe(kernel, tmp_path, monkeypatch):
    docs = read_rows(FIXTURES / '1.in.jsonl')
    expected = read_rows(FIXTURES / '1.out.jsonl')
    replies = {}
    for doc, step in zip(docs, expected):
        starts = [dict(start=step['text'][:25], kind=step['kind'])]
        if step['span'][0]:
            starts.insert(0, dict(start=doc['text'][:25], kind='skip'))
        replies[doc['text']] = '```json\n' + json.dumps(starts) + '\n```'

    fake = lambda _, excerpt: replies[excerpt]
    kernel['main'](docs, kernel['GUIDE'], ['--output-dir', str(tmp_path)],
                   generator_factory=lambda: fake)
    check_contract(tmp_path)
    assert load(tmp_path / 'steps_llm.jsonl') == load(FIXTURES / '1.out.jsonl')

    probe = tmp_path / 'probe'
    monkeypatch.setenv('SPLIT_OUTPUT_DIR', str(probe))
    monkeypatch.setenv('SPLIT_PROBE', '1')
    kernel['main'](docs, kernel['GUIDE'], [], generator_factory=lambda: fake)
    assert read_rows(probe / 'steps_llm.jsonl') == read_rows(tmp_path / 'steps_llm.jsonl')[:1]
    assert len(read_rows(probe / 'raw.jsonl')) == 1


def test_probe_package_is_baked_in(tmp_path):
    make = runpy.run_path(str(HERE / 'kaggle/make.py'))
    make['build'](tmp_path / 'full')
    make['build'](tmp_path / 'probe', probe=True)
    full, probe = ((tmp_path / n / 'kernel_script.py').read_text(encoding='utf-8') for n in ('full', 'probe'))
    assert full.endswith('main(DOCS, GUIDE, None)\n') and probe.endswith("main(DOCS, GUIDE, ['--probe'])\n")
    assert full.rsplit('main(', 1)[0] == probe.rsplit('main(', 1)[0]
