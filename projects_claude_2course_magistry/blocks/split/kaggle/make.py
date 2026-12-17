"""Build a self-contained Kaggle kernel without credentials or annotations."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BLOCK = HERE.parent
METADATA = {
    'id': 'OWNER/split-llm',
    'title': 'split-llm',
    'code_file': 'kernel_script.py',
    'language': 'python',
    'kernel_type': 'script',
    'is_private': True,
    'enable_gpu': True,
    'enable_tpu': False,
    'enable_internet': True,
    'dataset_sources': [],
    'competition_sources': [],
    'kernel_sources': [],
}


def build(output=HERE / 'pkg', *, probe=False):
    with (BLOCK / 'data/docs.jsonl').open(encoding='utf-8') as stream:
        docs = [{key: row[key] for key in ('doc_id', 'text')} for row in map(json.loads, stream)]
    guide = (BLOCK / 'GUIDE.md').read_text(encoding='utf-8')
    # На ядре, отправленном через API, аргументы и переменные задать нельзя: режим пробы вшивается при сборке.
    argv = ['--probe'] if probe else None
    runner = (HERE / 'runner.py').read_text(encoding='utf-8')
    script = (f'{runner}\n\nDOCS = {docs!r}\nGUIDE = {guide!r}\n\n'
              f"if __name__ == '__main__':\n    main(DOCS, GUIDE, {argv!r})\n")
    output.mkdir(parents=True, exist_ok=True)
    (output / 'kernel_script.py').write_text(script, encoding='utf-8')
    (output / 'kernel-metadata.json').write_text(
        json.dumps(dict(METADATA, **({'id': 'OWNER/split-llm-probe', 'title': 'split-llm-probe'} if probe else {})), indent=2) + '\n', encoding='utf-8',
    )


if __name__ == '__main__':
    is_probe = '--probe' in sys.argv[1:]
    build(HERE / ('pkg_probe' if is_probe else 'pkg'), probe=is_probe)
