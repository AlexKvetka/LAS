"""Режет фиксированные фрагменты статей из LaTeX в data/docs.jsonl (вход блока 1) и data/<имя>.txt."""
import json, re
from pathlib import Path

H = Path(__file__).resolve().parent
# имя: (начальная строка, конечная строка включительно) в data/raw/<имя>/main.tex
FRAGMENTS = {'1907.00514v3': (203, 326), '1912.04804v3': (130, 377), 'hep-ph_0605184v2': (826, 1267)}


def clean(tex):
    tex = re.sub(r'(?m)^[ \t]*%.*\n', '', tex)          # строки-комментарии
    tex = re.sub(r'(?<!\\)%.*', '', tex)                # хвостовые комментарии
    return re.sub(r'\n{3,}', '\n\n', tex).strip() + '\n'


docs = []
for name, (a, b) in FRAGMENTS.items():
    lines = (H / 'data/raw' / name / 'main.tex').read_text(encoding='utf-8', errors='replace').split('\n')
    text = clean('\n'.join(lines[a - 1:b]).replace('\\begin{document}', ''))
    (H / 'data' / f'{name}.txt').write_text(text, encoding='utf-8')
    docs.append({'doc_id': f'source:arxiv-{name}', 'text': text, 'synthetic': False, 'name': name})
(H / 'data/docs.jsonl').write_text(''.join(json.dumps(d, ensure_ascii=False) + '\n' for d in docs), encoding='utf-8')
for d in docs:
    print(d['name'], len(d['text']))
