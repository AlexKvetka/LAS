"""Публичные страницы scilibai.ru/solve/eqNN -> polyanin_public.jsonl. Запуск: python3 -I parse_polyanin.py"""
import re, html, json, pathlib
root = pathlib.Path(__file__).resolve().parent
out = []
for f in sorted((root / 'polyanin_public').glob('eq*.html')):
    t = f.read_text(encoding='utf-8')
    s = re.sub(r'<(script|style)\b.*?</\1>', '', t, flags=re.S)
    L = [x.strip() for x in html.unescape(re.sub(r'<[^>]+>', '\n', s)).split('\n') if x.strip()]
    J = '\n'.join(L)
    def after(key):
        return L[L.index(key) + 1] if key in L else None
    def g(p):
        m = re.search(p, J)
        return m.group(1) if m else None
    lean = None
    for pre in re.findall(r'<pre\b[^>]*>(.*?)</pre>', t, flags=re.S):
        c = html.unescape(re.sub(r'<[^>]+>', '', pre))
        if re.search(r'^\s*(noncomputable\s+)?def\s+eq\d+', c, flags=re.M):
            lean = c.strip(); break
    out.append(dict(id=f.stem, category=g(r'Задача %s · ([^\n]+)' % f.stem), equation=g(r'(\\\[.*?\\\])'),
        lean_statement=lean, status=next((x for x in L if x in ('Решена полностью','Найдены все известные решения','Решена частично','Не решена')), None),
        families=g(r'Найдено семейств: (\d+ / \d+)'), judge=g(r'Судья: ([^\n]+)'), trace=g(r'Ход решения: ([^\n]+)'),
        lean_compiles=g(r'Lean: (\d+ / \d+)'), run=g(r'Прогон ([^\n]+)'), tokens=g(r'Токены / время вызовов\n(\d+)'),
        minutes=g(r'Токены / время вызовов\n\d+ / ≈(\d+) мин'), url='https://scilibai.ru/solve/%s/' % f.stem))
(root / 'polyanin_public.jsonl').write_text(''.join(json.dumps(r, ensure_ascii=False) + '\n' for r in out), encoding='utf-8')
import collections
print('задач', len(out))
for k in ('lean_statement','status','tokens','minutes'):
    print(k, 'заполнено', sum(r[k] is not None for r in out))
for k in ('status','run','category'):
    print(k, dict(collections.Counter(r[k] for r in out)))
tok = sorted(int(r['tokens']) for r in out if r['tokens'])
if tok: print('токены медиана', tok[len(tok)//2], 'min', tok[0], 'max', tok[-1])
