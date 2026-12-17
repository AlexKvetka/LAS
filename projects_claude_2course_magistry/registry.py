"""Единый реестр экспериментов, данных, запусков и документов.
  python3 registry.py                      пересобрать REGISTRY.md и проверить пути
  python3 registry.py add '{"kind":"эксперимент","id":"E09","name":"...","status":"...","result":"...","where":"..."}'
Записи только добавляются; новая запись с тем же id заменяет старую в сводке, история остаётся в registry.jsonl."""
import json, sys, time, pathlib
H = pathlib.Path(__file__).resolve().parent
F = H / 'registry.jsonl'
LAS = pathlib.Path('/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2')
if sys.argv[1:2] == ['add']:
    r = json.loads(sys.argv[2])
    assert {'kind', 'id', 'name', 'status', 'result', 'where'} <= set(r), 'не все поля'
    r.setdefault('added', time.strftime('%Y-%m-%d %H:%M'))
    with F.open('a', encoding='utf-8') as f:
        f.write(json.dumps(r, ensure_ascii=False) + '\n')
rows = {}
for l in F.read_text(encoding='utf-8').splitlines():
    r = json.loads(l); rows[r['id']] = r
def path(w):
    if w.startswith('http') or w.startswith('kaggle:'): return None
    return (LAS / w[4:]) if w.startswith('LAS/') else H / w
missing = []
out = ['# Реестр: эксперименты, данные, запуски, документы', '',
       'Собирается из `registry.jsonl` командой `python3 registry.py`. `LAS/` — `thesis/agent_formalized_tasks/las_v2/` проекта магистратуры.', '']
for kind in dict.fromkeys(r['kind'] for r in rows.values()):
    out += [f'## {kind}', '', '| id | что | статус | итог | где |', '|---|---|---|---|---|']
    for r in rows.values():
        if r['kind'] != kind: continue
        p = path(r['where'])
        if p is not None and not p.exists(): missing.append((r['id'], r['where']))
        out.append(f"| {r['id']} | {r['name']} | {r['status']} | {r['result']} | `{r['where']}` |")
    out.append('')
(H / 'REGISTRY.md').write_text('\n'.join(out), encoding='utf-8')
print(f'записей {len(rows)}, путей не найдено {len(missing)}', missing if missing else '')
