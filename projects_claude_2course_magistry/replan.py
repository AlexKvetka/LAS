"""План: python3 replan.py                      -> статус тикетов
        python3 replan.py change A1 "новый текст" -> тикеты, зависящие от допущения (и их потомки), станут review
        python3 replan.py change P5 "причина"     -> то же от тикета
        python3 replan.py set P1 done"""
import json, sys, pathlib
F = pathlib.Path(__file__).with_name('plan.json')
p = json.loads(F.read_text(encoding='utf-8'))
T = {t['id']: t for t in p['tickets']}
a = sys.argv[1:]
if a[:1] == ['change']:
    key, text = a[1], a[2]
    if key in p['assumptions']:
        p['assumptions'][key] = text
        hit = {i for i, t in T.items() if key in t['assumes']}
    else:
        hit = {key} if T[key] else set()
    while True:
        more = {i for i, t in T.items() if hit & set(t['needs'])} - hit
        if not more: break
        hit |= more
    for i in hit:
        T[i]['status'] = 'review'
        T[i]['why'] = f'{key}: {text}'
    p.setdefault('history', []).append({'changed': key, 'text': text, 'tickets': sorted(hit)})
    F.write_text(json.dumps(p, ensure_ascii=False, indent=1), encoding='utf-8')
elif a[:1] == ['set']:
    T[a[1]]['status'] = a[2]
    F.write_text(json.dumps(p, ensure_ascii=False, indent=1), encoding='utf-8')
for t in p['tickets']:
    wait = [n for n in t['needs'] if T[n]['status'] != 'done']
    print(f"{t['id']} {t['status']:11} {t['title']}" + (f"  (ждёт {','.join(wait)})" if wait else ''))
