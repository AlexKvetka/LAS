"""Какие связи PhysKG не подтверждаются Lean. Запуск: python3 -I bad_edges.py"""
import collections, pathlib, io, contextlib
H = pathlib.Path(__file__).resolve().parent
code = (H/'missing_edges.py').read_text().split("cache = {}")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(code)
indeg = collections.Counter(t for v in lex.values() for t in v)
for role, key, other, ru in (('usesInType','type_deps','value_deps','формулировки'), ('usesInValue','value_deps','type_deps','тела')):
    c = collections.Counter(); tg = collections.Counter(); kind_tot = collections.Counter(); kind_bad = collections.Counter(); n = 0
    for (s, r), ts in lex.items():
        if r != role: continue
        d = by[s]
        for x in ts:
            if x == s: continue
            n += 1; kind_tot[by[x]['kind']] += 1
            if x in (d.get(key) or []): continue
            kind_bad[by[x]['kind']] += 1; tg[x] += 1
            short = x.split('.')[-1]
            if x in (d.get(other) or []): c['связь есть, но перепутана роль'] += 1
            elif any(y.split('.')[-1] == short for y in (d.get('type_deps') or []) + (d.get('value_deps') or [])): c['Lean использует другое объявление с тем же коротким именем'] += 1
            elif len(short) <= 2: c['имя из 1-2 букв (похоже на переменную)'] += 1
            else: c['слово в тексте не является ссылкой (поле, переменная, тактика) или иное'] += 1
    bad = sum(c.values())
    print(f'\n== {ru}: лексических связей {n}, не подтверждено в этой роли {bad} ({bad/n:.1%})')
    for k, v in c.most_common(): print(f'  {k}: {v} ({v/bad:.0%})')
    print('  по виду цели (доля неподтверждённых):', {k: f'{kind_bad[k]/v:.0%} из {v}' for k, v in kind_tot.most_common(5)})
    print('  чаще всего ложные цели:', tg.most_common(8))
    print('  доля ложных, приходящаяся на 20 таких целей:', f'{sum(v for _, v in tg.most_common(20))/bad:.0%}')
