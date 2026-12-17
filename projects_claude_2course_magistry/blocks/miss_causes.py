"""Для пропущенных связей, где имя цели видно в тексте: какое правило resolve() в legacy/build_graph.py их отбрасывает.
Запуск: python3 -I miss_causes.py (использует начало missing_edges.py)."""
import collections, re, pathlib, io, contextlib
H = pathlib.Path(__file__).resolve().parent
code = (H/'missing_edges.py').read_text().split("cache = {}")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(code)
allnodes = {n['id']: n for n in G['nodes']}
by_short = collections.defaultdict(list)
for n in G['nodes']:
    if not n['anonymous']: by_short[n['name']].append(n)
imports = {}
def imps(mod):
    if mod not in imports:
        f = M/'external/physkg_v3/physlib'/(mod.replace('.','/')+'.lean')
        imports[mod] = set(re.findall(r'^(?:public |meta )*import\s+(?:all )?([\w.]+)', f.read_text(), re.M)) if f.exists() else set()
    return imports[mod]
for role, key, ru in (('usesInType','type_deps','формулировки'), ('usesInValue','value_deps','тела')):
    c = collections.Counter(); total = 0
    for s in S:
        d = by[s]; gold = {x for x in (d.get(key) or []) if x in S and x != s and by[x]['kind'] != 'instance'}
        got = lex.get((s, role), set())
        if not gold - got: continue
        t = text(d)
        if t is None: continue
        mod = d['module']
        for x in gold - got:
            n = node[x]; short = x.split('.')[-1]
            if not re.search(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])", t): continue
            total += 1
            nm = n['name']
            if '.' in nm: c['имя узла составное (A.b), а разбор режет текст по точкам'] += 1; continue
            cands = by_short.get(nm, [])
            own = [m for m in cands if m['module'] == mod]
            if len(own) > 1: c['несколько одноимённых в своём файле: связь выброшена'] += 1
            elif len(own) == 1:
                c['одноимённый в своём файле перехватил ссылку' if own[0]['id'] != n['id'] else 'прочее'] += 1
            else:
                hit = [m for m in cands if m['module'] in imps(mod)]
                if n['module'] not in imps(mod): c['цель подключена не прямым import, а по цепочке'] += 1
                elif len(hit) > 1: c['несколько одноимённых среди import: связь выброшена'] += 1
                else: c['прочее'] += 1
    print(f'\n== {ru}: пропущено при видимом имени {total}')
    for k, v in c.most_common(): print(f'  {k}: {v} ({v/total:.0%})')
