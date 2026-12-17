"""Каких связей Lean нет в графе PhysKG: по роли, виду цели и тому, как цель записана в тексте.
Сопоставление узлов — как в graph_recheck/eval_edges.py. Запуск: python3 -I missing_edges.py"""
import json, gzip, re, collections, pathlib
M = pathlib.Path('/home/arapus/claude_2course_magistry')
G = json.load(open(M/'external/physkg_v3/out/graph.json'))
D = [json.loads(l) for l in gzip.open(M/'thesis/agent_formalized_tasks/las_v2/dataset/decls_physlib_89365c8.jsonl.gz','rt')]
by = {d['name']: d for d in D}; pos = collections.defaultdict(list)
for d in D: pos[(d['module'], d.get('line'))].append(d['name'])
match = {}
for n in G['nodes']:
    full = f"{n['namespace']}.{n['name']}" if n['namespace'] else n['name']
    d = by.get(full)
    if d and d['module'] == n['module']: match[n['id']] = full
    else:
        c = [x for x in pos.get((n['module'], n['line']), []) if x == n['name'] or x.endswith('.'+n['name'])]
        if len(c) == 1: match[n['id']] = c[0]
S = set(match.values())
node = {match[n['id']]: n for n in G['nodes'] if n['id'] in match}
print('поля узла:', sorted(G['nodes'][0]))
lex = collections.defaultdict(set)
for e in G['edges']:
    if e['src'] in match and e['dst'] in match: lex[(match[e['src']], e['role'])].add(match[e['dst']])
src = {}
def text(d):
    f = M/'external/physkg_v3/physlib'/d['file']
    if f not in src: src[f] = f.read_text(encoding='utf-8').split('\n') if f.exists() else []
    n = node[d['name']]; a = n.get('line'); 
    if not a or not src[f]: return None
    starts = sorted(node[x]['line'] for x in S if by[x]['file'] == d['file'] and node[x].get('line'))
    nxt = next((s for s in starts if s > a), len(src[f])+1)
    return '\n'.join(src[f][a-1:nxt-1])
cache = {}
for role, key, ru in (('usesInType','type_deps','ФОРМУЛИРОВКА'), ('usesInValue','value_deps','ДОКАЗАТЕЛЬСТВО/ТЕЛО')):
    tot = collections.Counter(); miss = collections.Counter(); how = collections.Counter()
    for s in S:
        d = by[s]
        gold = {x for x in (d.get(key) or []) if x in S and x != s}
        got = lex.get((s, role), set())
        if gold - got and s not in cache: cache[s] = text(d)
        for x in gold:
            k = 'экземпляр класса' if by[x]['kind']=='instance' else by[x]['kind']
            tot[k] += 1
            if x in got: continue
            miss[k] += 1
            t = cache.get(s); short = x.split('.')[-1]
            if k == 'экземпляр класса': h = 'экземпляр класса (подставляется Lean)'
            elif t is None: h = 'текст не найден'
            elif x in t: h = 'полное имя есть в тексте'
            elif re.search(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])", t): h = 'есть только короткое имя или .имя'
            else: h = 'имени в тексте нет (неявно)'
            how[h] += 1
    T, Ms = sum(tot.values()), sum(miss.values())
    print(f'\n== {ru}: связей Lean {T}, пропущено {Ms} ({Ms/T:.0%})')
    print(' вид цели: всего / пропущено / доля пропусков')
    for k,v in tot.most_common(7): print(f'  {k}: {v} / {miss[k]} / {miss[k]/v:.0%}')
    print(' почему пропущено:')
    for k,v in how.most_common(): print(f'  {k}: {v} ({v/Ms:.0%})')
