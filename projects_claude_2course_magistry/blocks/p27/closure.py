"""Честный добор по графу: к топ-K BM25 добавить определения, на которые ссылаются САМИ найденные кандидаты.
Информация о самой теореме и её модуле не используется. Запрос уже замаскирован (p32_candidates.tsv)."""
import csv, gzip, json, collections, random, statistics, sys
from evaluate import physkg, PHYSKG
D = {d['name']: d for d in map(json.loads, gzip.open('../p11/corpus/out/decls.jsonl.gz', 'rt'))}
phys = lambda m: m.split('.')[0].lower().startswith('phys')
isdef = lambda n: n in D and D[n]['kind'] in ('def', 'structure', 'inductive', 'opaque')
freq = collections.Counter(x for d in D.values() for x in d['type_deps'])
common = {n for n, _ in freq.most_common(300)}          # базовые вещи не добираем
GRAPH = sys.argv[1] if len(sys.argv) > 1 else 'lean'
kg_out = collections.defaultdict(set)
if GRAPH == 'physkg':
    kg, _ = physkg(PHYSKG, D)
    for a, b in kg[1]: kg_out[a].add(b)
refs = lambda s: kg_out[s] if GRAPH == 'physkg' else D[s]['type_deps']
rows = list(csv.DictReader(open('p32_candidates.tsv'), delimiter='\t'))
cohort_key = next(k for k in rows[0] if k in ('cohort', 'sample'))
name_key = next(k for k in rows[0] if k in ('name', 'query', 'theorem', 'task'))
rank = collections.defaultdict(list)
for r in rows:
    rank[r[cohort_key], r[name_key]].append((int(r['rank']), r['candidate']))
res = collections.defaultdict(list); mod = {}
for (cohort, name), cand in rank.items():
    top = [c for _, c in sorted(cand)]
    gold = {x for x in D[name]['type_deps'] if isdef(x) and phys(D[x]['module'])}
    if not gold: continue
    for k in (10, 20, 50):
        seeds = top[:k]
        extra = {x for s in seeds if phys(D[s]['module']) for x in refs(s) if isdef(x) and x != name and x not in common} - set(seeds)
        size = k + len(extra)
        same_size = [c for c in top if c != name][:size]   # сравнение: просто BM25 того же размера (не больше 200)
        res[cohort, k].append((D[name]['module'], size, len(gold & set(seeds)) / len(gold),
                               len(gold & (set(seeds) | extra)) / len(gold), len(gold & set(same_size)) / len(gold),
                               gold <= (set(seeds) | extra), gold <= set(same_size)))
out = []
for (cohort, k), v in sorted(res.items()):
    by = collections.defaultdict(list)
    for r in v: by[r[0]].append(r[3] - r[4])
    mods = sorted(by); rng = random.Random(0)
    boot = sorted((lambda s: sum(sum(by[m]) for m in s) / sum(len(by[m]) for m in s))(rng.choices(mods, k=len(mods))) for _ in range(2000))
    avg = lambda i: sum(r[i] for r in v) / len(v)
    out.append({'cohort': cohort, 'k': k, 'tasks': len(v), 'median_size': statistics.median(r[1] for r in v),
                'bm25_k': round(100 * avg(2), 1), 'plus_graph': round(100 * avg(3), 1), 'bm25_same_size': round(100 * avg(4), 1),
                'diff_ci95': [round(100 * boot[50], 1), round(100 * boot[1949], 1)],
                'all_found_graph': round(100 * avg(5), 1), 'all_found_bm25': round(100 * avg(6), 1)})
json.dump(out, open(f'closure_{GRAPH}.json', 'w'), indent=1)
for r in out: print(r)
