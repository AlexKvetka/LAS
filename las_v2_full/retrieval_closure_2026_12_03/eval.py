"""Поиск как замыкание: сравнение при РАВНОМ размере пула. Запрос = docstring теоремы PhysLib, эталон = PhysLib-объявления из её ТИПА (type_deps).
Сама теорема удалена из корпуса. Без обучения. Запуск из las_v2: python3 retrieval_closure_2026_12_03/eval.py"""
import gzip,json,re,math,random,collections,pathlib
R=[json.loads(l) for l in gzip.open('dataset/decls_physlib_89365c8.jsonl.gz','rt')]
N=len(R); idx={r['name']:i for i,r in enumerate(R)}
def toks(s):
    s=re.sub(r'([a-z])([A-Z])',r'\1 \2',s or '')
    return [t for t in re.findall(r'[A-Za-z]{2,}|[0-9]+',s.lower())]
docs=[collections.Counter(toks(r['name'])*2+toks(r.get('docstring'))+toks(r.get('type'))) for r in R]
dl=[sum(d.values()) for d in docs]; avg=sum(dl)/N
post=collections.defaultdict(list)
for i,d in enumerate(docs):
    for t,f in d.items(): post[t].append((i,f))
def rank(q,drop):
    s=collections.defaultdict(float)
    for t in set(toks(q)):
        p=post.get(t)
        if not p: continue
        idf=math.log(1+(N-len(p)+.5)/(len(p)+.5))
        for i,f in p: s[i]+=idf*f*2.2/(f+1.2*(.25+.75*dl[i]/avg))
    s.pop(drop,None)
    return sorted(s,key=lambda i:(-s[i],i))
deps=[[idx[x] for x in (r.get('type_deps') or []) if x in idx and idx[x]!=i] for i,r in enumerate(R)]
mod=collections.defaultdict(list)
for i,r in enumerate(R): mod[r['module']].append(i)
def pool_closure(order,n,s,drop):
    """top-s затравок + транзитивные зависимости их типов, остаток бюджета n добирается BM25."""
    P=[];seen={drop}
    for seed in order[:s]:
        st=[seed]
        while st and len(P)<n:
            x=st.pop(0)
            if x in seen: continue
            seen.add(x);P.append(x);st+=deps[x]
    for x in order:
        if len(P)>=n: break
        if x not in seen: seen.add(x);P.append(x)
    return set(P)
def pool_module(order,n,s,drop):
    P=[];seen={drop}
    for seed in order[:s]:
        for x in mod[R[seed]['module']]:
            if len(P)>=n: break
            if x not in seen: seen.add(x);P.append(x)
    for x in order:
        if len(P)>=n: break
        if x not in seen: seen.add(x);P.append(x)
    return set(P)
cards=[i for i,r in enumerate(R) if r.get('is_theorem') and len((r.get('docstring') or '').split())>=8 and len(deps[i])>=3]
random.seed(20261203); sample=random.sample(cards,min(1500,len(cards)))
res=collections.defaultdict(lambda:[0.0,0])
for i in sample:
    o=rank(R[i]['docstring'],i); g=set(deps[i])
    for n in (50,200,1000):
        V={'bm25':set(o[:n]),'closure_s':pool_closure(o,n,n//10,i),'module':pool_module(o,n,3 if n<1000 else 20,i)}
        for k,P in V.items():
            a=res[(n,k)]; a[0]+=len(g&P)/len(g); a[1]+=g<=P
out={'corpus':N,'cards_eligible':len(cards),'sample':len(sample),'mean_gold':sum(len(deps[i]) for i in sample)/len(sample),
     'results':[{'pool':n,'method':k,'mean_recall':round(a[0]/len(sample),3),'all_found_share':round(a[1]/len(sample),3)} for (n,k),a in sorted(res.items())]}
# пилот: сколько затравок нужно, чтобы замыкание типов покрыло ручные 12
d=json.load(open('article_retrieval_pilot_2026_12_03/results.json')); ranks=d['bm25']['gold_ranks']
gold=[idx[x] for x in ranks if x in idx]
def clos(x):
    seen=set();st=[x]
    while st:
        y=st.pop()
        if y not in seen: seen.add(y);st+=deps[y]
    return seen
C={x:clos(x) for x in range(N)}
left=set(gold);cover=[]
while left:
    best=max(range(N),key=lambda x:(len(C[x]&left),-len(C[x])))
    cover.append((R[best]['name'],len(C[best]&left),len(C[best])));left-=C[best]
out['pilot_gold']=len(gold); out['pilot_min_seeds_greedy']=cover
out['pilot_pool']={}
o=rank(d['query'],-1)
for n in (200,500,1000,1600):
    out['pilot_pool'][n]={'bm25':len(set(gold)&set(o[:n])),'closure':len(set(gold)&pool_closure(o,n,n//10,-1)),'module':len(set(gold)&pool_module(o,n,20,-1))}
json.dump(out,open('retrieval_closure_2026_12_03/results.json','w'),ensure_ascii=False,indent=1)
print(json.dumps(out,ensure_ascii=False,indent=1))
