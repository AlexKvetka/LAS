"""Контроли: (1) весь модуль цели удалён из корпуса, эталон только вне модуля; (2) популярность без запроса; (3) без 100 самых частых зависимостей (хабов)."""
import json,collections,pathlib,random
exec(pathlib.Path('retrieval_closure_2026_12_03/eval.py').read_text().split("cards=[i")[0])
cards=[i for i,r in enumerate(R) if r.get('is_theorem') and len((r.get('docstring') or '').split())>=8 and len(deps[i])>=3]
random.seed(20261203); sample=random.sample(cards,min(1500,len(cards)))
freq=collections.Counter(x for d in deps for x in d); popular=[i for i,_ in freq.most_common()]; hubs=set(popular[:100])
def closure(order,n,s,banned):
    P=[];seen=set(banned)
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
res=collections.defaultdict(lambda:[0.0,0,0])
for i in sample:
    own=set(mod[R[i]['module']]); o_all=rank(R[i]['docstring'],i); o=[x for x in o_all if x not in own]
    for setting,order,banned,g in [('module_removed',o,own,set(deps[i])-own),('module_removed_nohubs',o,own,set(deps[i])-own-hubs)]:
        if not g: continue
        for n in (50,200,1000):
            V={'bm25':set(order[:n]),'closure':closure(order,n,n//10,banned),'popular_only':set([x for x in popular if x not in banned][:n])}
            for k,P in V.items():
                a=res[(setting,n,k)];a[0]+=len(g&P)/len(g);a[1]+=g<=P;a[2]+=1
out=[{'setting':s,'pool':n,'method':k,'cards':a[2],'mean_recall':round(a[0]/a[2],3),'all_found_share':round(a[1]/a[2],3)} for (s,n,k),a in sorted(res.items())]
json.dump(out,open('retrieval_closure_2026_12_03/controls.json','w'),indent=1)
for r in out: print(r['setting'],r['pool'],r['method'],r['cards'],r['mean_recall'],r['all_found_share'])
