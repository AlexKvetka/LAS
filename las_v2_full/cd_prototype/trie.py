exec(open('meas2.py').read().split("res=[];cnt")[0].replace("print('statements',len(stm))","print('stm',len(stm))"))
import bisect
allk=sorted(KF|KS|SUF)
def lcp_and_next(tok):
    best=0;nxt=set()
    for i in range(1,len(tok)+1):
        j=bisect.bisect_left(allk,tok[:i])
        if j<len(allk) and allk[j].startswith(tok[:i]): best=i
        else: break
    p=tok[:best]; j=bisect.bisect_left(allk,p)
    while j<len(allk) and allk[j].startswith(p):
        if len(allk[j])>len(p): nxt.add(allk[j][len(p)])
        j+=1
        if len(nxt)>40:break
    return p,sorted(nxt)
for tok in ['PotentialIsBounded','PotentialIsStableXYZ','HiggsVec','J4a']:
    p,n=lcp_and_next(tok); print(tok,'| допустимый префикс:',repr(p),'| след. символы:',''.join(n)[:60])
print('trie keys (names+short+suffix):',len(allk),' pack-only names:',len(names))
