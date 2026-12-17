#!/usr/bin/env python3
"""Мощность точного двустороннего критерия МакНемара (alpha=0.05) И условия «разность долей >= порога».
q — доля примеров, где B0 и M1 расходятся; d — истинное снижение ложных принятий. Только stdlib."""
from math import lgamma, log, exp
def pmf(n,k,p):
    if p<=0: return 1.0 if k==0 else 0.0
    if p>=1: return 1.0 if k==n else 0.0
    return exp(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)+k*log(p)+(n-k)*log(1-p))
def reject(m):  # порог k: p-value = 2*P(X<=k) < .05
    c=0.0;k=-1
    while 2*(c+pmf(m,k+1,.5))<.05: c+=pmf(m,k+1,.5);k+=1
    return k
CRIT=[reject(m) for m in range(401)]
def power(n,d,q,thr=None):
    pb=(q+d)/(2*q); tot=0.0
    for m in range(n+1):
        wm=pmf(n,m,q)
        if wm<1e-9 or CRIT[m]<0: continue
        for w in range(m+1):  # w — случаи в пользу M1
            if m-w<=CRIT[m] and (thr is None or (2*w-m)/n>=thr-1e-12): tot+=wm*pmf(m,w,pb)
    return tot
if __name__=="__main__":
    print("| n неверных | d | q | мощность критерия | критерий и разность>=15 п.п. |\n|---|---|---|---|---|")
    for q in (0.3,0.4):
        for d in (0.15,0.20,0.25):
            for n in (60,100,150,200):
                print(f"| {n} | {d:.2f} | {q} | {power(n,d,q):.2f} | {power(n,d,q,0.15):.2f} |")
