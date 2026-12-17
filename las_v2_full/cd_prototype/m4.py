exec(open('meas2.py').read().split("res=[];cnt")[0].replace("print('statements',len(stm))","print('stm',len(stm))"))
FW=set(getattr(lp,'FIELD_WHITE',set()))
def proj(stmt):
    out=[]
    types={}
    for m in re.finditer(r"[(\[{⦃]\s*([^():{}\[\]⦃⦄]+?)\s*:\s*([A-Z][\w.]*)\s*[)\]}⦄]",stmt):
        for v in m.group(1).split(): types[v]=m.group(2)
    for v,t in types.items():
        for m in re.finditer(r"(?<![\w.])"+re.escape(v)+r"\.([A-Za-z_]\w*)",stmt):
            f=m.group(1)
            if f in FW: continue
            if (t+'.'+f) in SUF or f in {x.split('.')[-1] for x in ()}: continue
            out.append(v+'.'+f+' : '+t)
    return sorted(set(out))
tot=0;fl=0;ex=[]
for s,src in stm.items():
    tot+=1; p=proj(s)
    if p: fl+=1; ex.append((src[:35],p[:3]))
print(tot,fl)
for e in ex[:25]: print(e)
