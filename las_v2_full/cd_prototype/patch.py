s=open('meas.py').read()
new='''print('statements',len(stm))
import json as _j
names,fields=G.pack_names(S+'/allpack.md')
KF=set();KS=set();SUF=set()
for full,sh in names.items(): KF.add(full);KS.add(sh)
for fs in fields.values(): KS|=set(fs)
for l in open(S+'/names.jsonl'):
    n=_j.loads(l)['name']; KF.add(n)
    KS.add(n.split('.')[-1])
for k in list(KF):
    parts=k.split('.')
    for i in range(len(parts)): SUF.add('.'.join(parts[i:]))
lp=G._las_pack(); WH=set(getattr(lp,'WHITE',set()))|G.COMMON|G.LEAN_KW
def g7(text):
    header,kind,stmt,proof=G.split_stmt(text)
    bnd=G.bound_names(stmt)|G.local_defs(text)
    out=[];seen=set()
    s=re.sub(r"\\b\\d+(?:\\.\\d+)?\\b"," ",stmt)
    for m in re.finditer(r"(?<![\\w'.])([^\\W\\d][\\w'.]*)",s,re.U):
        tok=m.group(1).rstrip('.')
        if tok in seen: continue
        seen.add(tok); last=tok.split('.')[-1]
        if tok in WH or last in WH or tok in bnd or tok.split('.')[0] in bnd: continue
        if not re.match(r"[A-Za-z]",tok): continue
        if len(tok)<=2 and '.' not in tok: continue
        if tok in KF or last in KS or tok in SUF: continue
        if re.match(r"h[\\w']*$",tok) or re.match(r"[a-z]{1,3}\\d*'?$",tok): continue
        if not (re.search(r"[a-z][A-Z]",tok) or tok[0].isupper() or '.' in tok): continue
        out.append(tok)
    return out
'''
s=s.replace("print('statements',len(stm))",new,1)
a=s.index("    try: fs=[f for f"); b=s.index("    d=src.split")
s=s[:a]+"    toks=g7(t)\n"+s[b:]
open('meas2.py','w').write(s)
