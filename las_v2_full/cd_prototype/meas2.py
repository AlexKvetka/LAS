import json,glob,os,re,sys,collections
sys.path.insert(0,'/home/[user]/claude_2course_magistry/tools')
import las_guards as G
S='/tmp/claude-1000/-home-arapus-claude-2course-magistry/9a69f509-94f6-4739-97ec-2830125c1a16/scratchpad/w'
L='/home/[user]/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2'
stm={}
def walk(o,src):
    if isinstance(o,dict):
        for k in ('statement','lean_statement'):
            v=o.get(k)
            if isinstance(v,str) and len(v)>5: stm.setdefault(v.strip(),src)
        for v in o.values(): walk(v,src)
    elif isinstance(o,list):
        for v in o: walk(v,src)
files=[p for p in glob.glob(L+'/**/*.json',recursive=True)+glob.glob('/home/[user]/las_blind_run/**/*.json',recursive=True) if '/cache/' not in p and 'sealed' not in p.lower() and 'SEALED' not in p]
for p in files:
    try: walk(json.load(open(p)),os.path.relpath(p,L) if p.startswith(L) else p)
    except Exception: pass
print('statements',len(stm))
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
    s=re.sub(r"\b\d+(?:\.\d+)?\b"," ",stmt)
    for m in re.finditer(r"(?<![\w'.])([^\W\d][\w'.]*)",s,re.U):
        tok=m.group(1).rstrip('.')
        if tok in seen: continue
        seen.add(tok); last=tok.split('.')[-1]
        if tok in WH or last in WH or tok in bnd or tok.split('.')[0] in bnd: continue
        if not re.match(r"[A-Za-z]",tok): continue
        if len(tok)<=2 and '.' not in tok: continue
        if tok in KF or last in KS or tok in SUF: continue
        if re.match(r"h[\w']*$",tok) or re.match(r"[a-z]{1,3}\d*'?$",tok): continue
        if not (re.search(r"[a-z][A-Z]",tok) or tok[0].isupper() or '.' in tok): continue
        out.append(tok)
    return out

dump=[S+'/names.jsonl']
res=[];cnt=collections.Counter();bysrc=collections.defaultdict(lambda:[0,0])
for s,src in stm.items():
    t="theorem t "+s+" := by\n  sorry"
    toks=g7(t)
    d=src.split('/')[0]
    bysrc[d][0]+=1; bysrc[d][1]+= 1 if toks else 0
    if toks: res.append((src,s[:90],toks)); cnt.update(toks)
print('with not_found',len(res),'of',len(stm))
print(dict(bysrc))
print(cnt.most_common(40))
json.dump(res,open(S+'/res.json','w'),ensure_ascii=False)
