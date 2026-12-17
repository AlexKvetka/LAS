import json,glob,re,collections,sys
exec(open('meas2.py').read().split("res=[];cnt")[0].replace("print('statements',len(stm))","print('stm',len(stm))"))
L2=L
# per-candidate-file
for f in sorted(glob.glob(L+'/e2/candidates_*.json')):
    d=json.load(open(f)); n=0;fl=0;ex=[]
    for r in d:
        s=r.get('lean_statement') or ''
        if not s.strip(): continue
        n+=1; t=g7("theorem t "+s+" := by\n  sorry")
        if t: fl+=1; ex.append((r['step_id'],t))
    print(f.split('/')[-1],n,fl,ex[:8])
# typecheck ground truth
pat=re.compile(r"[Uu]nknown (?:identifier|constant|namespace)|Invalid field|unknown (?:identifier|constant)|invalidField")
for f in sorted(glob.glob(L+'/e2/*/out/results.json')+glob.glob(L+'/e2/*out*/results.json')):
    d=json.load(open(f)); tot=len(d); bad=0; names=[]
    for r in d:
        e=' '.join(r.get('errors') or [])
        m=re.findall(r"[Uu]nknown (?:identifier|constant|namespace) [`']([^`']+)[`']|Invalid field [`']([^`']+)[`']",e)
        if m: bad+=1; names.append((r['step_id'],[a or b for a,b in m][:3]))
    print(f.split('/e2/')[-1],tot,bad,names[:6])
print('----run3')
c=json.load(open(L+'/e2/candidates_run3.json')); r=json.load(open(L+'/e2/run3_out/out/results.json'))
cm={(x['step_id'],x['model']):x for x in c}
for x in r:
    s=cm[(x['step_id'],x['model'])]['lean_statement']; fl=g7("theorem t "+s+" := by\n  sorry") if s else None
    e=' '.join(x.get('errors') or [])
    kinds=set(re.findall(r"error\(?([\w.]*)\)?: (Unknown identifier|Invalid field|Unknown constant|[A-Za-z ]{0,25})",e))
    print(x['step_id'],x['model'][-14:],'elab',x['elaborates'],'G7',fl,'|',[k[1][:22] for k in kinds][:3])
