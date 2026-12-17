import json, subprocess, hashlib, os
R='/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/textsynth/run/'
LV='/home/arapus/claude_2course_magistry/thesis/agent_formalized_tasks/las_v2/'
steps=json.load(open(R+'../blind_steps.json'))
tr=json.load(open(R+'translations.json')); nf=json.load(open(R+'notformalized.json'))
res={}
for o in ['out1','out2','out3','out4']:   # later runs override
    for r in json.load(open(R+o+'/out/results.json')):
        res[r['id']]=dict(r,run=o)
STD={'propext','Classical.choice','Quot.sound'}
def good(r): return r and r['ok'] and set(r.get('axioms') or [])<=STD
dec={}; rec={}
for s in steps:
    i=s['id']
    if i in nf: dec[i]='abstain'; rec[i]=dict(decision='abstain',reason='not_formalized',detail=nf[i]); continue
    t=res.get(i+'_typecheck'); S=res.get(i+'_S'); N=res.get(i+'_N')
    if good(S): d,why='accept','proved_in_kernel'
    elif good(N): d,why='reject','negation_proved_in_kernel'
    elif not t or not t['ok']: d,why='abstain','translation_failed'
    else: d,why='abstain','unproven'
    dec[i]=d; rec[i]=dict(decision=d,reason=why,lean=tr[i]['stmt'],note=tr[i]['note'],
        S=dict(ok=S['ok'],axioms=S['axioms'],run=S['run']),N=dict(ok=N['ok'],axioms=N['axioms'],run=N['run']))
json.dump(dec,open(R+'decisions.json','w'),ensure_ascii=False,indent=1)
json.dump(rec,open(R+'step_records.json','w'),ensure_ascii=False,indent=1)
# cache
pack={'case2':LV+'e2e1/pack_anomaly_bodies.md','case3':LV+'e2e2/pack_u1_bodies.md'}
for s in steps:
    i=s['id']; tmp=f'/tmp/claude-1000/ts_{i}.txt'; open(tmp,'w').write(s['text'])
    sha=hashlib.sha256(open(pack[s['case']],'rb').read()).hexdigest()[:16]
    k=subprocess.check_output(['python3','/home/arapus/claude_2course_magistry/tools/las_cache.py','key','--stage','textsynth_blind','--input-file',tmp,'--pack-sha',sha,'--model','sonnet-5.5','--prompt-v','blind1','--env','6231fbb']).decode().strip()
    rf=f'/tmp/claude-1000/ts_{i}.json'; json.dump(rec[i],open(rf,'w'),ensure_ascii=False)
    subprocess.check_call(['python3','/home/arapus/claude_2course_magistry/tools/las_cache.py','put',k,'--result-file',rf,'--meta',json.dumps({'case':s['case'],'step':i,'task':'textsynth_blind'})])
from collections import Counter
print(Counter(dec.values())); print(dec)
