import sys, json, subprocess
sys.path.insert(0,'/home/[user]/las_rehearsal/work')
import steps
S=steps.S
json.dump([dict(id=s['id'],text=s['text'],type=s['type'],deps=s['deps'],implicit=s['implicit']) for s in S],open('work/pred_steps.json','w'),ensure_ascii=False,indent=1)
tr=[]; 
for s in S:
    if s['body'] is None:
        tr.append(dict(step_id=s['id'],status='not_formalized' if s['status0']=='not_formalized' else s['status0'],statement=None,note=s['note'])); continue
    b=s['binders'].strip(); stmt=(b+" : "+s['body']) if b else s['body']
    tr.append(dict(step_id=s['id'],binders=b,body=s['body'],statement=stmt,note=s['note']))
json.dump(tr,open('work/translations.json','w'),ensure_ascii=False,indent=1)
print(len(tr))

# ---- tasks
BASE="import @@MOD@@\nimport Mathlib.NumberTheory.FLT.Three\nopen SMCharges SMACCs"
def indent(p): return p
def tasks(S, only=None, overrides=None):
    T=[]
    def th(s,name):
        return f"theorem {name} {s['binders']} : {s['body']} := by\n"+"\n".join("  "+l for l in s['proofs'][0].splitlines())+"\n"
    P11a=[x for x in S if x['id']=='P11a'][0]; P11b=[x for x in S if x['id']=='P11b'][0]
    LEM="\n\n"+th(P11a,"P11a")+"\n"+th(P11b,"P11b")
    for s in S:
        if s['body'] is None: continue
        if only and s['id'] not in only: continue
        hdr=BASE+(LEM if s['header']=="LEMMAS" else "")
        stmt=(s['binders'].strip()+" : "+s['body']) if s['binders'].strip() else s['body']
        T.append(dict(task="typecheck",id=s['id']+"_T",statement=stmt,header=hdr))
        prs=(overrides or {}).get(s['id'],s['proofs'])
        for k,p in enumerate(prs):
            T.append(dict(task="prove",id=f"{s['id']}_P{k}",statement=stmt,proof=p,header=hdr))
        b=s['binders'].strip()
        neg=f"¬ (∀ {b}, {s['body']})" if b else f"¬ ({s['body']})"
        T.append(dict(task="prove",id=s['id']+"_N",statement=neg,header=hdr,
            proof="first\n  | (intro h; norm_num at h)\n  | (intro h; simp at h; omega)\n  | (intro h; simp_all)"))
    return T
if __name__=="__main__":
    import os
    T=tasks(S); json.dump(T,open('work/K/tasks.json','w'),ensure_ascii=False,indent=1); print(len(T),"tasks")

U1="haveI : Unique (Fin (SMSpecies 1).numberCharges) := inferInstanceAs (Unique (Fin 1))"
SIMPS="Finset.univ_unique, Fin.default_eq_zero"
OV={
'P04':["simp [accSU2]", U1+"\nsimp [accSU2, "+SIMPS+"]\nfirst | done | (constructor <;> intro h <;> linarith)"],
'P08':["show (∑ i : Fin 1, (6 * Q S i + 3 * U S i + 3 * D S i + 2 * L S i + E S i)) = 0 ↔ _\nrw [Fin.sum_univ_one]\nconstructor <;> intro h <;> linarith",
       U1+"\nsimp [accGrav, "+SIMPS+"]\nfirst | done | (constructor <;> intro h <;> linarith)"],
'P05':[U1+"\nsimp [accCube, cubeTriLin, TriLinearSymm.toCubic, TriLinearSymm.mk₃, "+SIMPS+"]\nfirst | done | (constructor <;> intro h <;> nlinarith [h])",
       U1+"\nunfold accCube\nsimp [cubeTriLin, TriLinearSymm.toCubic, TriLinearSymm.mk₃, "+SIMPS+"]\nfirst | done | (constructor <;> intro h <;> nlinarith [h])"],
}
