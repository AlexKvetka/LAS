import json,gzip,statistics,collections,sys
from tokenizers import Tokenizer
from transformers import AutoTokenizer
A=AutoTokenizer.from_pretrained('/home/[user]/claude_lora_on_me/kaggle_jobs/pilot_lora_qwen3_4b_out/result/lora_adapter',use_fast=False)
class _T:
    def encode(s,x):
        class R: pass
        r=R(); r.ids=A.encode(x,add_special_tokens=False); return r
    def id_to_token(s,i): return A.convert_ids_to_tokens(i)
T=_T()
names=[]
for l in gzip.open('../dump/out/decls.jsonl.gz','rt'):
    d=json.loads(l)
    if d['kind'] in('def','structure','inductive'): names.append(d['name'])
phys=[n for n in names if n.split('.')[0] in('Physlib','StandardModel','TwoHiggsDoublet','PhysLean','Physlib') or 'Higgs' in n or 'Anomaly' in n]
def stat(ns,lab):
    c=[len(T.encode(n).ids) for n in ns]
    print(lab,len(ns),'mean',round(statistics.mean(c),1),'median',statistics.median(c),'p90',sorted(c)[int(.9*len(c))],'max',max(c))
stat(names,'defs/structs all')
import random;random.seed(1)
stat(random.sample(names,min(20000,len(names))),'sample')
if phys: stat(phys,'phys-ish')
for s in ['⟨','⟩','∑','∏','∀','∃','→','↔','‖','ℝ','ℚ','₁','²','ᵢ','Φ','η','∫','∂','⁻¹','∑ i ∈ Finset.range n,','PotentialIsStable','TwoHiggsDoublet.gramVector','StandardModel.HiggsVec']:
    ids=T.encode(s).ids; print(repr(s),len(ids),[T.id_to_token(i) for i in ids][:8])
