import json,yaml,glob,sys,collections
S=yaml.safe_load(open('../e1_splitter/blind_steps.yaml'))['steps']
res={}
for f in glob.glob('out/**/results.json',recursive=True):
    for r in json.load(open(f)): res[r['step_id']]=r
NF={'S01':'imported_premise (принимается как посылка)','S02':'imported_premise (принимается как посылка)','S45':'imported_premise (сверка с [9], внешний источник)',
'S47':'нужна новая математика: действие SO(3) на PotentialParameters в PhysLib не определено',
**{s:'вне покрытия PhysLib: параметризация Gunion (λ1..λ7,v,ξ) и чистая алгебра (c)/(d) отсутствуют в пакете' for s in ['S36','S37','S38','S39','S40','S41','S42','S43','S44']},
**{s:'Theorem 1 (итоговая теорема): вне покрытия по условию прогона' for s in ['S25','S26','S32','S33','S34','S35']}}
AO={'S22':"'Clearly these arguments work similarly' (R6) - принято как истинное, MVP1"}
rows=[];cnt=collections.Counter()
for s in S:
    i=s['id']
    if i in AO: st,note='assumed_obvious',AO[i]
    elif i in NF: st,note='not_formalized',NF[i]
    elif i in res:
        r=res[i]
        if r['elaborates']: st,note='translated_ok',''
        else: st,note='translation_failed',(r['errors'][0] if r['errors'] else '').split('\n')[0][:160].replace('|','/')
    else: st,note='MISSING',''
    cnt[st]+=1; rows.append((i,s['kind'],st,note))
print('| id | kind | статус | примечание / первая строка ошибки |\n|---|---|---|---|')
for r in rows: print('| '+' | '.join(r)+' |')
print(); n=len(S)
for k,v in cnt.items(): print(f'- {k}: {v}/{n} = {100*v/n:.0f}%')
