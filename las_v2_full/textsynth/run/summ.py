import json,sys
d=json.load(open(sys.argv[1]))
for r in d:
    if r['task']=='raw': print(r['id'],'RAW\n',r['out'][:3500]); continue
    print(r['id'],r['task'],'ok' if r['ok'] else 'FAIL',r.get('axioms'),'' if r['ok'] else ' | '.join(r['errors'][:4])[:int(sys.argv[2]) if len(sys.argv)>2 else 400])
