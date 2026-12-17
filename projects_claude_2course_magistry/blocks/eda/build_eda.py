import nbformat as nbf
from nbclient import NotebookClient
C=[]
md=lambda s:C.append(nbf.v4.new_markdown_cell(s.strip()))
code=lambda s:C.append(nbf.v4.new_code_cell(s.strip()))
md('''
# Данные для поиска посылок: обзор
Корпус `blocks/p11/corpus/out/decls.jsonl.gz` (объявления Lean: физика PhysLib и Mathlib).
**Посылка** здесь = ссылка на объявление, которую видит Lean. Это «использовано», а не «нужно было подать модели».
**Запрос** при обучении = описание (docstring) теоремы, **ответы** = теоремы из её доказательства.
''')
code('''
import json, gzip, re, collections, statistics, pandas as pd, matplotlib.pyplot as plt
D=[json.loads(l) for l in gzip.open('../p11/corpus/out/decls.jsonl.gz','rt')]
by={d['name']:d for d in D}
thm={d['name'] for d in D if d['is_theorem']}
def src(m): return 'физика' if m.split('.')[0] in ('PhysLib','Physlib','PhysLean') else ('Mathlib' if m.startswith('Mathlib') else 'прочее')
def doc(d): return (d.get('docstring') or '').strip()
def prem(d): return (set(d['value_deps'])&thm)-{d['name']}      # теоремы в доказательстве
def stmt(d): return set(d['type_deps'])-{d['name']}             # все имена в формулировке
BLUE='#2a78d6'
plt.rcParams.update({'axes.spines.top':False,'axes.spines.right':False,'axes.grid':True,'grid.alpha':.25,'axes.axisbelow':True,'figure.dpi':110})
def barh(s,title,xlabel,fmt='{:.0f}'):
    fig,ax=plt.subplots(figsize=(8,.38*len(s)+1.1))
    ax.barh(range(len(s)),s.values,color=BLUE,height=.65); ax.set_yticks(range(len(s)),s.index); ax.invert_yaxis()
    for i,v in enumerate(s.values): ax.annotate(fmt.format(v),(v,i),xytext=(4,0),textcoords='offset points',va='center',fontsize=9)
    ax.set_title(title,loc='left'); ax.set_xlabel(xlabel); ax.margins(x=.12); ax.grid(axis='y',visible=False); plt.show()
print('объявлений:',len(D),' теорем:',len(thm))
''')
md('## 1. Сколько чего есть')
code('''
rows=[]
for s in ['физика','Mathlib','прочее']:
    A=[d for d in D if src(d['module'])==s]; T=[d for d in A if d['is_theorem']]
    W=[d for d in T if doc(d)]; P=[d for d in W if prem(d)]
    rows.append((s,len(A),len(T),len(W),len(P),sum(len(prem(d)) for d in P)))
pd.DataFrame(rows,columns=['источник','объявлений','теорем','теорем с описанием','из них с посылками','пар «описание → посылка»']).set_index('источник')
''')
md('## 2. Сколько посылок у физической теоремы\nГистограммы обрезаны на 100: всё, что больше, собрано в последнем столбике.')
code('''
PT=[d for d in D if d['is_theorem'] and src(d['module'])=='физика']
series={'теоремы в доказательстве':[len(prem(d)) for d in PT],'все имена в формулировке':[len(stmt(d)) for d in PT]}
for name,v in series.items():
    fig,ax=plt.subplots(figsize=(8,3)); ax.hist([min(x,100) for x in v],bins=range(0,106,5),color=BLUE,edgecolor='white',linewidth=1.5)
    ax.set_title(f'{name}: медиана {statistics.median(v):.0f}, максимум {max(v)}',loc='left'); ax.set_xlabel('посылок у теоремы'); ax.set_ylabel('теорем'); plt.show()
q=lambda v,p:sorted(v)[int(p*(len(v)-1))]
pd.DataFrame({n:{'медиана':q(v,.5),'75%':q(v,.75),'90%':q(v,.9),'99%':q(v,.99),'максимум':max(v),'доля >20, %':round(100*sum(x>20 for x in v)/len(v),1),'доля без посылок, %':round(100*sum(x==0 for x in v)/len(v),1)} for n,v in series.items()}).T
''')
md('## 3. Откуда берутся посылки (теоремы в доказательствах физики)')
code('''
area=lambda m:(m.split('.')+[''])[1]
c=collections.Counter(); ml=collections.Counter()
for d in PT:
    for x in prem(d):
        e=by[x]; m=e['module']
        if m==d['module']: c['тот же файл']+=1
        elif src(m)=='физика': c['тот же раздел физики' if area(m)==area(d['module']) else 'другой раздел физики']+=1
        else:
            c[src(m)]+=1
            if src(m)=='Mathlib': ml[area(m)]+=1
s=pd.Series(dict(c.most_common())); barh(100*s/s.sum(),'Источник посылок','доля ссылок, %','{:.1f}%')
barh(100*pd.Series(dict(ml.most_common(10)))/sum(ml.values()),'Какие разделы Mathlib (10 крупнейших)','доля ссылок в Mathlib, %','{:.1f}%')
''')
md('## 4. Самые частые посылки\nЧастые базовые леммы, вероятно, не нужно подавать модели (гипотеза, не проверено).')
code('''
freq=collections.Counter(x for d in PT for x in prem(d))
barh(pd.Series(dict(freq.most_common(20))),'20 самых частых теорем-посылок в физике','в скольких теоремах использована')
tot=sum(freq.values())
print('разных посылок:',len(freq))
for k in (20,100,500,2000): print(f'топ-{k} покрывают {100*sum(v for _,v in freq.most_common(k))/tot:.1f}% всех ссылок')
''')
md('## 5. Разделы физики')
code('''
g=collections.defaultdict(list)
for d in PT: g[area(d['module'])].append(d)
pd.DataFrame([(a,len(v),sum(bool(doc(d)) for d in v),statistics.median(len(prem(d)) for d in v)) for a,v in g.items()],
             columns=['раздел','теорем','с описанием','медиана посылок']).sort_values('теорем',ascending=False).set_index('раздел')
''')
md('## 6. Описания (это будущие запросы)\nПроверка утечки: как часто описание прямо называет одну из своих посылок.')
code('''
W=[d for d in PT if doc(d) and prem(d)]
L=[len(doc(d)) for d in W]
fig,ax=plt.subplots(figsize=(8,3)); ax.hist([min(x,400) for x in L],bins=range(0,421,20),color=BLUE,edgecolor='white',linewidth=1.5)
ax.set_title(f'Длина описания: медиана {statistics.median(L):.0f} символов (больше 400 собрано в конце)',loc='left'); ax.set_xlabel('символов'); ax.set_ylabel('теорем'); plt.show()
def leaks(d):
    words=set(re.findall(r"[A-Za-z_][A-Za-z0-9_'.]*",doc(d)))
    words={w.strip('.') for w in words}
    return [x for x in prem(d) if x in words or (x.split('.')[-1] in words and ('_' in x.split('.')[-1]))]
bad=[d for d in W if leaks(d)]
print(f'описаний с именем своей посылки: {len(bad)} из {len(W)} ({100*len(bad)/len(W):.1f}%); это нижняя оценка по точному совпадению имени')
''')
md('## 7. Примеры пар (случайные, seed 0)')
code('''
import random
for d in random.Random(0).sample(W,6):
    p=sorted(prem(d))
    print('ЗАПРОС :',' '.join(doc(d).split())[:240]); print('ТЕОРЕМА:',d['name']); print(f'ПОСЫЛКИ ({len(p)}):',', '.join(p[:8])+(' …' if len(p)>8 else '')); print('-'*100)
''')
md('''
## 8. Очистка от служебных «посылок» (важно)
Раздел 4 показывает: самые частые ссылки порождены тактиками (`ring`, `norm_num`) и механизмом экземпляров. Человек их не выбирает, подавать модели их незачем.
Фильтр ниже **грубый, по именам и модулям**: убирает модули `Mathlib.Tactic*`, имена `Mathlib.*`, экземпляры (`inst…`, `…to_Xxx`, `toXxx`). Что-то лишнее может остаться или пропасть.
''')
code('''
def service(x):
    last=x.split('.')[-1]
    return by[x]['module'].startswith('Mathlib.Tactic') or x.startswith('Mathlib.') or last.startswith('inst') or bool(re.match(r'to(_)?[A-Za-z]*[A-Z]',last)) or x=='RingHomInvPair.ids'
def clean(d): return {x for x in prem(d) if not service(x)}
def row(f):
    v=sorted(len(f(d)) for d in PT); n=len(v)
    refs=[(d,x) for d in PT for x in f(d)]
    return {'ссылок всего':len(refs),'медиана на теорему':v[n//2],'90% не больше':v[int(.9*(n-1))],'максимум':v[-1],'доля >20, %':round(100*sum(x>20 for x in v)/n,1),
            'из Mathlib, %':round(100*sum(src(by[x]['module'])=='Mathlib' for d,x in refs)/len(refs),1)}
pd.DataFrame({'как было':row(prem),'после фильтра':row(clean)}).T
''')
code('''
f2=collections.Counter(x for d in PT for x in clean(d))
barh(pd.Series(dict(f2.most_common(20))),'20 самых частых посылок после фильтра','в скольких теоремах использована')
W2=[d for d in PT if doc(d) and clean(d)]
M2=[d for d in D if d['is_theorem'] and src(d['module'])=='Mathlib' and doc(d) and clean(d)]
pd.DataFrame({'физика':[len(W2),sum(len(clean(d)) for d in W2)],'Mathlib':[len(M2),sum(len(clean(d)) for d in M2)]},index=['теорем с описанием и посылками','пар «описание → посылка»']).T
''')
md('''
## Что отсюда не следует
- «Использована» не значит «нужна переводчику» и не значит «полезна».
- Описания из библиотеки не то же самое, что шаг статьи: перенос надо проверять на шагах из статей, их пока нет.
- Качество поиска здесь не измерялось: это только обзор данных.
''')
nb=nbf.v4.new_notebook(cells=C)
NotebookClient(nb,timeout=600,kernel_name='python3').execute()
nbf.write(nb,'premises_eda.ipynb')
import base64
n=0
for c in nb.cells:
    for o in c.get('outputs',[]):
        if 'image/png' in o.get('data',{}): n+=1; open(f'/tmp/claude-1000/s/298474480101/scratchpad/fig{n}.png','wb').write(base64.b64decode(o['data']['image/png']))
        elif o.get('name')=='stdout' or 'text/plain' in o.get('data',{}): print((o.get('text') or o['data']['text/plain'])[:900])
print('figures',n)
import shutil; shutil.copy(f'/tmp/claude-1000/s/298474480101/scratchpad/fig{n}.png','/tmp/claude-1000/s/298474480101/scratchpad/clean.png')
