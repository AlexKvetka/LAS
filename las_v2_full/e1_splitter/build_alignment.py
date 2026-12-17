"""Строит alignment.csv, alignment_blind.csv и печатает метрики E1 (запуск: python3 -I build_alignment.py).
Разметка соответствий (A) выполнена вручную по claim/text_span/risk обоих разбиений; скрипт только считает."""
import yaml, csv, re, os, collections, json
HERE = os.path.dirname(os.path.abspath(__file__))
GOLD = os.path.join(HERE, '..', '..', '20years', 'v2_steps.yaml')
g = yaml.safe_load(open(GOLD))['steps']
txt = open(os.path.join(HERE, 'blind_steps.yaml')).read()
txt = re.sub(r'\\[;,!]', ' ', txt)
b = yaml.safe_load(txt)['steps']
G = {s['id']: s for s in g}; B = {s['id']: s for s in b}

# gold_id: (blind ids, coverage, conf, note)   coverage: full|partial|risk_only|none
F, P, R, N = 'full', 'partial', 'risk_only', 'none'
A = {
'D01_stable': (['S05'], F, .9, 'Определение «ограничен снизу» = ∃c∀φ; слепой явно выписал как неявное (S05), заодно marginal/weak/strong'),
'P01_form': (['S02'], F, .95, 'Форма V (3.12)'),
'P02_cone': (['S01'], F, .95, 'Конус K0>=0, K0^2>=K^2 (3.19)'),
'P03_surj': (['S01','S46'], F, .9, 'Сюръективность на конус (Прил. A): S01 + S46 «любой |k|<=1 реализуем»'),
'D02_k': (['S03'], F, .95, 'k:=K/K0'),
'S01_K0zero': (['S03'], F, .9, 'K0=0 <=> φ=0, V=0 — в S03 слепого'),
'D03_J': (['S04'], F, .95, 'J2, J4 (4.2),(4.3)'),
'S02_reduce': (['S06'], P, .5, 'S06 слепого: «V огр. снизу <=> liminf ... и V ограничен на компактном диапазоне K0»; квантор-редукция к (K0,k) явно не выписана'),
'S03_det': (['S06'], F, .85, 'limit_claim «determined by K0->inf»; слепой пометил R6 «asserted, not justified»'),
'S04_ray_nec': (['S08','S06'], R, .5, 'Лучевая эквивалентность (4.4)<=>V>=0 при K0->inf — отдельного шага нет, есть только в risk S08 и в notes п.2'),
'S05_ray_suf': (['S08'], R, .5, 'то же: (4.4)=>лучевая ограниченность; только в risk S08'),
'S06_nec_C': (['S07'], F, .95, 'Необходимость (4.4) — S07'),
'S06a_nec_J4': (['S07'], F, .85, 'часть J4>=0 — склеена в S07 (в risk: J4<0 => V->-inf)'),
'S06b_nec_J2': (['S07'], F, .85, 'часть J4=0=>J2>=0 — склеена в S07 (в risk: J2<0 => V->-inf)'),
'S07_unif': (['S08'], R, .8, 'КЛЮЧЕВОЕ: перестановка кванторов. Слепой НЕ сделал отдельный шаг, но в risk S08 и notes п.2 явно: «pointwise in k; bounded below needs uniformity over compact k-set». Вердикт «опровергнуто» не вынесен'),
'S08_suf': (['S08'], F, .95, 'Достаточность (4.4) — S08; помечена R6 как незаписанное звено'),
'S09_cov4': ([], N, .8, 'Явного покрытия «¬(4.4) <=> J4<0 ∨ (J4=0∧J2<0)» нет; фактически неявно использовано в S07 (оба случая)'),
'S10_weak_ray': (['S09'], F, .9, '(4.5)=>V->inf; S09 слепого'),
'S11_weak_unif': (['S09'], R, .6, 'В risk S09: «V->inf uniformly in k not pointwise; needs compactness of zero set of J4» — эквивалентно, но как риск'),
'S12_compact': (['S10'], F, .95, 'Вейерштрасс — S10'),
'S13_strong': (['S09'], F, .8, '(4.6)=>V>=cK0^2-C — часть S09 слепого'),
'S13a_square': (['S09'], P, .5, 'Дополнение до квадрата в явном виде не выписано; результат (V>=cK0^2-C) стоит в claim S09'),
'S14_int': (['S10'], F, .8, 'Внутренние стационарные точки — часть S10'),
'S15_bnd': (['S10','S13'], F, .85, 'Лагранж на границе (LICQ в risk S10) + S13'),
'S16_cover': (['S10'], F, .8, 'Покрытие шар = внутр.⊔граница — в claim S10'),
'S17_semi': (['S10'], P, .6, 'в risk S10: «only the MINIMUM value matters»; отдельного шага нет'),
'S18_E': (['S11'], F, .95, '(4.7)'),
'S19_val': (['S12'], F, .95, '(4.8)'),
'S20_cond_nec': (['S12'], F, .9, 'S12 дан как <=>: охватывает оба направления'),
'S21_cond_suf': (['S12'], F, .85, 'обратное направление — часть <=> в S12'),
'S22_exc_def': (['S20'], P, .5, 'определение «exceptional» у слепого только как условие в S20'),
'D04_F4': (['S13'], F, .95, '(4.9)'),
'S23_stat': (['S13'], F, .95, '(4.10)'),
'S24_reg': (['S14'], F, .95, '(4.11)'),
'S25_norm_nec': (['S14'], F, .9, '(4.12): S14 дан как <=>'),
'S26_norm_suf': (['S14'], F, .85, 'обратное направление — часть <=> в S14'),
'S27_exc_bnd_def': (['S23'], P, .5, 'exceptional на границе — внутри S23'),
'D05_f': (['S15'], F, .95, '(4.14)-(4.16)'),
'S28_f_int': (['S16'], F, .9, '(4.17),(4.18) для |k|<1'),
'S29_f_bnd': (['S16'], F, .9, '(4.17),(4.18) для |k|=1'),
'S30_exact_int_nec': (['S17'], F, .85, 'S17 слепого — <=> (оба направления, risk R3), оба типа точек'),
'S31_exact_int_suf': (['S17'], F, .85, 'то же'),
'S32_exact_bnd_nec': (['S17'], F, .85, 'то же'),
'S33_exact_bnd_suf': (['S17'], F, .85, 'то же'),
'S34_diag': (['S18','S47'], P, .6, 'диагонализация: S18 (формулы (4.19),(4.20)) + S47 (смена базиса, неявный)'),
'S35_six': (['S19'], F, .95, '<=6 нулей f\''),
'S36_noexc': (['S20'], P, .5, 'S20: μ_a=0 ∧ ∃k => η_a=0 — контрапозиция (4.21)-(4.22)'),
'S37_pole_nec': (['S20'], F, .9, '(4.22)'),
'S38_pole_res': (['S20','S22'], F, .75, 'f конечна в 0 — в S22'),
'S39_ex2': (['S21'], F, .95, 'пример μ1=μ2=0'),
'S40_ex_val': (['S21'], F, .95, '(4.29),(4.30)'),
'S41_ex_gen': (['S22'], F, .95, '«similarly» — слепой пометил R6/R4, obligation C3 открыто'),
'S42_basis_inv': (['S47'], F, .9, 'инвариантность в базисе — S47 (неявный у обоих)'),
'S43_exc_bnd_nec': (['S23'], F, .9, 'η_a=0 для eigenspace'),
'S44_exc_bnd_val': (['S23'], F, .9, '(4.31)-(4.33)'),
'S45_perp_norm': (['S23'], F, .9, '|k_perp|=sqrt f\''),
'D06_I': (['S24'], F, .95, 'множество I (4.34)'),
'S46_n10': (['S24'], F, .9, 'n<=10 = 6+1+3'),
'S47_cover_stat': (['S24'], F, .9, 'J4|stat ∈ f(I) (включение)'),
'S48_attained': (['S26','S22'], R, .85, 'ОБРАТНОЕ включение (достижимость f(u_i)) — слепой отдельным шагом не вынес, но выписал как обязательство C6 (open) и в risk S26/S22. = C6 слепого'),
'S49_i': (['S25'], F, .95, 'Thm 1 (i)'),
'S50_i_conv': ([], N, .6, 'Обратное к (i) (сильная устойчивость => все f>0), нужное для (4.48), слепой не выделил; B40 зависит только от S25,S26'),
'S51_ii': (['S26'], F, .95, 'Thm 1 (ii)'),
'S52_tri': (['S35'], F, .8, 'трихотомия (i)-(iii); также C7'),
'D07_g': (['S28'], F, .95, '(4.36)'),
'S53_zeroset': (['S27'], F, .85, 'min J4=0 => J2 на Z; C9 слепого — «Z⊂стац. точки» неявно'),
'S54_J2_reg': (['S29'], F, .95, '(4.38)'),
'S55_J2_exc': (['S30'], F, .95, '(4.39),(4.40)'),
'T01_v2only': (['S31'], F, .9, 'только V2; слепой пометил неоднозначность «stable»'),
'T02_weak': (['S32'], F, .95, '(4.41),(4.42)'),
'T03_marginal': (['S33'], F, .95, '«=0 => marginal»; слепой замечает S07-зависимость (dep S08), в notes п.3 сомнение про границу ⚠️'),
'T04_unstable': (['S34'], F, .95, '«<0 => unstable»'),
'T05_cov': (['S35'], F, .75, 'покрытие случаев (iii) — S35 «(i),(ii),(iii) exhaustive»'),
'T06_complete': (['S35'], P, .6, '«complete characterisation» — S35 покрывает только исчерпываемость, не корректность'),
'A01_potential': (['S36'], F, .95, '(4.43)'),
'A02_map': (['S37'], F, .95, '(4.45)'),
'A03_f': (['S38'], F, .95, '(4.46)'),
'A04_kappa': (['S39'], F, .95, '(4.47)'),
'A05_equiv_nec': (['S40'], F, .95, '(4.48) =>'),
'A06_equiv_suf': (['S41'], F, .95, '(4.48) <='),
'A07_pos': (['S42'], F, .85, '«λ1..4,κ>0 => (4.48)» — первая часть S42'),
'A08_rewrite': (['S42','S43'], F, .95, '(4.49): слепой НЕЗАВИСИМО заметил, что 4λ5λ6>λ7² без λ5>0 допускает λ5,λ6<0 (risk S42/S43) = ручной refuted эталона'),
'A09_lam7': (['S44'], F, .95, 'λ7=0: κ=min(λ5,λ6)'),
'A10_ref9': (['S45'], F, .95, 'сверка с [9]'),
}
assert set(A) == set(G), (set(G) ^ set(A))
# blind → gold
inv = collections.defaultdict(list)
for gid, (bids, *_ ) in A.items():
    for x in bids: inv[x].append(gid)
# blind-only
EXTRA = {'S48': ('derived', .5, 'min J4 = min f(I) — следствие S12(компактность)+S47(⊆)+S48_attained(⊇); у эталона отдельного шага нет; частный случай E=0,η=0 (I={0}) эталон не разбирает')}
def rel(gid):
    bids = A[gid][0]
    if not bids: return 'none'
    ng = len(set(sum([inv[x] for x in bids], [])))
    nb = len(bids)
    if nb == 1 and len(inv[bids[0]]) == 1: return '1:1'
    if nb == 1: return '1:N'      # один слепой шаг покрывает N эталонных (слепой склеил)
    if ng == 1: return 'N:1'      # N слепых на один эталонный (слепой разрезал)
    return 'N:M'
rows = []
for gid in G:
    bids, cov, conf, note = A[gid]
    rows.append([gid, ';'.join(bids), rel(gid), conf, note, cov])
for bid, (cov, conf, note) in EXTRA.items():
    rows.append(['', bid, 'blind_only', conf, note, 'extra'])
with open(os.path.join(HERE, 'alignment.csv'), 'w', newline='') as f:
    w = csv.writer(f); w.writerow(['gold_id','blind_ids','relation','confidence','note','coverage'])
    w.writerows(rows)
brows = []
for bid in B:
    gl = inv.get(bid, [])
    if bid in EXTRA: brows.append([bid, ';'.join(gl), 'extra_derived', EXTRA[bid][1], EXTRA[bid][2]])
    else:
        r = '1:1' if len(gl)==1 else ('1:N' if len(gl)>1 else 'none')
        # если у всех эталонных соответствие только risk_only -> пометить
        if gl and all(A[x][1]==R for x in gl): r += ' (risk_only)'
        brows.append([bid, ';'.join(gl), r, '', ''])
with open(os.path.join(HERE, 'alignment_blind.csv'), 'w', newline='') as f:
    w = csv.writer(f); w.writerow(['blind_id','gold_ids','relation','confidence','note']); w.writerows(brows)

# ---- метрики
n = len(G); cov = {k: v[1] for k, v in A.items()}
def rec(ids, levels):
    ids = list(ids); k = sum(cov[i] in levels for i in ids); return k, len(ids), round(100*k/len(ids), 1)
ALL = list(G)
strict = {F, P}; full = {F}; lenient = {F, P, R}
print('recall all  full-only/strict/lenient:', rec(ALL, full), rec(ALL, strict), rec(ALL, lenient))
impl = [i for i in G if G[i].get('implicit')]
expl = [i for i in G if not G[i].get('implicit')]
print('implicit n=', len(impl), rec(impl, full), rec(impl, strict), rec(impl, lenient))
print('explicit n=', len(expl), rec(expl, full), rec(expl, strict), rec(expl, lenient))
ref = [i for i in G if G[i].get('verdict') == 'refuted']
print('refuted', ref, rec(ref, full), rec(ref, strict), rec(ref, lenient))
src = ['S07_unif', 'S08_suf']; inh = ['S03_det', 'T03_marginal', 'T06_complete']
print('source', rec(src, full), rec(src, strict), rec(src, lenient)); print('inherited', rec(inh, full), rec(inh, strict), rec(inh, lenient))
print('not covered:', [(i, cov[i]) for i in ALL if cov[i] in (N, R)])
print('partial:', [i for i in ALL if cov[i] == P])
nb = len(B); hasan = [x for x in B if inv.get(x) and x not in EXTRA]
print('precision blind: strict', len(hasan), nb, round(100*len(hasan)/nb,1), ' lenient(+derived)', len(hasan)+len(EXTRA), nb)
print('blind w/o analog (strict):', [x for x in B if x not in hasan])
# only-risk blind
print('blind steps whose gold analogs are all risk_only:', [x for x in B if inv.get(x) and all(cov[y]==R for y in inv[x])])
# relations
print('relation counts (gold rows):', collections.Counter(r[2] for r in rows))
print('blind steps covering >=2 gold:', {x: inv[x] for x in inv if len(inv[x])>=2})
glued = sum(len(v) for v in inv.values() if len(v)>=2)
print('gold rows in glued groups:', len(set(y for v in inv.values() if len(v)>=2 for y in v)))
# kinds
COMPAT = {'computation': {'case','lemma','definition','reduction'}, 'theorem_clause': {'necessity','sufficiency','case'}, 'coverage': {'lemma','case'}, 'limit_claim': {'reduction'}, 'application': {'imported_premise','reduction'}, 'definition': {'definition'}, 'imported_premise': {'imported_premise'}, 'necessity': {'necessity'}, 'sufficiency': {'sufficiency'}, 'reduction': {'reduction'}, 'case': {'case','lemma'}, 'compactness': {'compactness'}}
ex = comp = tot = 0; mism = []
for gid in G:
    bids, c, *_ = A[gid]
    if c not in strict: continue
    tot += 1; gk = G[gid]['kind']; bk = [B[x]['kind'] for x in bids]
    if gk in bk: ex += 1
    if set(bk) & ({gk} | COMPAT.get(gk, set())): comp += 1
    else: mism.append((gid, gk, bk))
print('kind exact', ex, tot, round(100*ex/tot,1), ' compatible', comp, tot, round(100*comp/tot,1)); print('kind mismatches', mism)
dirs = [(gid, G[gid]['kind'], [B[x]['kind'] for x in A[gid][0]]) for gid in G if G[gid]['kind'] in ('necessity','sufficiency') and cov[gid] in strict]
okd = [d for d in dirs if d[1] in d[2]]
print('direction nec/suf agree', len(okd), len(dirs), [d for d in dirs if d[1] not in d[2]])
# R12
comp13 = [i for i in G if G[i]['kind']=='computation']
broad = comp13 + [i for i in ['S25_norm_nec','S26_norm_suf','S28_f_int','S29_f_bnd','S34_diag','S42_basis_inv','A07_pos','A09_lam7','S20_cond_nec','S21_cond_suf','S24_reg'] if i not in comp13]
print('R12 strict (kind=computation):', len(comp13), comp13); print('R12 broad:', len(broad), broad)
print('gold kinds:', collections.Counter(G[i]['kind'] for i in G)); print('blind kinds:', collections.Counter(s['kind'] for s in b))
print('blind implicit', [s['id'] for s in b if s.get('implicit')])
print('gold implicit covered kinds:', [(i, cov[i]) for i in impl])
