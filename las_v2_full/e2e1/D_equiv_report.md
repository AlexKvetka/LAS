---
type: report
block: E2E-1 follow-up, кейс 2 (Lohitsiri–Tong, arXiv:1907.00514), шаги D01–D03
date: 2026-11-19
status: закрыто; Lean проверен харнессом в ядре (Kaggle [kaggle-user-3]/las-harness2-dequiv, 3 запуска)
---

# D01–D03: эквивалентность «перевод статьи ↔ определение PhysLib»

## Результат
| Шаг | Утверждение | Конвенция | harness ok | аксиомы |
|---|---|---|---|---|
| D01 | `(accSU3 S=0 ∧ accSU2 S=0) ↔ (2q−u−d=0 ∧ 3q+l=0)` | u=−U, d=−D (`_sgn`) | **true** | propext, Classical.choice, Quot.sound |
| D02 | `accCube S=0 ↔ 6q³+2l³−3u³−3d³−x³=0` | u=−U, d=−D, x=−E (`_sgn`) | **true** | стандартные |
| D03 | `accGrav S=0 ↔ 6q+2l−3(u+d)−x=0` | u=−U, d=−D, x=−E (`_sgn`) | **true** | стандартные |
| D01–D03 | то же при наивном u=U, d=D, x=E (`_lit`) | — | **false** (ожидаемо: Lean `linarith`/`ring` не сводит; формулы действительно не эквивалентны) | — |
| N01 | `¬ ∀ S, (accSU3∧accSU2 ↔ 2Q−U−D=0 ∧ 3Q+L=0)` (наивный перевод u=U опровергнут) | — | **true** | стандартные |
| N02 | `¬ ∀ S, (accGrav S=0 ↔ 6Q+2L−3(U+D)−E=0)` | — | **true** | стандартные |

Вывод: **эквивалентность доказана в ядре для знаковой конвенции статьи** (q=Q, l=L, u=−U, d=−D, x=−E; здесь Q,U,D,L,E — виды заряда PhysLib на `SMNoGrav 1`, индекс `(0 : Fin 1)`). Наивный перевод u=U (`_lit`), который тайпчекался в E2E-1, **неэквивалентен** определению: это доказано явным контрпримером (Q=1, U=−2, D=0, L=−3 удовлетворяет accSU3=accSU2=0, но не «2Q−U−D=0»; для гравитационной — Q=1, U=−2, остальные 0). Расхождение конвенций реально: тайпчек его не ловит, эквивалентность — ловит.

## Тела определений (las_pack --bodies)
Пакет: `pack_anomaly_bodies.md` (5 файлов, 61 объявление, 43 теоремы пропущено, утечек 0, 22,6 КБ; команда `las_pack.py build --area 2HDM --bodies --paths ...`). Прочитанные тела PhysLib:
- `accSU3.toFun S = ∑ i, (2*Q S i + U S i + D S i)`
- `accSU2.toFun S = ∑ i, (3*Q S i + L S i)`
- `accGrav.toFun S = ∑ i, (6*Q + 3*U + 3*D + 2*L + E)`
- `accCube = cubeTriLin.toCubic`, `cubeTriLin(S,T,R) = ∑ i, 6QQQ + 3UUU + 3DDD + 2LLL + EEE`.
Статья: 2q−u−d, 3q+l, 6q+2l−3(u+d)−x, 6q³+2l³−3u³−3d³−x³. Знаки у статьи при u,d,x противоположны (статья в терминах левых полей ū, d̄, ē: u=−U и т.д.); Q и L совпадают. Знаки подтверждены доказательством, а не только чтением.

## Как доказано
Шаблон из самой PhysLib (`NoGrav/One/LinearParameterization.lean`). Разложение вида (`have`, внутри доказательства, `set_option backward.isDefEq.respectTransparency false` в заголовке):
- линейные: `simp only [accSU3, LinearMap.coe_mk, AddHom.coe_mk, Fin.isValue, Fin.zero_eta, SMCharges.toSpecies_apply_eq, sum_SMSpecies_numberCharges_one] <;> ring` → `accSU3 S = 2*Q S 0 + U S 0 + D S 0` (аналогично SU2, Grav; задачи H_SU3/H_SU2/H_Grav ok);
- кубика: `simp only [HomogeneousCubic, accCube, cubeTriLin, TriLinearSymm.toCubic_apply, TriLinearSymm.mk₃_toFun_apply_apply]`, затем `simp only [toSpecies_apply_eq, ..., sum_SMSpecies_numberCharges_one, Fin.zero_eta]; ring` (H_Cube ok);
- затем `subst`, `rw [h…]`, `linarith`/`linear_combination h`.
Причина провала E2E-1: `simp` оставлял `toSpeciesEquiv S 0 x`, а гипотезы были про `Q S 0`; не хватало `toSpecies_apply_eq` + `Fin.zero_eta` и общего `set_option`.

## Запуски (Kaggle [kaggle-user-3], один за раз, push.py с токеном из ~/.env, токен не печатался)
1. `out_dequiv1/` — 12 задач: H_*, D0x_sgn, D0x_lit, N01, N02: ok 7/12 (H_*×4, D_sgn×3). N01/N02 упали: моя ошибка в доказательстве (лемма `∃ S` не закрылась; `have`-ы использовали S до `obtain`).
2. `out_dequiv2/` — N01/N02: исправлена `∃ S`, упали на порядке `have`/`obtain`.
3. `out_dequiv3/` — N01, N02: ok.
Файлы: `harness2_dequiv/` (body.py, tasks.json = run3, tasks_run1.json), `make_tasks_dequiv.py` (run1), `make_tasks_dequiv_run2.py` (run2/3), `push_dequiv{1,2,3}.log`, `out_dequiv{1,2,3}/out/results.json`.

## Честные оговорки
- Эквивалентность доказана для `SMNoGrav 1` (одно поколение), как в статье; индексация `Q S (0:Fin 1)`.
- Доказанное — утверждение «перевод ↔ определение PhysLib»; соответствие *тексту статьи* (что 2q−u−d именно такова у авторов) — по тексту и по пакету, не формально.
- Статусы D01–D03 в `E2E1_report.md` можно поднять до «доказано в ядре» только для `_sgn`-вариантов; `_lit` не принимать.
- Следствие для переводчика: нужен `--bodies` и явное указание знаков (поддерживает вывод E2E-2 об эффекте `--bodies`).
- Не коммитилось; SEALED_* не читались; Lean локально не ставился.
