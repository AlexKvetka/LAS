---
type: worklog
generated: 2026-11-19 17:27:11
source: git log (не править руками; генерируется tools/las_worklog.py)
---

# LAS — хронология работ (из git)

Коммитов с 2026-11-19 00:00: **56**.

| № | Время | Коммит | Что сделано | Где (файлов) |
|---|---|---|---|---|
| 1 | 19.11 00:31 | `f9a1e57` | docs: 20years case study (2HDM stability, Maniatis 2006 vs PhysLib formalization) | thesis/agent_formalized_tasks (2) |
| 2 | 19.11 00:36 | `2fbfddf` | docs: 20years translation design and step-splitter requirements | thesis/agent_formalized_tasks (1) |
| 3 | 19.11 01:17 | `a7e8c61` | docs: 20years Lean build check (Kaggle), v2 step split, citations (272), benchmark candidates (35) | thesis/agent_formalized_tasks (21) |
| 4 | 19.11 01:42 | `a4a9b99` | docs: LAS v2 theses, goal+design, tickets LAS-001..008 | collab/tickets (8), las_v2 (2) |
| 5 | 19.11 01:46 | `a5bbea7` | docs: LAS roadmap (refuter out of MVP1, assumed_obvious), tickets LAS-009..011 | collab/tickets (4), las_v2 (2) |
| 6 | 19.11 01:56 | `79e690b` | docs: LAS product cases K1-K8 and MVP1 slice (LAS-010 draft) | collab/tickets (1), las_v2 (1) |
| 7 | 19.11 01:56 | `c61dd91` | docs: research of math autoformalizers (57 rows) for LAS | las_v2 (2), collab/tickets (1) |
| 8 | 19.11 02:03 | `788d2ea` | docs: LAS materials registry with studied checkmarks; SciLib-GRC21 review | las_v2 (1) |
| 9 | 19.11 02:04 | `7e4ae12` | docs: registry — links verified against advisor chat | las_v2 (1) |
| 10 | 19.11 02:24 | `cbb4226` | docs: study notes (SciLib-GRC21, PF+BV, ATF, StepFun) and registry update | study (5), las_v2 (1) |
| 11 | 19.11 02:26 | `7950f31` | docs: E1 blind splitter experiment and evaluation vs gold | e1_splitter (3), collab/tickets (1) |
| 12 | 19.11 02:53 | `18e978a` | docs: E1 alignment (recall 91.7%, precision 97.9%), C6 verdict, correction | e1_splitter (5) |
| 13 | 19.11 02:57 | `4a5997c` | docs: benchmark case dossiers (6) and v0 recommendation | thesis/agent_formalized_tasks (8) |
| 14 | 19.11 03:04 | `3045aa6` | docs: Opus design review (CRITIQUE/REDESIGN/ONE_PAGE/QUESTIONS), E1 correction, SciLib permission note | opus_review (4), e1_splitter (1), las_v2 (1) |
| 15 | 19.11 03:21 | `ea1a2f6` | docs: E2 harness (Lean typecheck on Kaggle) with selftest; tickets status | e2 (17), collab/tickets (3) |
| 16 | 19.11 03:26 | `15e0877` | docs: ticket LAS-013 (Kaggle Lean cache + declarations dump) | collab/tickets (1) |
| 17 | 19.11 04:05 | `9d0887d` | docs: splitter rules v2 (R1-R15) consolidated from E1 | las_v2 (1) |
| 18 | 19.11 04:07 | `f2429ec` | docs: algebra check A02/A05/A06/A08 (sympy+numeric); A08 counterexample verified | thesis/agent_formalized_tasks (3) |
| 19 | 19.11 04:31 | `258c471` | docs: ticket LAS-014 (generations cache in private Kaggle dataset) | collab/tickets (1) |
| 20 | 19.11 04:37 | `b497304` | docs: LAS-014 — model weights saved on Kaggle as kernel outputs | collab/tickets (1) |
| 21 | 19.11 04:38 | `fec22b5` | docs: E2 run1 results (Sonnet/Haiku, typecheck 16/16, faithfulness comparison) | e2 (14) |
| 22 | 19.11 04:52 | `d16d02f` | tools: las_preflight.py — pre-commit sanity checks (stray dirs, secrets, JSON validity) | tools/las_preflight.py (1) |
| 23 | 19.11 04:59 | `805080c` | docs: governance (design frame, 6 ADR, 35 assumptions, risks, verification gates); fix invalid YAML in blind_steps (found by gate G03) | governance (10), e1_splitter (1) |
| 24 | 19.11 05:04 | `8f914be` | docs: delivery plan (Delivery Planner, P50/P80 forecasts) for LAS | plan (16) |
| 25 | 19.11 05:09 | `7d353cf` | tools: las_timelog (plan-vs-actual ledger), reference actuals, gate G13; harness: binder-form statements | plan (2), e2 (1), governance (1) |
| 26 | 19.11 05:10 | `b6d206f` | docs: E2 GPU outputs (ATF-8B, StepFun-7B candidates, generations cache, weights on Kaggle) | e2 (9) |
| 27 | 19.11 05:20 | `fe27333` | docs: ADR-007 (definitions MVP), ADR-006 update (coverage-driven area), benchmark protocol + test-look gate, tickets LAS-015..017 | collab/tickets (3), governance (2), benchmark_protocol (1) |
| 28 | 19.11 05:21 | `7be54db` | docs: PhysLib coverage map (no elasticity; 2HDM + classical mechanics/variational recommended) | coverage (2), collab/tickets (1), governance (1) |
| 29 | 19.11 05:25 | `a81ebb6` | docs: study of advisor's SciLib/LibMeta works; registry updated | las_v2 (1), study (1) |
| 30 | 19.11 05:33 | `06baf9f` | docs: research of datasets and math->physics transfer (29 datasets) | las_v2 (2) |
| 31 | 19.11 05:34 | `53fadd9` | docs: fix truncated coordinator caveat in datasets research | las_v2 (1) |
| 32 | 19.11 05:37 | `ed769e0` | docs: E2 run2 results (ATF, StepFun) and four-model summary; E3 nopack inputs | e2 (5) |
| 33 | 19.11 05:38 | `3a3710a` | docs: E3 (no definitions pack) candidates and preregistered predictions | e2 (5) |
| 34 | 19.11 06:26 | `ea49f9e` | docs: E2E-0 first end-to-end run on 20years (48 steps: 28 translated_ok, 19 not_formalized, 1 assumed_obvious) | e2e (10) |
| 35 | 19.11 06:28 | `449d9a3` | docs: E3 report (no definitions pack: Sonnet 0/8 typecheck, Haiku 8/8 but physics-free) | e2 (6) |
| 36 | 19.11 06:34 | `4f7dbf1` | data: timelog update (E2 run2, E3, E2E-0 actuals) | plan (1) |
| 37 | 19.11 06:39 | `cc84acf` | tools: las_pack.py (auto definitions pack + usage check), packs for 2HDM and mechanics, accuracy check vs Lean | e2e (3), plan (1), tools/las_pack.py (1) |
| 38 | 19.11 06:45 | `beaf370` | docs: LAS control panel (STATUS.md): facts, running, self-decisions, error log with guards, queue | las_v2 (1) |
| 39 | 19.11 06:49 | `fbf664a` | docs: PLAN_2DAYS (system overview, benchmark/definitions answers, 2-day plan), WORKLOG generator + log | las_v2 (3), tools/las_worklog.py (1) |
| 40 | 19.11 06:56 | `03ec565` | docs: user theses (14) and questions split (answered / self-decided / need user) | las_v2 (2) |
| 41 | 19.11 06:58 | `6dbf2aa` | docs: theses/questions on definitions, graph access, draft message to advisor | las_v2 (2) |
| 42 | 19.11 07:05 | `6fb5b1c` | docs: re-check of elasticity in PhysLib (not found; one precise question for advisor) | lean_cache (31), las_v2 (2), governance (1) |
| 43 | 19.11 07:09 | `30dd9d2` | docs: LAS-013 done (cache, 346k decl dump, warm start); elasticity absent confirmed on full dump; def share corrected to ~25% | lean_cache (14), las_v2 (3), collab/tickets (1) |
| 44 | 19.11 07:13 | `f6e9e59` | docs: CONCEPT_MAP (why each action: hypothesis->experiment->result) and what the PhysLib graph gives, demo on declaration dump | las_v2 (2) |
| 45 | 19.11 09:26 | `6f0ed77` | tools: las_search (B3, BM25 over declaration dump) + B3-0 report (recall@5 5/5); harness2 kernel (warm, prove/equiv modes) | lean_cache (5), las_v2 (1), tools/las_search.py (1) |
| 46 | 19.11 09:27 | `e46322f` | auto: benchmark v0 splits (train 20years / val Lohitsiri-Tong / sealed test EllipticPDE), las_eval aggregates-only, harness2 header support, STATUS autonomous log | lean_cache (3), las_v2 (2), thesis/agent_formalized_tasks (1) |
| 47 | 19.11 09:57 | `9fbfe78` | auto: harness2 run1 results — equivalence check matches manual faithfulness (24/28), 6/8 closed by library, S08 refuted by Lean; warm run 253 s | e2e1 (20), lean_cache (5), las_v2 (1) |
| 48 | 19.11 09:57 | `035aa66` | auto: E2E-1 (case 2 Lohitsiri-Tong): 25/28 translated_ok, 22 Lean-checked proofs (2 via library); STATUS updated | las_v2 (2) |
| 49 | 19.11 10:25 | `b7e6dc8` | auto: B4-1 portfolio result (1/28 auto; S02 repair ok) -> need generated proofs with lemma hints | lean_cache (8), las_v2 (2), e2 (1) |
| 50 | 19.11 10:26 | `dccc64e` | auto: benchmark v0 dev metrics (train 20years, val Lohitsiri-Tong); test sealed, 0 looks | thesis/agent_formalized_tasks (3) |
| 51 | 19.11 10:43 | `48c583d` | auto: B4-2 (case 1) — 7 of 28 translated steps proved in Lean, S27 refuted, S10 unproven; metrics/STATUS updated | thesis/agent_formalized_tasks (71), lean_cache (10), e2 (4) |
| 52 | 19.11 10:45 | `33e0665` | auto: RESULTS_DAY1 — one-page measured summary for the user | las_v2 (2) |
| 53 | 19.11 10:49 | `38f96af` | auto: sealed test case ELLIPTICPDE built (59 steps, aggregates only reported); ticket LAS-018 for building its package on Kaggle | thesis/agent_formalized_tasks (4), las_v2 (2), collab/tickets (1) |
| 54 | 19.11 11:21 | `83b49fe` | auto: LAS-018 done (EllipticPdes package built on Kaggle); FREEZE_v0 draft + test-run protocol; decision pending user | lean_cache (13), las_v2 (2), collab/tickets (1) |
| 55 | 19.11 17:19 | `69a9e11` | record stall loss (354 min) in timelog + RISKS R16; add PRINCIPLES.md (defaults for autonomous runs); timelog loss command | las_v2 (3), thesis/agent_formalized_tasks (1), governance (1) |
| 56 | 19.11 17:21 | `9890eaf` | checkpoint: collab/active/agent-context.md, REPORT_chronology.md, test2 (quantum-stein) added to splits; las_eval seals test2 | las_v2 (3), e2e2 (2), collab/active (1) |

## Учёт времени (оценка до факта против факта)

| Задача | Тип | wall, мин | p50 | p80 | попало в p80 |
|---|---|---|---|---|---|
| E2-run2-atf-stepfun-typecheck | background | 28.7 | 12.0 | 20.0 | нет |
| E3-run3-nopack-typecheck | background | 49.1 | 29.0 | 38.0 | нет |
| E2E-0 | build | 14.3 | 40.0 | 70.0 | да |
| PACK-AUTO | build | 4.7 | 20.0 | 40.0 | да |
| AUTO-D1-harness2-run1 | background | 32.6 | 25.0 | 45.0 | да |
| E2E-1 | build | 27.0 | 45.0 | 90.0 | да |
| AUTO-B41-portfolio | background | 26.8 | 20.0 | 40.0 | да |
| B4-2 | build | 17.8 | 60.0 | 120.0 | да |
| TEST-BUILD | build | 3.0 | 40.0 | 80.0 | да |
| LAS-018 | background | 29.8 | 60.0 | 120.0 | да |
| TEST2-BUILD | build | 4.9 | 40.0 | 80.0 | да |
