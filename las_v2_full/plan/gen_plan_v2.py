#!/usr/bin/env python3
"""Генератор las_plan_v2.json (оставшийся объём LAS на 2026-11-20). Минуты НЕ задаются: только struct/тип/ожидания; считает planlib."""
import json
T=[]
def b(i,g,title,check,e,ba,r,deps=(),conf='med',web=0,ag=0,params=(),kind='det',ex=None,bg=False,unk=False,spike=False):
    s=dict(edits=e,bash=ba,reads=r)
    if web: s['web']=web
    if ag: s['agent']=ag
    t=dict(id=i,goal_link=g,title=title,kpi=dict(metric='artifact',check=check,kind=kind),struct=s,deps=list(deps),confidence=conf,params=[list(p) for p in params])
    if ex: t['executor']=ex
    if bg: t['background']=True
    if unk: t['unknown_class']=True
    T.append(t)
def o(i,g,title,check,hours,wait_p80,deps,params,conf='med'):
    T.append(dict(id=i,goal_link=g,title=title,kpi=dict(metric='artifact',check=check,kind='det'),struct={},deps=list(deps),confidence=conf,params=[list(p) for p in params],type='observe',hours=hours,poll_min=10,wait_p80=wait_p80))
KG=('kaggle_wait',60,'min','reference_class','timelog.jsonl: E2-run2 16 канд. = 28.7 мин wall; Kaggle CPU холодный старт 571 с (measured lean_cache/build_out/stats.json)')
USR=lambda h,p:[('user_hours',h,'h','assumption','оценка времени пользователя; доступность не измерена'),('user_delay_p80',p,'h','assumption','верх диапазона ожидания пользователя')]
# ---- G1: тезисы к 15.12 (минимум) ----
# LAS-028 общий mutation score
b('M28a','G1','LAS-028: применить las_oracles.mutate к 11 утверждениям textsynth2, собрать пакет prove/neg для Kaggle','test -s las_v2/e2/mut28/tasks.json',3,4,3,params=[('statements',11,'шт','measured','textsynth2: las_v2/textsynth2')])
o('M28o','G1','Ожидание Kaggle: prove/neg мутантов LAS-028','test -s las_v2/e2/mut28/results.json',1.0,180,['M28a'],[KG])
b('M28c','G1','LAS-028: свод mutation score связки Lean+O14+G8 (доля мутантов, ловимых хотя бы одним), отчёт','grep -c kill las_v2/MUT28_report.md',3,3,2,deps=['M28o'])
# LAS-039 мутационный бенчмарк
b('B39a','G1','LAS-039: каркас tools/las_mutbench.py (загрузка троек LAS-038, запуск G1-G10/O11/O14, метрики kill rate по видам, ложные тревоги)','python -m pytest -q tools/test_las_mutbench.py',5,4,4,params=[('triples',25983,'шт','measured','LAS-038 коммит 7b52530')])
b('B39b','G1','LAS-039: прогон детекторов на тройках (подвыборка по видам мутаций), таблица kill rate / ложные','test -s las_v2/mutbench_results.json',2,6,3,deps=['B39a'])
b('B39c','G1','LAS-039: отчёт MUTBENCH_report.md, пороги заранее (kill>=0.7, ложные<=0.05) и обновление test_guards_mutation_score_is_low','test -s las_v2/MUTBENCH_report.md',4,3,3,deps=['B39b'])
b('B39d','G1','LAS-039: итерация по провалу порогов (G10 ложные 7/24 на эквивалентных; подстройка без утечки в тест)','grep -i pass las_v2/MUTBENCH_report.md',5,5,4,deps=['B39c'],conf='low',unk=True)
# интеграция таблицы символов и идиом
b('I1','G1','Интеграция таблицы символов (las_symbols.context_for_step) в промпт/пакет переводчика','python -m pytest -q tools/test_las_symbols.py',5,3,5,params=[('symbol_object_in_table',17,'из 28','measured','STATUS.md LAS-025/026: объект в таблице 17/28')])
b('I2','G1','Интеграция библиотеки идиом (las_idioms, 32 идиомы) в пакет определений/детектор перед переводом','python -m pytest -q tools/test_las_idioms.py',4,3,3,params=[('idiom_precision',0.53,'доля','measured','IDIOMS_report.md: precision детектора ~53%')])
b('I3','G1','Абляция dev: перевод с таблицей символов + идиомами vs без (пакет задач для Kaggle, Claude-переводчик на dev-шагах)','test -s las_v2/abl_ctx/tasks.json',3,5,4,deps=['I1','I2'],ag=3)
o('I3o','G1','Ожидание Kaggle: typecheck/prove абляции','test -s las_v2/abl_ctx/results.json',1.0,180,['I3'],[KG])
b('I4','G1','Разбор абляции, отчёт ABL_CTX_report.md (доля воздержаний (a) закрыта, ложные accept)','test -s las_v2/ABL_CTX_report.md',3,3,4,deps=['I3o'])
# LAS-027: заморозка v1 + запуск test/test2 (<=3 просмотра)
b('F1','G1','LAS-027: заморозка v1 (манифест хэшей, критерии, бюджет просмотров <=3, FREEZE_v1.md)','test -s las_v2/benchmark/v1/FREEZE_v1.md',4,5,4,deps=['M28c','B39c','I4'],params=[('look_budget',3,'просмотра','measured','FREEZE_v0.md/решение 20.11 (<=3 просмотров)')])
b('F2','G1','LAS-027: смоук las_run.py на v1 (без test), проверка квоты окна Claude/Kaggle перед запуском','python las_v2/tools/las_run.py --status | grep ok',2,4,3,deps=['F1'])
for k in range(1,6):
    b(f'F3{k}','G1',f'LAS-027: перевод test, пакет шагов {k}/5 (~25 из 127 шагов, Claude-переводчик через агентов), кэш las_cache',f'test -s las_v2/runs/test/trans_{k}.json',2,3,3,deps=['F2'] if k==1 else [f'F3{k-1}'],ag=4,params=[('test_steps',127,'шагов','measured','STATUS.md: переводчик Claude на 127 шагов')])
o('F4','G1','Ожидание Kaggle: typecheck/prove/G8/direction на test','test -s las_v2/runs/test/results.json',1.5,240,['F35'],[KG])
b('F5','G1','LAS-027: агрегаты test через las_align_eval (1 просмотр), отчёт RUN_test.md','test -s las_v2/runs/test/RUN_test.md',3,4,4,deps=['F4'])
b('F6','G1','LAS-027: запуск на test2 (перевод 2 пачками + сбор), агрегаты','test -s las_v2/runs/test2/RUN_test2.md',3,6,4,deps=['F5'],ag=4)
o('F6o','G1','Ожидание Kaggle: test2','test -s las_v2/runs/test2/results.json',1.5,240,['F6'],[KG])
b('F7','G1','Свод test+test2: таблица тезис→доказательство, CI (cluster bootstrap), честные ограничения','test -s las_v2/RUN_SUMMARY_v1.md',4,3,5,deps=['F6o'])
# LAS-036/037 измерения (Codex)
b('X36','G1','LAS-036: измерение честной метрики поиска B3 (docstring-запросы, без утечки) baseline vs гибрид, отчёт','test -s las_v2/SEARCH2_report.md',2,5,3,ex='codex',params=[('codex_quota_note',1,'флаг','measured','коммит 7b52530: Codex упёрся в usage limit, только код+тесты')])
b('X37','G1','LAS-037: прогон линтера разбиения las_seglint на pred_steps val/dev, отчёт доли дефектов','test -s las_v2/SEGLINT_report.md',2,4,3,ex='codex')
# независимая проверка G10 / оркестратора на новых данных
b('V1','G2','Независимая проверка: подготовка НОВЫХ данных (не тюнингованных G10/оркестратора): новые кейсы/мутации, ключ вне дерева','test -s las_v2/indep/manifest.json',3,5,5,deps=['F1'])
b('V2','G2','Независимая проверка: прогон оркестратора B7 + G10 на новых данных (перевод, пакет)','test -s las_v2/indep/tasks.json',3,5,4,deps=['V1'],ag=3)
o('V2o','G2','Ожидание Kaggle: независимая проверка','test -s las_v2/indep/results.json',1.5,240,['V2'],[KG])
b('V3','G2','Независимая проверка: отчёт INDEP_report.md (false accept, false alarms; агент-ревьюер не видел тюнинга)','test -s las_v2/INDEP_report.md',4,3,4,deps=['V2o'],ag=2)
# LAS-035 интерфейс инструментов
b('C35a','G2','LAS-035: tools/las_tools.py (print_def, search_decl, check, neighbors, conventions, equiv_task, context_for_step), JSON-выход','python -m pytest -q tools/test_las_tools.py',6,4,5)
b('C35b','G2','LAS-035: TOOLS.md для агента, CLI-смоук, тесты','test -s las_v2/TOOLS.md',4,3,2,deps=['C35a'])
# ---- G3: расширения (режутся) ----
b('N46a','G3','LAS-046: генерация def-переходников конвенций в пакете (из las_conventions + таблицы символов)','python -m pytest -q tools/test_las_adapters.py',5,3,5,conf='low',unk=True)
b('N46b','G3','LAS-046: страховка G11 (запрет сырых символов библиотеки в формулах статьи) + тесты','python -m pytest -q tools/test_las_guards.py -k G11',4,4,3,deps=['N46a'])
b('N46c','G3','LAS-046: сравнение на dev (кейс со знаковой конвенцией u=-U), отчёт ADAPTERS_report.md','test -s las_v2/ADAPTERS_report.md',3,4,3,deps=['N46b'],ag=2)
b('N48a','G3','LAS-048: стратегии опровержения (intro; push_neg; поиск контрпримера числами las_exec -> decide/norm_num; Plausible)','python -m pytest -q tools/test_las_refute.py',5,4,4,conf='low',unk=True)
o('N48o','G3','Ожидание Kaggle: опровергатель на 14 висящих шагах textsynth2','test -s las_v2/e2/refute48/results.json',1.0,180,['N48a'],[KG])
b('N48b','G3','LAS-048: анализ (сколько из 14 закрыто, 9 испорченных по ключу), отчёт REFUTE_report.md','test -s las_v2/REFUTE_report.md',3,3,3,deps=['N48o'])
b('N40a','G3','LAS-040: второй независимый перевод (другие промпты/модель) для textsynth2 и replay_16','test -s las_v2/nver/trans_B.json',3,4,3,ag=4)
b('N40b','G3','LAS-040: задачи эквивалентности A<->B через las_direction, пакет Kaggle','test -s las_v2/nver/tasks.json',3,4,3,deps=['N40a'])
o('N40o','G3','Ожидание Kaggle: эквивалентность N-версий','test -s las_v2/nver/results.json',1.0,180,['N40b'],[KG])
b('N40c','G3','LAS-040: метрика согласия (equivalent/stronger/weaker/unknown), воздержание при расхождении, отчёт NVER_report.md','test -s las_v2/NVER_report.md',3,3,3,deps=['N40o'])
b('S21a','G3','LAS-021: сбор датасета дообучения малого переводчика из троек LAS-038 (фильтры, сплит по статьям)','test -s las_v2/dataset/sft/train.jsonl',5,5,4,params=[('triples',25983,'шт','measured','LAS-038')])
b('S21b','G3','LAS-021: формат SFT/скрипт обучения (Qwen 7-8B LoRA) и защита от утечки в test','test -s las_v2/dataset/sft/train_script.py',5,4,4,deps=['S21a'])
o('S21o','G3','Ожидание GPU Kaggle: дообучение Qwen 7-8B LoRA (квота 30 ч/нед)','test -s las_v2/dataset/sft/adapter.ok',6.0,720,['S21b'],[('gpu_quota',30,'h/week','reference_class','Kaggle docs: 30 ч GPU/нед на аккаунт (не проверено)'),('train_hours',6,'h','assumption','нет замера на нашем датасете')],conf='low')
b('S21c','G3','LAS-021: оценка малой модели vs Claude на dev (typecheck, сравнение), отчёт SFT_report.md','test -s las_v2/SFT_report.md',4,4,4,deps=['S21o'])
# ---- тезисы (текст) ----
b('H1','G1','Тезисы: структура 5 стр. и таблица тезис→доказательство (ссылки на PANEL.md, FUNNEL, GUARDS, MUTBENCH)','test -s las_v2/thesis/outline.md',3,2,6)
b('H2','G1','Тезисы §1-2: постановка, семантика вердикта, область, связанные работы','test -s las_v2/thesis/s12.md',6,2,6,deps=['H1'],web=2)
b('H3','G1','Тезисы §3: метод - слои защиты (G1-G10, O11/O14, direction, оркестратор B7, политика вердикта)','test -s las_v2/thesis/s3.md',6,3,6,deps=['H1'])
b('H4','G1','Тезисы §4: результаты (воронка, mutbench, mutation score, test/test2) и ограничения','test -s las_v2/thesis/s4.md',6,3,6,deps=['H1','M28c','B39c','F7'])
b('H5','G1','Сборка md-черновика 5 стр., claim_critic по абзацам','test -s las_v2/thesis/draft.md',4,3,4,deps=['H2','H3','H4'])
o('H5u','G1','Утверждение пользователем md-черновика тезисов (markdown-first)','test -s las_v2/thesis/md_ok.md',3.0,4320,['H5'],USR(3,72))
b('H6','G1','LaTeX/PDF 5 стр. по утверждённому md, вычитка','test -s las_v2/thesis/thesis.pdf',5,6,3,deps=['H5u'])
o('H6a','G1','Согласование с научруком (ожидание правок)','test -s las_v2/thesis/advisor_ok.md',48.0,7200,['H6'],[('advisor_review',2,'day','assumption','нет истории ответов научрука; в v1 плана 3 дня P50 / 10 дней P80')])
b('H7','G1','Правки по замечаниям и финальная отправка тезисов','test -s las_v2/thesis/thesis_final.pdf',4,3,3,deps=['H6a'])
# ---- G2: доклад ----
b('T1','G2','Доклад: слайды md (тезис→доказательство, демо, ограничения, дорожная карта)','test -s las_v2/talk/slides.md',8,3,6,deps=['H5','F7'])
o('T1u','G2','Утверждение пользователем md слайдов','test -s las_v2/talk/md_ok.md',3.0,4320,['T1'],USR(3,72))
b('T2','G2','Доклад: Beamer/PDF по утверждённому md','test -s las_v2/talk/slides.pdf',6,6,3,deps=['T1u'])
b('T3','G2','Доклад: прогон демо и репетиция, ответы на вопросы (Q&A-лист)','test -s las_v2/talk/QA.md',5,4,5,deps=['T2','V3'])
b('T4','G2','Доклад готов: финальная проверка файлов и чисел против отчётов','test -s las_v2/talk/READY.md',1,2,3,deps=['T3','C35b'])
json.dump(dict(
 goals={'G1':'Тезисы 5 стр. к 15.12.2026: измерения (mutation score, mutbench, контекст/идиомы), заморозка v1 и тесты test/test2, текст',
        'G2':'Доклад ~31.01.2027: независимая проверка G10/B7, интерфейс инструментов, слайды, Q&A',
        'G3':'Расширения (режутся): переходники конвенций LAS-046, опровергатель LAS-048, N-версии LAS-040, дообучение LAS-021'},
 env={'route':'direct'},
 milestones={'thesis_2026-12-15':{'ticket':'H7','deadline':'2026-12-15'},'talk_2027-01-31':{'ticket':'T4','deadline':'2027-01-31'}},
 calendar={'today':'2026-11-20','ai_hours_per_day':{'p50':4.0,'p20':2.5,'source':'assumption','ref':'окно квоты Claude 5 ч уже на 89% в ночь 19-20.11 (STATUS.md); недельный лимит не измерен; сценарии 2.5 и 6 ч в forecast_*'},
 'parallel':{'lo':1.0,'hi':2.0,'source':'assumption','ref':'сессия Claude + Codex-воркер + ядра Kaggle'}},
 tickets=T),open('las_plan_v2.json','w'),ensure_ascii=False,indent=1)
print(len(T))
