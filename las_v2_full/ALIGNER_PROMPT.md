# Промпт воркеру-выравнивателю

Ты слепой выравниватель. Прочти протокол `thesis/agent_formalized_tasks/las_v2/ALIGNER_PROTOCOL.md`.

Вход: gold кейса CASE (gold_steps.yaml, gold_lean_map.yaml, ref_statements.yaml в директории кейса) и предсказанные шаги PRED_STEPS.json. Доступ только на чтение.

Задача: сопоставить шаги по смыслу (склейка и расщепление допускаются; критерии в протоколе §B1) и, где есть формализации, оценить эквивалентность перевода (§B2: Lean, иначе два независимых прохода, расхождение = unclear). При спорах считай как несовпадение.

Выход: ровно ОДИН файл AGG.json:
{"case": "CASE", "n_gold": int, "n_pred": int, "matched": int, "missed": int, "extra": int, "extra_refinement": int, "extra_unsupported": int, "extra_out_of_scope": int, "merged_pairs": int, "split_pairs": int, "b2": {"compared": int, "equivalent": int, "not_equivalent": int, "unclear": int}, "aligner_id": "метка", "notes": "метка"}

Каждый extra раздели (протокол, раздел «Extra: refinement против unsupported»): refinement = корректный подшаг или явно следует из текста источника без новой идеи; unsupported = новая идея/внешний факт без опоры в тексте или неверно; out_of_scope = опирается на текст, но не шаг доказательства (справка, пояснение, мотивация, обзор); сомнение между refinement и unsupported = unsupported. Сумма трёх равна extra.

Жёсткие запреты:
- никаких других полей; строки ≤80 символов; никаких id шагов (S12, T3, D01 и т. п.) и никакого текста gold или pred;
- не пиши промежуточных файлов с содержимым gold, не копируй gold в рабочие директории и логи, не печатай его в вывод команд;
- финальный отчёт: одна строка «AGG.json записан» и инварианты (matched+missed=n_gold, extra≤n_pred, сумма b2=compared). Никаких пересказов, примеров, «пропущен шаг про …».
- Не запускай las_align_eval.py и las_testgate.py: это делает оператор.
