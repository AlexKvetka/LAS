# Калибровка выравнивателя на dev (кейс 20years, train)

Данные: pred = e1_splitter/blind_steps.yaml (48 шагов), gold = 20years/v2_steps.yaml (84). Агрегаты в `align_calibration.json` получены из ручного выравнивания E1 (alignment.csv, alignment_blind.csv; strict = full+partial), прогнаны через `tools/las_align_eval.py`.

| | E1 | las_align_eval |
|---|---|---|
| recall | 77/84 = 91.7% | 77/84, CP95 [83.6, 96.6] |
| precision | 47/48 = 97.9% | (48−1)/48, CP95 [88.9, 99.9] |
| merged_pairs / split_pairs | — | 21 / 7 |
| B2 | не измерялся | 0 сравнений |

Расхождения: нет, цифры совпали, но это **тавтология**: те же данные E1 пересчитаны в формат схемы, независимый оценщик не участвовал. Значит проверено только: схема, арифметика, интервалы. Независимая проверка согласия: запустить воркера по ALIGNER_PROMPT на 20years (и по возможности allanach-u1) и сравнить его AGG с этим файлом; допуск, например, |Δrecall| ≤ 5 п.п. Оговорка про precision: в схеме `extra` = pred без аналога, поэтому precision считается как (n_pred−extra)/n_pred, а не matched/n_pred (при склейках matched/n_pred не имеет смысла).
