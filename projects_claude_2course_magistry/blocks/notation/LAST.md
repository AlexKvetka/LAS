Отбор сократил список кандидатов на отложенной части со 152 до 64. С учётом пропущенных задач F1 вырос с 44,5% до 61,8%, полнота снизилась с 79,7% до 64,4%, а число полностью покрытых теорем упало с 12 до 7 из 19. Ближайшие кандидаты дали F1 45,5%, чужие описания — 60,5%. Заметный вклад правильного описания на отложенной части не подтвердился. Правила после заморозки не менялись. [Отчёт](/home/[user]/claude_vibecode/projects/claude_2course_magistry/blocks/notation/out/choose_report.md)

`notation.py` принял 3 из 4 шагов, для одного вернул `abstain` с причиной `no_symbols`. Контракт прошёл. Все 10 тестов прошли, включая старые 3. Семантическую точность таблиц на других статьях не проверял.

```bash
python3 choose.py --holdout
python3 notation.py < ../contracts/fixtures/2.in.jsonl > out/fixture2.out.jsonl
python3 ../contracts/contracts.py check 2 out out/fixture2.out.jsonl
python3 -m pytest -q -p no:cacheprovider
```