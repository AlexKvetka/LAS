# Блок 1. Разбиение статьи

Из каталога `blocks/split`:

```sh
python3 ../contracts/run.py --config config_split.json
python3 ../contracts/run.py --config config_split.json --input data/docs.jsonl
python3 split.py < data/docs.jsonl | cmp data/steps_rules.jsonl -
python3 ../contracts/contracts.py check 1 out data/steps_rules.jsonl
python3 -m pytest -q -p no:cacheprovider
```

`config_split.json` содержит абсолютный путь к `split.py`. При переносе блока обновите этот путь. Команда читает UTF-8 JSONL из stdin, пишет шаги в stdout, счётчики в stderr. Подготовка пакета с моделью описана в [kaggle/README.md](kaggle/README.md).
