# LAS P4b · эмбеддинги PhysLib

## Подготовка на CPU

Из каталога P4b, в окружении с Python ≥ 3.10, NumPy и SciPy:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 prep.py --out prepared
```

`prep.py` использует соседний `graph_recheck/las_graph_walk_noleak.py`, исходный LAS-дамп и дерево импортов PhysLib. В `prepared/data/` лежат 12 693 пары «имя, тип», запросы T для 1061 held-теоремы и 300 запросов N. Для N seed 36 применяется к отсортированным именам с непустыми, уникальными после удаления краевых пробелов docstring. В `prepared/eval-data.json.gz` находятся эталоны, маски доступности и списки обхода графа для оценки на CPU.

## Входы Kaggle

Приватный скрипт `coverrosk/las-p4b-embeddings` использует GPU, интернет и приватный датасет `coverrosk/las-p4b-embeddings-data`. Для первой загрузки выполните команду из каталога P4b под аккаунтом `coverrosk`. Kaggle CLI создаёт датасет приватным по умолчанию.

```bash
kaggle datasets create -p prepared/data --keep-tabular
```

Для обновления уже созданного датасета:

```bash
kaggle datasets version -p prepared/data --keep-tabular -m "Update P4b inputs"
```

Скрипт скачивает модели через `huggingface_hub.snapshot_download` в отдельные временные каталоги в `/tmp` и удаляет каждый каталог после обработки модели. StepFun закреплён на `fb0dc612761fecd64ebbc489c2a3417e9ea01968`, ATF на `f2c0e32190550e9ce947a25374536e188fb829f8`. При запуске скрипт получает SHA ветки `main` Qwen, закрепляет скачивание за этим коммитом и записывает его в `qwen-revision.json` и `meta.json` матриц Qwen.

## Команды для будущего запуска

В `kernel/kernel_script.py` задано `SMOKE = True`. Сначала запустите smoke и дождитесь завершения. Для каждой модели лог показывает секунды на 100 объектов и оценку полного времени по этапам. Общая оценка свежего прогона включает скачивание и загрузку моделей, эмбеддинги и перевод StepFun.

```bash
kaggle kernels push -p kernel
kaggle kernels status coverrosk/las-p4b-embeddings
kaggle kernels output coverrosk/las-p4b-embeddings -p kaggle-smoke
```

После проверки smoke установите `SMOKE = False` и запустите полный прогон тем же способом:

```bash
kaggle kernels push -p kernel
kaggle kernels status coverrosk/las-p4b-embeddings
kaggle kernels output coverrosk/las-p4b-embeddings -p kaggle-full
```

Kaggle запускает скрипт без аргументов. Входы ищутся в `/kaggle/input`. Smoke сохраняет эмбеддинги первых 100 объектов каждого набора и переводит первые четыре запроса N. Выберите ускоритель с двумя GPU, например GPU T4 ×2. Среда Kaggle должна содержать CUDA, PyTorch, NumPy, Transformers ≥ 4.51, Accelerate и huggingface_hub.

Модели обрабатываются последовательно в FP16 на GPU. StepFun и ATF распределяются по двум GPU, Qwen помещается на первой. Для всех моделей размещение проверяется по `hf_device_map` и устройствам тензоров. По умолчанию вход ограничен 512 токенами, размер батча 4, жадный перевод StepFun ограничен 6144 новыми токенами. Используется последний скрытый слой, pooling по последнему токену с ненулевой маской и среднее по той же маске. Векторы нормируются в float32 и сохраняются в float16.

Сначала сохраняются векторы корпуса, T и N для всех трёх моделей. Затем StepFun переводит запросы N, а Qwen кодирует переводы. При ошибке на первом этапе повторный запуск использует валидные сохранённые матрицы и запускает перевод после сохранения остальных. StepFun и Qwen могут скачиваться повторно между этапами, поскольку временные каталоги освобождаются после использования. Во время длительных этапов лог обновляется каждые 30 секунд и показывает число обработанных и пустых результатов и оценку остатка.

Результаты лежат в `/kaggle/working/p4b/{full,smoke}/<модель>/<pooling>/<набор>/`. Для каждой матрицы записываются `vectors.npy`, `ids.json` и `meta.json` с ревизией и SHA-256 входа. Переводы и полные ответы StepFun сохраняются в `stepfun/translations.json` после каждого запроса, их Qwen-векторы лежат в `qwen/{last,mean}/N_lean/`. Пустые извлечения учитываются как промахи dense-поиска. Готовые матрицы и переводы используются повторно при совпадающих входах и параметрах. Сохраните выходной каталог при перезапуске в новой сессии Kaggle. `errors.json` содержит сбои отдельных этапов.

## Оценка на CPU

Укажите выгруженный каталог `p4b`, внутри которого лежит `full/` или `smoke/`.

```bash
python3 eval.py --prepared prepared --vectors ./p4b --out summary.json
python3 eval.py --prepared prepared --vectors ./p4b --smoke --out smoke-summary.json
```

Оценка считает средний по запросам recall@10/50/200 для BM25, dense и RRF с BM25. Для T применяются исходные ограничения видимости Lean. Обход `nonheld_bodies_only` из `graph_recheck` оценивается самостоятельно и в RRF с BM25 и dense. RRF использует первые 200 результатов и (k=10). Для N с переводом BM25 использует исходный docstring. В smoke метрики перевода считаются по четырём соответствующим запросам, остальные метрики N по 100. Эталоны за пределами 100 объявлений остаются в знаменателе, поэтому метрики smoke служат проверкой тракта.
