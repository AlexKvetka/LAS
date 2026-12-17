Переделай P4b под Kaggle с интернетом (как прежний las-b3-rank): веса НЕ загружать датасетами.
- kernel-metadata: enable_internet true; dataset_sources только coverrosk/las-p4b-embeddings-data.
- Модели качать huggingface_hub.snapshot_download с фиксированной ревизией (Qwen: получить SHA при запуске и записать в meta) в /tmp, удалять после модели (диск ограничен).
- Smoke и полный прогон должны запускаться push-ем без аргументов: константа SMOKE вверху файла (сейчас True). Сначала smoke всех трёх моделей с замером секунд на 100 объектов и оценкой полного времени в логе.
- Добавь файл dataset-metadata.json для приватного датасета из prepared/data. Запусти prep.py --out prepared локально.
- README: точные команды kaggle для этого. Ничего не отправлять, без сети, пиши только в эту папку. Ответ <= 6 строк.
