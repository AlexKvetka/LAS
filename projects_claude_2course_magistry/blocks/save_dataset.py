"""Сохранить все результаты blocks/ (переводы, вердикты Lean, векторы, запросы) в приватный Kaggle-датасет.
Запуск: python3 save_dataset.py "что добавлено". Токен берётся из ~/.env, не печатается."""
import json, os, re, shutil, subprocess, sys, pathlib
H = pathlib.Path(__file__).resolve().parent
ID = '[kaggle-user-3]/las-blocks-results'
KB = os.path.expanduser('~/.venvs/kaggle-cli/bin/kaggle')
NAMES = {'answers.jsonl', 'raw_outputs.jsonl', 'meta.json', 'prompts.jsonl', 'results.json', 'lean.jsonl',
         'Round.lean', 'batch.json', 'metrics.json', 'report.json', 'config.json', 'ids.json', 'translations.json'}
out = H / '_dataset'
shutil.rmtree(out, ignore_errors=True); out.mkdir()
n = 0
for f in H.rglob('*'):
    if f.is_file() and '_dataset' not in f.parts and (f.name in NAMES or f.suffix == '.npy') and f.stat().st_size < 20_000_000:
        # плоские имена: путь зашит в имя файла, чтобы ничего не терялось и не перезаписывалось
        shutil.copy2(f, out / '__'.join(f.relative_to(H).parts)); n += 1
# archive: всё остальное (код, отчёты, документы проекта) одним файлом, без корпуса и временного
import tarfile
SKIP = {'_dataset', 'corpus', 'polyanin_public', '__pycache__', 'prepared'}
with tarfile.open(out / 'project_snapshot.tar.gz', 'w:gz') as tar:
    tar.add(H.parent, arcname='claude_2course_magistry', filter=lambda m: None if SKIP & set(m.name.split('/')) or m.name.endswith(('.log', '.npy')) else m)
(out / 'dataset-metadata.json').write_text(json.dumps({'id': ID, 'title': 'LAS Blocks Results', 'licenses': [{'name': 'other'}]}))
tok = next(m[1] for l in open(os.path.expanduser('~/.env'))
           if (m := re.match(r'(?:export )?api_token_[kaggle-user-1]_kaggle=["\']?([^"\'\s]+)', l)))
env = dict(os.environ, KAGGLE_API_TOKEN=tok); env.pop('KAGGLE_CONFIG_DIR', None)
run = lambda a: subprocess.run([KB, *a], env=env, capture_output=True, text=True, timeout=3000)
exists = 'ready' in run(['datasets', 'status', ID]).stdout.lower()
r = run(['datasets', 'version', '-p', str(out), '-m', sys.argv[1] if len(sys.argv) > 1 else 'update']) if exists \
    else run(['datasets', 'create', '-p', str(out)])
print(f'файлов {n}; {"новая версия" if exists else "создан"} {ID}; код {r.returncode}')
print('\n'.join(l for l in (r.stdout + r.stderr).split('\n') if re.search('error|private|success|being|http', l, re.I))[-600:])
