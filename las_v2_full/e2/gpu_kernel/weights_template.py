import os, sys, json, time, hashlib, traceback, shutil
OUT = "/kaggle/working"; REPO = "@@REPO@@"; NAME = "@@NAME@@"
T0 = time.time()
try:
    from huggingface_hub import snapshot_download, HfApi
    rev = HfApi().model_info(REPO).sha
    d = f"{OUT}/{NAME}"
    snapshot_download(REPO, revision=rev, local_dir=d, allow_patterns=["*.json", "*.safetensors", "*.txt", "*.model", "*.jinja", "*.py"])
    shutil.rmtree(f"{d}/.cache", ignore_errors=True); shutil.rmtree(f"{d}/.git", ignore_errors=True)
    files = []
    for r, _, fs in os.walk(d):
        for f in sorted(fs):
            p = os.path.join(r, f); h = hashlib.sha256()
            with open(p, "rb") as fh:
                for c in iter(lambda: fh.read(1 << 24), b""): h.update(c)
            files.append({"path": os.path.relpath(p, d), "bytes": os.path.getsize(p), "sha256": h.hexdigest()})
    man = {"repo_id": REPO, "revision": rev, "download_secs": round(time.time() - T0, 1),
           "total_bytes": sum(x["bytes"] for x in files), "files": files}
    json.dump(man, open(f"{d}/MANIFEST.json", "w"), indent=1)
    print("DONE", REPO, rev, man["total_bytes"], man["download_secs"], flush=True)
except Exception as e:
    open(f"{OUT}/error.txt", "w").write(traceback.format_exc()); print("REASON:", repr(e)[:200], flush=True)
