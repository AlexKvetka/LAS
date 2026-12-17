"""Freeze the P31/P39 dev contexts in a self-contained Kaggle script."""
import ast
from base64 import b85encode
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BLOCKS = HERE.parent
MARKER = "\n# Frozen P46 inputs\n"


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def contexts():
    p31, p39 = (read(BLOCKS / p / "context.json") for p in ("p31", "p39"))
    merged = read(BLOCKS / "p31/shards/context.json")
    if not p31.keys() == p39.keys() == merged.keys() or len(p31) != 20:
        raise ValueError("Expected the same 20 dev tasks across P31 and P39")
    sources = {"gold": p31, "pipe_emb": p39}
    for task, arms in merged.items():
        for arm, source in sources.items():
            if arms[arm] != source[task][arm]:
                raise ValueError(f"Context mismatch for {task}/{arm}")
    return {task: {arm: arms[arm]["context"] for arm in sources} for task, arms in sorted(merged.items())}


def freeze(context, meta, library):
    declarations, ids, counts = [], {}, Counter()
    for task, arms in context.items():
        for arm, rows in arms.items():
            for index, row in enumerate(rows, 1):
                key = row["name"], row["type"]
                if not all(isinstance(x, str) and x.strip() for x in key):
                    raise ValueError(f"Empty declaration at {task}/{arm}/{index}")
                if key not in ids:
                    ids[key] = len(declarations)
                    declarations.append({"name": key[0], "type": key[1], "uses": [],
                                         "library": library.get(key[0])})
                declarations[ids[key]]["uses"].append([task, arm, index])
                counts[arm] += 1
    return {"meta": meta, "declarations": declarations, "occurrences": dict(counts)}


def model_meta():
    p31 = BLOCKS / "p31"
    runtime = (p31 / "kaggle_full/kernel_script.py").read_text(encoding="utf-8")
    line = runtime.split("\n# P31 frozen inputs\n", 1)[1].splitlines()[0]
    call = ast.parse(line).body[0].value
    meta = json.loads(ast.literal_eval(call.args[0]))["meta"]
    observed = read(p31 / "shards_out/p31-gold/meta.json")
    keys = ("model_id", "model_revision")
    if any(meta[key] != observed[key] for key in keys):
        raise ValueError("P31 model settings disagree with its observed run")
    return {**{key: meta[key] for key in keys}, "dtype": "float16"}


def libraries(names):
    corpus = BLOCKS / "p11/corpus/out/decls.jsonl.gz"
    digest = hashlib.sha256(corpus.read_bytes()).hexdigest()
    for p in ("p31", "p39", "p29"):
        if digest != read(BLOCKS / p / "design.json")["corpus_sha256"]:
            raise ValueError(f"Corpus does not match {p}")
    with gzip.open(corpus, "rt", encoding="utf-8") as stream:
        found = {row["name"]: row["module"].split(".")[0] for line in stream
                 if (row := json.loads(line))["name"] in names}
    if found.keys() != names or set(found.values()) - {"Physlib", "Mathlib"}:
        raise ValueError(f"Unclassified gold names: {names - found.keys()} / {set(found.values())}")
    return found


def main():
    context = contexts()
    names = {row["name"] for arms in context.values() for row in arms["gold"]}
    library = libraries(names)
    data = freeze(context, model_meta(), library)
    packed = b85encode(gzip.compress(json.dumps(data, ensure_ascii=False).encode(), mtime=0)).decode()
    path = HERE / "kaggle/kernel_script.py"
    runtime = path.read_text(encoding="utf-8").split(MARKER, 1)[0]
    path.write_text(runtime + MARKER + f"INPUTS = {packed!r}\n\n"
                    'if __name__ == "__main__":\n'
                    '    data, digest = unpack(INPUTS)\n'
                    '    run(data, digest, Path("/kaggle/working"))\n', encoding="utf-8")
    print({**data["occurrences"], "unique": len(data["declarations"]),
           "gold_by_library": dict(Counter(library.values()))})


if __name__ == "__main__":
    main()
