#!/usr/bin/env python3
"""Ответы Codex на E1 empty-arm (84 слепых запросов P49-main).

Чанки по 21 запрос; codex exec сам читает чанк и пишет сырой ответ.
После каждого чанка — валидация JSONL и извлечение lean_type (extract_type
из p11/stepfun) в формат ответов E0/E2 (blocks/p31/shards_out/p31-gold/answers.jsonl).
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "p11"))
from stepfun.kernel_template import extract_type  # noqa: E402

E1 = HERE
CHUNKS = E1 / "chunks"
RAW = E1 / "codex_raw"
OUT = E1 / "answers_empty.jsonl"
LOG = E1 / "codex_empty.log"

INSTRUCTIONS = """You are answering a batch of formalization requests.

Read the JSONL file {chunk}: each row has "id" and "messages" (system+user).
For EACH row, in order:
1. Take the user message as the exact request.
2. Produce the answer EXACTLY in the format the request asks for: a Lean 4
   snippet starting with ```lean (imports/header, then
   `theorem my_favorite_theorem ...`). No explanations outside the code block.
3. Append ONE line to {out}: {{"id": <same id>, "raw_output": <your full answer text>}}
   (raw_output must be a single JSON string, newlines escaped).

Rules: process ALL rows, do not skip ids, do not add commentary lines to the
JSONL, do not modify {chunk}. If a request is unanswerable, still write the row
with raw_output explaining the blocker in one line.
When done, print DONE <n> where n = number of rows written."""


def split_chunks(n=21):
    rows = [json.loads(l) for l in (E1 / "model/empty.jsonl").read_text().splitlines() if l.strip()]
    CHUNKS.mkdir(parents=True, exist_ok=True)
    RAW.mkdir(parents=True, exist_ok=True)
    parts = [rows[i:i + n] for i in range(0, len(rows), n)]
    for i, part in enumerate(parts, 1):
        p = CHUNKS / f"part{i}.jsonl"
        if not p.exists():
            p.write_text("".join(json.dumps(r, ensure_ascii=False) + "\n" for r in part))
    return len(parts)


def run_chunk(i):
    chunk = CHUNKS / f"part{i}.jsonl"
    out = RAW / f"part{i}.jsonl"
    prompt = INSTRUCTIONS.format(chunk=chunk, out=out)
    with open(LOG, "a") as log:
        log.write(f"=== chunk {i} start {subprocess.check_output(['date']).decode().strip()}\n")
        r = subprocess.run(["codex", "exec", "--sandbox", "workspace-write", prompt],
                           cwd=str(HERE), stdout=log, stderr=subprocess.STDOUT, timeout=5400)
        log.write(f"=== chunk {i} rc={r.returncode}\n")
    return r.returncode, out


def validate(i):
    chunk = {json.loads(l)["id"] for l in (CHUNKS / f"part{i}.jsonl").read_text().splitlines() if l.strip()}
    out = RAW / f"part{i}.jsonl"
    if not out.exists():
        return None
    rows = []
    for l in out.read_text().splitlines():
        l = l.strip()
        if not l:
            continue
        try:
            d = json.loads(l)
            if set(d) == {"id", "raw_output"}:
                rows.append(d)
        except ValueError:
            continue
    ids = {r["id"] for r in rows}
    return {"total": len(rows), "expected": len(chunk), "missing": sorted(chunk - ids), "extra": sorted(ids - chunk)}


def finalize():
    answers = []
    for p in sorted(RAW.glob("part*.jsonl")):
        for l in p.read_text().splitlines():
            l = l.strip()
            if not l:
                continue
            try:
                d = json.loads(l)
            except ValueError:
                continue
            if set(d) != {"id", "raw_output"}:
                continue
            answers.append({"id": d["id"], "lean_type": extract_type(d["raw_output"]),
                            "raw_output": d["raw_output"], "model": "codex-cli-0.172"})
    OUT.write_text("".join(json.dumps(a, ensure_ascii=False) + "\n" for a in answers))
    return len(answers), sum(1 for a in answers if a["lean_type"])


def main():
    n = split_chunks()
    for i in range(1, n + 1):
        out = RAW / f"part{i}.jsonl"
        if out.exists() and not validate(i)["missing"]:
            print(f"chunk {i}: already complete")
            continue
        rc, _ = run_chunk(i)
        stat = validate(i)
        print(f"chunk {i}: rc={rc} {stat}")
    total, extracted = finalize()
    print(f"answers_empty.jsonl: {total} rows, {extracted} with extracted lean_type")


if __name__ == "__main__":
    main()
