import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
INSTRUCTIONS = """You are answering a batch of formalization requests.

Read the JSONL file {chunk}: each row has "id" and "messages" (system+user).
For EACH row, in order:
1. Take the user message as the exact request.
2. Produce the answer EXACTLY in the format the request asks for: a Lean 4
   snippet (imports/header, then `theorem my_favorite_theorem ...`).
   No explanations outside the code.
3. Append ONE line to {out}: {{"id": <same id>, "raw_output": <full answer text>}}
   (single JSON string per line, newlines escaped).

Rules: process ALL rows, never skip ids, no commentary lines in the JSONL,
do not modify {chunk}. If a request is unanswerable, still write the row with
raw_output = one-line explanation of the blocker. This directory contains the
request files and nothing else; do not look for any other data.
When done, print DONE <n> (n = rows written)."""

for i in range(1, 5):
    chunk = HERE / f"part{i}.jsonl"
    out = HERE / f"raw_part{i}.jsonl"
    prompt = INSTRUCTIONS.format(chunk=chunk.name, out=out.name)
    with open(HERE / "clean_codex.log", "a") as log:
        log.write(f"=== chunk {i} start\n")
        r = subprocess.run(["codex", "exec", "--sandbox", "workspace-write", prompt],
                           cwd=str(HERE), stdout=log, stderr=subprocess.STDOUT, timeout=5400)
        log.write(f"=== chunk {i} rc={r.returncode}\n")
print("CLEAN_DONE")
