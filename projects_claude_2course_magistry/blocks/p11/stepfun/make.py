"""Build a Kaggle translator package alongside one P11 round's prompts."""

import argparse
import hashlib
from itertools import islice
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
BASE_SEED = 42


def seed_for(row):
    # Match seeds across arms for the same task, round and attempt.
    key = json.dumps([row["task_id"], row["round"]], ensure_ascii=False)
    group = int.from_bytes(hashlib.sha256(key.encode()).digest()[:4], "big")
    return (BASE_SEED + 3 * group + row["attempt"] - 1) % (2**32)


def build(round_dir, *, limit=None, kernel_id=None, out=None):
    if limit is not None and limit < 1:
        raise ValueError("--limit must be positive")
    with (round_dir / "prompts.jsonl").open(encoding="utf-8") as stream:
        rows = (json.loads(line) for line in stream if line.strip())
        prompts = list(islice(rows, limit))
    seeds = {row["id"]: seed_for(row) for row in prompts}
    if not prompts or len(seeds) != len(prompts):
        raise ValueError("Expected nonempty prompts.jsonl with distinct IDs")
    inputs = {
        "prompts": prompts,
        "meta": {
            "model_id": "stepfun-ai/StepFun-Formalizer-7B",
            "model_revision": "fb0dc612761fecd64ebbc489c2a3417e9ea01968",
            "dtype": "float16",
            "base_seed": BASE_SEED,
            "seeds": seeds,
            "generation_params": {
                "do_sample": True,
                "temperature": 0.7,
                "top_p": 0.95,
                "top_k": 0,
                "max_new_tokens": 6144,
            },
        },
    }
    template = (HERE / "kernel_template.py").read_text(encoding="utf-8")
    payload = json.dumps(inputs, ensure_ascii=True, separators=(",", ":"))
    script = template + f'\n\nif __name__ == "__main__":\n    run(json.loads({payload!r}))\n'
    output = out if out is not None else round_dir / "stepfun"
    metadata = (HERE / "kernel-metadata.json").read_bytes()
    if kernel_id is not None:
        kernel = json.loads(metadata)
        kernel["id"] = kernel_id
        metadata = (json.dumps(kernel, indent=2) + "\n").encode("utf-8")
    output.mkdir(mode=0o700, exist_ok=True)
    (output / "kernel_script.py").write_text(script, encoding="utf-8")
    (output / "kernel-metadata.json").write_bytes(metadata)
    return output


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("round_dir", type=Path)
    parser.add_argument("--limit", type=int, help="Package only the first N prompts")
    parser.add_argument("--kernel-id", help="Override the Kaggle kernel ID")
    parser.add_argument("--out", type=Path, help="Output directory (default: ROUND_DIR/stepfun)")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 1:
        parser.error("--limit must be positive")
    print(build(args.round_dir, limit=args.limit, kernel_id=args.kernel_id, out=args.out))
