"""Read and verify the frozen P11 round-one inputs by attempt ID."""
from collections import Counter
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent / "p11/runs/sf2/round-1"


def digest(value):
    return hashlib.sha256(json.dumps(value, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def index(rows):
    by_id = {row["id"]: row for row in rows}
    if len(by_id) != len(rows):
        raise ValueError("Duplicate attempt ID")
    return by_id


def load(root=ROUND):
    def read(name):
        return json.loads((root / name).read_text(encoding="utf-8"))

    def read_lines(name):
        return index([json.loads(line) for line in (root / name).read_text(encoding="utf-8").splitlines()])

    batch = read("batch.json")
    results = read("results.json")
    prompts = read_lines("prompts.jsonl")
    answers = read_lines("answers.jsonl")
    rows = index(batch["rows"])
    verdicts = index(results["results"])
    if batch["round"] != 1 or len(rows) != 100:
        raise ValueError("Expected the complete P11 round one")
    if not (prompts.keys() == answers.keys() == rows.keys() == verdicts.keys()):
        raise ValueError("Attempt IDs differ across P11 inputs")
    tasks = {prompt["task_id"] for prompt in prompts.values()}
    design = {f"{arm}-{task}-r1-a{attempt}" for task in tasks
              for arm, attempt in (("A", 1), ("A", 2), ("A", 3), ("B", 1), ("C", 1))}
    if len(tasks) != 20 or rows.keys() != design:
        raise ValueError("Unexpected allocation of round-one attempts")
    if (batch["batch_id"] != digest({k: v for k, v in batch.items() if k != "batch_id"})
            or batch["batch_id"] != results["batch_id"]
            or batch["answers_sha256"] != digest([answers[key] for key in rows])
            or results != read("checked.json")):
        raise ValueError("P11 batch or verdict provenance does not match")
    for key, row in rows.items():
        prompt, answer, verdict = prompts[key], answers[key], verdicts[key]
        if (prompt["round"] != 1 or answer["prompt_id"] != prompt["prompt_id"]
                or prompt["prompt_id"] != digest({k: v for k, v in prompt.items() if k != "prompt_id"})
                or row["lean_type"] != answer["lean_type"]):
            raise ValueError(f"Prompt or answer mismatch for {key}")
        accepted, reference_ok = verdict["accepted"], verdict["reference_ok"]
        forward, backward, equivalent = (verdict[field] for field in ("forward", "backward", "equivalent"))
        valid_flags = (
            all(type(flag) is bool for flag in (forward, backward, equivalent))
            and equivalent == (forward and backward)
            if reference_ok is True else
            reference_ok is (False if accepted else None) and (forward, backward, equivalent) == (None, None, None)
        )
        if (type(accepted) is not bool or accepted == bool(verdict["errors"])
                or (reference_ok is True and not accepted) or not valid_flags):
            raise ValueError(f"Inconsistent P11 verdict for {key}")
        source = answer.get("reused_from")
        expected_source = None if prompt["arm"] == "A" else f"A-{prompt['task_id']}-r1-a1"
        if source != expected_source:
            raise ValueError(f"Unexpected answer origin for {key}")
        if source:
            original_prompt = prompts[source]["prompt"]
            if (prompt["prompt"] != original_prompt or row["lean_type"] != rows[source]["lean_type"]
                    or {k: v for k, v in verdict.items() if k != "id"}
                    != {k: v for k, v in verdicts[source].items() if k != "id"}):
                raise ValueError(f"Inconsistent copied answer or verdict for {key}")
    metrics = read("metrics.json")
    arm_calls = Counter(prompt["arm"] for prompt in prompts.values())
    for arm, calls in arm_calls.items():
        accepted_tasks = {prompts[key]["task_id"] for key, row in verdicts.items()
                          if row["accepted"] and prompts[key]["arm"] == arm}
        if (metrics[arm]["calls"], metrics[arm]["accepted_tasks"]) != (calls, len(accepted_tasks)):
            raise ValueError(f"P11 metrics disagree for arm {arm}")
    return batch, rows, prompts, answers, verdicts
