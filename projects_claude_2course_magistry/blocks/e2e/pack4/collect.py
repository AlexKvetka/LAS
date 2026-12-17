"""Convert a downloaded StepFun answers.jsonl to block 4 JSONL."""

import argparse
import json
from pathlib import Path
import sys


def collect(answers, package):
    requests = {row["id"]: row for row in package["prompts"]}
    seen = set()
    converted = []
    for line in answers:
        row = json.loads(line)
        attempt_id = row["id"]
        request = requests.get(attempt_id)
        if request is None or request["prompt_id"] != row["prompt_id"] or attempt_id in seen:
            raise ValueError(f"Unexpected, mismatched or duplicate answer: {attempt_id}")
        seen.add(attempt_id)
        converted.append(dict(step_id=request["task_id"], attempt_id=attempt_id,
                              lean_type=row["lean_type"] or None,
                              tokens=0 if row["output_tokens"] is None else row["output_tokens"]))
    return converted


if __name__ == "__main__":
    sys.dont_write_bytecode = True
    from push.kernel_script import P45_INPUTS

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("answers", type=Path)
    with parser.parse_args().answers.open(encoding="utf-8") as stream:
        for answer in collect(stream, P45_INPUTS):
            print(json.dumps(answer, ensure_ascii=False))
