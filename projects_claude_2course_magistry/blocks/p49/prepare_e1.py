"""Make blind Codex requests and a private evaluation key for P49-main."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "p11"))

import p11
from stepfun.kernel_template import build_prompt


class Messages:
    def apply_chat_template(self, messages, **_):
        self.value = messages
        return ""


def prepare(output):
    source = HERE / "tasks_v2_main.jsonl"
    snapshot = source.read_bytes()
    tasks = [json.loads(line) for line in snapshot.splitlines() if line.strip()]
    by_id = {task["id"]: task for task in tasks}
    names = {task["name"] for task in tasks}
    if len(tasks) != 84 or len(by_id) != 84 or len(names) != 84:
        raise ValueError("Expected 84 unique P49-main tasks and reference names")
    if any(task["flags"]["split"] != "validation" for task in tasks):
        raise ValueError("Expected validation tasks only")

    references = [
        p11.Task(task["id"], task["name"], task["file"], task["docstring"], task["lean_type"])
        for task in tasks
    ]
    blocked_names = p11.Corpus([], references).reference_names
    blocked_types = {task.original for task in references}
    reviews = {row["id"]: row["verdict"] for row in p11.read_jsonl(HERE / "review_verdicts.jsonl")}
    p50_ids = {task["id"] for task in p11.read_json(HERE.parent / "p50/out/tasks.json")}
    description_counts = Counter(p11.normalize_doc(task["docstring"]) for task in tasks)

    requests = []
    key = {}
    order = random.Random(0).sample(sorted(by_id), len(tasks))
    for sequence, task_id in enumerate(order, 1):
        task = by_id[task_id]
        description = task["docstring"]
        if blocked_names.search(description) or any(target in description for target in blocked_types):
            raise ValueError(f"Reference appears in request {sequence}")
        request_id = f"e1-{sequence:03}"
        collector = Messages()
        build_prompt(collector, {"docstring": description, "context": []})
        requests.append({"id": request_id, "messages": collector.value})
        key[request_id] = {
            "task_id": task_id,
            "module": task["module"],
            "p50": task_id in p50_ids,
            "review": reviews[task_id],
            "description_multiplicity": description_counts[p11.normalize_doc(description)],
        }

    p11.publish_json(output / "evaluator" / "key.json", {
        "input_sha256": hashlib.sha256(snapshot).hexdigest(),
        "variant": "empty",
        "requests": key,
    })
    p11.publish(output / "model" / "empty.jsonl",
                "".join(p11.json_text(row) + "\n" for row in requests))
    print(f"{len(requests)} blind empty-arm requests; evaluation key written separately")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    prepare(parser.parse_args().output)
