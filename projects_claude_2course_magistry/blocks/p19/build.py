"""Freeze the P11 inputs and the strong P15 profiles into a standalone Kaggle script."""
import ast
import json
import pprint

from round1 import HERE, load

P15 = HERE.parent / "p15"
PROFILE_NAMES = ("structural", "aesop", "exact_search")
KERNEL_ID = "[kaggle-user-3]/p21-equiv-r1"
CACHE_REVISION = "6231fbba670fa335efaf285c327cf518cda59e40"


def p15_payload():
    # Read the exact tactics shipped by P15 without importing or executing its kernel.
    source = (P15 / "kaggle/kernel_script.py").read_text(encoding="utf-8")
    main = ast.parse(source).body[-1]
    return json.loads(ast.literal_eval(main.body[0].value.args[0].args[0]))


def payload():
    batch, rows, prompts, answers, verdicts = load()
    if batch["physlib_commit"] != CACHE_REVISION:
        raise ValueError("Round-one revision differs from the P15 cache revision")

    p15 = p15_payload()
    profiles = {profile["name"]: profile for profile in p15["profiles"]}
    prelude = p15["prelude"]
    if prelude != (P15 / "prelude.lean").read_text(encoding="utf-8"):
        raise ValueError("The P15 kernel and its Lean prelude disagree")
    candidates = [
        {**row, "task_id": prompts[key]["task_id"], "arm": prompts[key]["arm"],
         "reused_from": answers[key].get("reused_from"),
         "p11_reference_ok": verdicts[key]["reference_ok"],
         "p11_equivalent": verdicts[key]["equivalent"]}
        for key, row in rows.items() if verdicts[key]["accepted"]
    ]
    return {"batch_id": batch["batch_id"], "physlib_commit": batch["physlib_commit"],
            "profiles": [profiles[name] for name in PROFILE_NAMES],
            "prelude": prelude, "rows": candidates}


def main():
    out = HERE / "kaggle"
    out.mkdir(exist_ok=True)
    metadata = json.loads((P15 / "kaggle/kernel-metadata.json").read_text(encoding="utf-8"))
    metadata.update(id=KERNEL_ID, title="p21-equiv-r1")
    (out / "kernel-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")

    runtime = (HERE / "runtime.py").read_text(encoding="utf-8")
    p15_runtime = (P15 / "equiv.py").read_text(encoding="utf-8")
    shared = {"source_opens", "run_profile", "write_json"}
    definitions = [ast.get_source_segment(p15_runtime, node) for node in ast.parse(p15_runtime).body
                   if isinstance(node, ast.FunctionDef) and node.name in shared]
    if len(definitions) != len(shared):
        raise ValueError("Missing shared P15 runtime functions")
    runtime += "\n\n" + "\n\n".join(definitions) + "\n"
    frozen = pprint.pformat(payload(), sort_dicts=False, width=100)
    script = runtime + f"\n\nif __name__ == '__main__':\n    data = {frozen}\n    kaggle_main(data)\n"
    (out / "kernel_script.py").write_text(script, encoding="utf-8")


if __name__ == "__main__":
    main()
