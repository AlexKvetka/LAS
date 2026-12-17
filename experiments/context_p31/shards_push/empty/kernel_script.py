"""Runtime of the generated StepFun translator."""

from importlib.util import find_spec
import gc
import json
from pathlib import Path
import re
import subprocess
import sys
from time import perf_counter


SYSTEM_PROMPT = "You are an expert in mathematics and Lean 4."
THEOREM_NAME = "my_favorite_theorem"
DECLARATION = re.compile(
    rf"(?m)^[ \t]*(?:(?:private|protected|noncomputable)\s+)*"
    rf"(?:theorem|lemma)\s+{THEOREM_NAME}(?:\.\{{[^{{}}\n]+\}})?(?![\w'.])"
)
FENCE = re.compile(r"(?m)^[ \t]*```[ \t]*$")
TOKEN = re.compile(
    r'--[^\n]*|/-|-/|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])\'|«[^»]*»'
    r"|:=|[^\W\d][\w']*|\S"
)
COMMENT_DELIMITER = re.compile(r"/-|-/")
CLOSE_FOR = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}


def top_level_tokens(code):
    stack = []
    offset = 0
    while match := TOKEN.search(code, offset):
        offset = match.end()
        token = match[0]
        if token == "/-":
            depth = 1
            while depth:
                delimiter = COMMENT_DELIMITER.search(code, offset)
                if delimiter is None:
                    raise ValueError("Unterminated Lean comment")
                depth += 1 if delimiter[0] == "/-" else -1
                offset = delimiter.end()
        elif token.startswith("--"):
            continue
        elif token in CLOSE_FOR:
            stack.append(CLOSE_FOR[token])
        elif token in CLOSE_FOR.values():
            if not stack or stack.pop() != token:
                raise ValueError("Unbalanced Lean delimiters")
            if not stack:
                yield match
        elif not stack:
            yield match
    if stack:
        raise ValueError("Unterminated Lean group")


def extract_type(raw, *, truncated=False):
    _, closed_thought, final = raw.rpartition("</think>")
    if "<think>" in final or (truncated and not closed_thought):
        return ""
    if "\n" not in final and "\\n" in final:
        final = final.replace("\\n", "\n").replace('\\"', '"')
    declarations = list(DECLARATION.finditer(final))
    if not declarations:
        return ""

    signature = final[declarations[-1].end():]
    fence = FENCE.search(signature)
    if fence:
        signature = signature[:fence.start()]
    binder_end = result_start = result_end = 0
    pending_lets = 0
    found_proof = False
    try:
        for match in top_level_tokens(signature):
            token = match[0]
            if not result_start:
                if token == ":":
                    result_start = match.end()
                elif token == ":=":
                    return ""
                else:
                    binder_end = match.end()
            elif token == ":=":
                # A top-level let in the result type has its own assignment.
                if not pending_lets:
                    found_proof = True
                    break
                pending_lets -= 1
                result_end = match.end()
            else:
                if token == "let":
                    pending_lets += 1
                result_end = match.end()
    except ValueError:
        return ""

    if not result_start or pending_lets or (truncated and not (found_proof or fence)):
        return ""
    conclusion = signature[result_start:result_end].strip()
    binders = signature[:binder_end].strip()
    if binders and conclusion:
        return f"∀ {binders}, {conclusion}"
    return conclusion


def build_prompt(tokenizer, prompt):
    problem = [f"Claim to formalize: {prompt['docstring']}"]
    if prompt["context"]:
        problem.append("Definitions and notation (already available in the environment):")
        for declaration in prompt["context"]:
            problem.append(f"- {declaration['name']} : {declaration['type']}")
            if declaration["docstring"]:
                problem.append(declaration["docstring"])
    if "previous_attempt" in prompt:
        problem.append(f"Previous attempt:\n{prompt['previous_attempt']}")
        problem.append("Lean diagnostics:\n" + "\n".join(prompt["lean_errors"]))
    user = (
        "Please autoformalize the following problem in Lean 4 with a header. "
        f"Use the following theorem names: {THEOREM_NAME}.\n\n"
        + "\n".join(problem)
        + "\n\nYour code should start with:\n```Lean4\nimport Physlib\n\n```\n"
    )
    messages = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": user},
    ]
    return tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True) + "<think>"


def write_row(stream, row):
    stream.write(json.dumps(row, ensure_ascii=False) + "\n")
    stream.flush()


def translation_groups(prompts):
    """Share first attempts across arms for identical round-one prompts."""
    groups = {}
    for row in prompts:
        if row["round"] == 1 and row["attempt"] == 1:
            key = row["task_id"], json.dumps(row["prompt"], sort_keys=True)
        else:
            key = row["id"]
        groups.setdefault(key, []).append(row)
    for group in groups.values():
        group.sort(key=lambda row: row["arm"] != "A")
    return list(groups.values())


def is_cuda(device):
    return isinstance(device, int) or str(device).split(":", 1)[0] == "cuda"


class DevicePlacementError(RuntimeError):
    pass


def check_device_map(device_map):
    for name, device in device_map.items():
        if not is_cuda(device):
            raise DevicePlacementError(
                f"StepFun placed {name or '<model>'} on {device}. "
                "CPU and disk offload are unsupported. The model must fit on the available GPUs."
            )


def load_model(meta):
    import torch

    if not torch.cuda.is_available():
        raise RuntimeError("Enable a GPU accelerator for the StepFun kernel")
    gpu_count = torch.cuda.device_count()
    allow_int8 = gpu_count == 1 and torch.cuda.get_device_properties(0).total_memory <= 16 * 2**30
    pip_status = 0
    # Install before Transformers checks whether bitsandbytes is available.
    if allow_int8 and find_spec("bitsandbytes") is None:
        pip_status = subprocess.run([sys.executable, "-m", "pip", "install", "bitsandbytes"]).returncode

    from transformers import AutoModelForCausalLM, AutoTokenizer, BitsAndBytesConfig

    # Leave 512 MiB per card for runtime allocations and give the CPU no budget.
    memory = {index: max(0, torch.cuda.mem_get_info(index)[0] - 512 * 2**20) for index in range(gpu_count)}
    meta["accelerators"] = [torch.cuda.get_device_name(index) for index in range(gpu_count)]
    meta["max_memory_per_gpu"] = memory

    model_id, revision = meta["model_id"], meta["model_revision"]
    load_options = {
        "revision": revision,
        "torch_dtype": torch.float16,
        "device_map": "auto",
        "max_memory": {**memory, "cpu": 0},
    }
    mode = "float16"
    print(f"StepFun loading {mode} on {gpu_count} GPU(s)", flush=True)
    started = perf_counter()
    try:
        model = AutoModelForCausalLM.from_pretrained(model_id, **load_options)
        check_device_map(model.hf_device_map)
    except DevicePlacementError as error:
        if not allow_int8:
            raise
        print(error, flush=True)
        model = None
    except torch.cuda.OutOfMemoryError as error:
        if not allow_int8:
            raise RuntimeError("StepFun FP16 does not fit on the available GPUs") from error
        print("StepFun FP16 ran out of GPU memory.", flush=True)
        model = None

    if model is None:
        if pip_status:
            raise RuntimeError("StepFun FP16 does not fit and pip could not install bitsandbytes for 8-bit loading")
        gc.collect()
        torch.cuda.empty_cache()
        mode = "int8"
        print(f"StepFun loading {mode} on {gpu_count} GPU(s)", flush=True)
        model = AutoModelForCausalLM.from_pretrained(
            model_id, **load_options,
            quantization_config=BitsAndBytesConfig(load_in_8bit=True, llm_int8_enable_fp32_cpu_offload=False),
        )
        check_device_map(model.hf_device_map)

    for tensors in (model.named_parameters(), model.named_buffers()):
        for name, tensor in tensors:
            if tensor.device.type != "cuda":
                raise RuntimeError(f"StepFun tensor {name} is on {tensor.device}. GPU-only loading is required.")

    tokenizer = AutoTokenizer.from_pretrained(model_id, revision=revision, padding_side="left")
    if tokenizer.pad_token_id is None:
        tokenizer.pad_token = tokenizer.eos_token
    meta["dtype"] = mode
    print(f"StepFun loaded {mode} on {gpu_count} GPU(s) in {perf_counter() - started:.2f} s", flush=True)
    return model.eval(), tokenizer


def generate_batch(model, tokenizer, rows, params):
    texts = [build_prompt(tokenizer, row["prompt"]) for row in rows]
    encoded = tokenizer(texts, return_tensors="pt", padding=True, add_special_tokens=False)
    input_lengths = encoded["attention_mask"].sum(dim=1).tolist()
    padded_length = encoded["input_ids"].shape[1]
    encoded = encoded.to(model.get_input_embeddings().weight.device)
    generated = model.generate(**encoded, pad_token_id=tokenizer.pad_token_id, **params)
    return input_lengths, generated[:, padded_length:].tolist()


def run(inputs, output=Path("/kaggle/working")):
    model, tokenizer = load_model(inputs["meta"])
    import torch
    from transformers import set_seed

    output.mkdir(parents=True, exist_ok=True)
    meta = inputs["meta"]
    params = meta["generation_params"]
    eos_ids = params.get("eos_token_id", model.generation_config.eos_token_id)
    eos_ids = {eos_ids} if isinstance(eos_ids, int) else set(eos_ids or ())
    meta["batch_seeds"] = []
    meta["actual_calls"] = 0
    meta_file = output / "meta.json"
    meta_file.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")

    groups = translation_groups(inputs["prompts"])
    total = len(groups)
    done = 0
    batch_size = 4
    started = perf_counter()
    with (
        (output / "answers.jsonl").open("w", encoding="utf-8") as answers,
        (output / "raw_outputs.jsonl").open("w", encoding="utf-8") as raw_outputs,
        torch.inference_mode(),
    ):
        while done < total:
            batch_groups = groups[done:done + batch_size]
            batch = [group[0] for group in batch_groups]
            seed = meta["seeds"][batch[0]["id"]]
            set_seed(seed)
            try:
                input_lengths, completions = generate_batch(model, tokenizer, batch, params)
            except torch.cuda.OutOfMemoryError as error:
                if len(batch) == 1:
                    raise RuntimeError(f"StepFun ran out of GPU memory for request {batch[0]['id']}") from error
                batch_size = len(batch) // 2
            else:
                for group, input_tokens, completion in zip(batch_groups, input_lengths, completions, strict=True):
                    eos = next((i for i, token in enumerate(completion) if token in eos_ids), None)
                    if eos is not None:
                        completion = completion[:eos + 1]
                    raw = tokenizer.decode(completion, skip_special_tokens=True)
                    output_tokens = len(completion)
                    lean_type = extract_type(raw, truncated=eos is None and output_tokens >= params["max_new_tokens"])
                    source = group[0]["id"]
                    for row in group:
                        ids = {"id": row["id"], "prompt_id": row["prompt_id"]}
                        if row["id"] != source:
                            ids["reused_from"] = source
                        write_row(raw_outputs, {**ids, "raw_output": raw})
                        write_row(answers, {**ids, "lean_type": lean_type,
                                            "input_tokens": input_tokens, "output_tokens": output_tokens})
                meta["batch_seeds"].append({"start": done, "size": len(batch), "seed": seed})
                meta["actual_calls"] += len(batch)
                meta_file.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
                done += len(batch)
                seconds_per_request = (perf_counter() - started) / done
                print(f"Готово {done}/{total} · {seconds_per_request:.2f} с/запрос · "
                      f"осталось ≈ {seconds_per_request * (total - done):.1f} с", flush=True)
                continue
            torch.cuda.empty_cache()


"""Runtime appended to the P11 template for each P31 shard."""

from collections import Counter


HOURS_8 = 8 * 3600


def longest_first(rows, tokenizer):
    def length(row):
        text = build_prompt(tokenizer, row["prompt"])
        return len(tokenizer(text, add_special_tokens=False)["input_ids"])

    # All four attempts share the same input. Use attempt 1 for the probe.
    probe = max((row for row in rows if row["attempt"] == 1), key=length)
    return [probe, *(row for row in rows if row is not probe)]


def run_shard(data, output=Path("/kaggle/working")):
    import torch
    from transformers import set_seed

    started = perf_counter()
    deadline = started + HOURS_8
    output.mkdir(parents=True, exist_ok=True)
    meta = dict(data["meta"])
    params = meta["generation_params"]
    counts = {"planned": len(data["prompts"]), "sent": 0, "received": 0, "discarded": 0}
    reasons = Counter()
    status = "error"
    try:
        with (output / "answers.jsonl").open("w", encoding="utf-8") as answers:
            model, tokenizer = load_model(meta)
            rows = longest_first([{**row, "prompt": data["contexts"][row["task_id"]]}
                                  for row in data["prompts"]], tokenizer)
            save_json(output / "meta.json", {**meta, "probe_id": rows[0]["id"],
                                            "request_ids": [row["id"] for row in rows]})
            eos = model.generation_config.eos_token_id
            eos_ids = {eos} if isinstance(eos, int) else set(eos or ())
            generation_started = perf_counter()
            print(f"Probe {rows[0]['id']}", flush=True)
            with torch.inference_mode():
                for row in rows:
                    remaining = deadline - perf_counter()
                    if remaining <= 0:
                        break
                    answer = {k: row[k] for k in ("id", "prompt_id")}
                    answer.update(lean_type="", input_tokens=None, output_tokens=None)
                    counts["sent"] += 1
                    try:
                        set_seed(meta["seeds"][row["id"]])
                        (input_tokens,), (tokens,) = generate_batch(
                            model, tokenizer, [row], {**params, "max_time": remaining})
                        counts["received"] += 1
                        eos_at = next((i for i, token in enumerate(tokens) if token in eos_ids), None)
                        if eos_at is not None:
                            tokens = tokens[:eos_at + 1]
                        raw = tokenizer.decode(tokens, skip_special_tokens=True)
                        timed_out = eos_at is None and perf_counter() >= deadline
                        truncated = timed_out or (eos_at is None and len(tokens) >= params["max_new_tokens"])
                        lean_type = extract_type(raw, truncated=truncated)
                        answer.update(lean_type=lean_type, input_tokens=input_tokens,
                                      output_tokens=len(tokens))
                        if not lean_type:
                            answer["reason"] = ("deadline" if timed_out else
                                                "token_limit" if truncated else "no_lean_type")
                    except Exception as exc:
                        reason = "gpu_oom" if isinstance(exc, torch.cuda.OutOfMemoryError) else "request_error"
                        counts["discarded"] += 1
                        reasons[reason] += 1
                        write_row(answers, {**answer, "reason": reason})
                        raise
                    if reason := answer.get("reason"):
                        reasons[reason] += 1
                    write_row(answers, answer)
                    done = counts["sent"]
                    print(f"{done}/{len(rows)} · {(perf_counter() - generation_started) / done:.2f} с/запрос · "
                          f"получено {counts['received']} · отброшено {counts['discarded']} · причины {dict(reasons)}",
                          flush=True)
        status = "complete" if counts["sent"] == counts["planned"] else "deadline"
    finally:
        save_json(output / "run_summary.json", {**counts, "unsent": counts["planned"] - counts["sent"],
                                                "status": status, "reasons": dict(reasons)})

PREFILL_CHUNK = 1024

def generate_batch(model, tokenizer, rows, params):
    """Как в шаблоне P11, но длинная подсказка прогоняется кусками: на T4 внимание иначе строит матрицу n x n."""
    import torch
    from transformers import DynamicCache

    if len(rows) != 1:
        raise ValueError("Chunked prefill expects one request at a time")
    text = build_prompt(tokenizer, rows[0]["prompt"])
    ids = tokenizer(text, return_tensors="pt", add_special_tokens=False)["input_ids"]
    ids = ids.to(model.get_input_embeddings().weight.device)
    length, cache = ids.shape[1], DynamicCache()
    for start in range(0, length - 1, PREFILL_CHUNK):
        model(input_ids=ids[:, start:min(start + PREFILL_CHUNK, length - 1)], past_key_values=cache,
              use_cache=True, logits_to_keep=1)
    # новые transformers запрещают передавать свой кэш вместе с cache_implementation из конфига модели
    model.generation_config.cache_implementation = None
    # тот же параметр приходит и в params (build.py): кэш мы передаём сами, это тот же DynamicCache
    params = {key: value for key, value in params.items() if key != "cache_implementation"}
    generated = model.generate(input_ids=ids, attention_mask=torch.ones_like(ids), past_key_values=cache,
                               pad_token_id=tokenizer.pad_token_id, **params)
    return [length], generated[:, length:].tolist()

def save_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


P31_INPUTS = json.loads('{"prompts":[{"arm":"empty","attempt":1,"id":"p31-d04-empty-a1","prompt_id":"6f5016632252e7c18784ff1f963f93b9381ae5ccd84edc5f9b922f2e2ebba9e4","round":1,"task_id":"d04"},{"arm":"empty","attempt":1,"id":"p31-d01-empty-a1","prompt_id":"c0c1a190ede3cc02909023a46dd2370a19274262737a665ec04efd7c7994421a","round":1,"task_id":"d01"},{"arm":"empty","attempt":1,"id":"p31-d09-empty-a1","prompt_id":"49af8e6aa88bcdd7deef2d29a919f85f2af5cdd63ea20e48a03af0e6bccd40dd","round":1,"task_id":"d09"},{"arm":"empty","attempt":1,"id":"p31-d08-empty-a1","prompt_id":"3031bb7e82ddf68cec88da89edf8f9f67100fab4110951d3ea8d359689f3cf7a","round":1,"task_id":"d08"},{"arm":"empty","attempt":1,"id":"p31-d17-empty-a1","prompt_id":"ffd532493c7735d3dc1197207b2f2611dd3e67a069799a72714218dd0e938609","round":1,"task_id":"d17"},{"arm":"empty","attempt":1,"id":"p31-d03-empty-a1","prompt_id":"8f68d72f74ecc8e59bc45a0e0e66a6ce30196cecd721b0ad7041104c570a93cc","round":1,"task_id":"d03"},{"arm":"empty","attempt":1,"id":"p31-d12-empty-a1","prompt_id":"4805e8e0f646e71811030549a6ccf39098149cbe631890c77138436e6160ae93","round":1,"task_id":"d12"},{"arm":"empty","attempt":1,"id":"p31-d02-empty-a1","prompt_id":"e702c5d294fdc6ebe8891590e792cc69281325e4d4f604605b120b367b08dc07","round":1,"task_id":"d02"},{"arm":"empty","attempt":1,"id":"p31-d11-empty-a1","prompt_id":"537315f7e322947e0a9e2fc8e36146af2dbaf18ce5d8c064842794e046c7d412","round":1,"task_id":"d11"},{"arm":"empty","attempt":1,"id":"p31-d18-empty-a1","prompt_id":"344227e8e7f1c102106efbdbf841cc1e7ab29b537f3d93f0f5527f74c46f4e73","round":1,"task_id":"d18"},{"arm":"empty","attempt":1,"id":"p31-d13-empty-a1","prompt_id":"f1a592344e989d56f75c0d499a221cffd873d4d5e5661c52b6aba375810e534b","round":1,"task_id":"d13"},{"arm":"empty","attempt":1,"id":"p31-d07-empty-a1","prompt_id":"99b3897cee7d8d521827f103a24b25611fb28712b68e04d1967b30002145dd3f","round":1,"task_id":"d07"},{"arm":"empty","attempt":1,"id":"p31-d19-empty-a1","prompt_id":"ac1b84066b2e760bdc7064f0e2fe0cbd1778a19b846b39e7f7cbcc860402d3b9","round":1,"task_id":"d19"},{"arm":"empty","attempt":1,"id":"p31-d16-empty-a1","prompt_id":"ec34f091bb28aeff11fb064a6a0faee9cab9ad4b793bd276869d383550633b7e","round":1,"task_id":"d16"},{"arm":"empty","attempt":1,"id":"p31-d14-empty-a1","prompt_id":"8b3ca2fdaf921b04773d276e98f8f857c4c464fffb59c87b04885f4d9e053c79","round":1,"task_id":"d14"},{"arm":"empty","attempt":1,"id":"p31-d10-empty-a1","prompt_id":"3942dde31692f81af8632ed18932eca2f754c0c05b3dd33db9f413ccc9ee8396","round":1,"task_id":"d10"},{"arm":"empty","attempt":1,"id":"p31-d05-empty-a1","prompt_id":"952ed893fb8953033c3081ac10fcb90994179555044adb18d88edb4863d75373","round":1,"task_id":"d05"},{"arm":"empty","attempt":1,"id":"p31-d15-empty-a1","prompt_id":"e79d3492d140bddc7a9343478a396001204eeda09509502cb0dfc0ac8ed3d0a6","round":1,"task_id":"d15"},{"arm":"empty","attempt":1,"id":"p31-d06-empty-a1","prompt_id":"3795d3c20e640b0fcadc0ecc6f520483211df423301648a8aae216c87792ef72","round":1,"task_id":"d06"},{"arm":"empty","attempt":1,"id":"p31-d20-empty-a1","prompt_id":"804480245aeda5bfb1071183279b4f31291673b29e99bf8b35085be33d941e97","round":1,"task_id":"d20"},{"arm":"empty","attempt":2,"id":"p31-d18-empty-a2","prompt_id":"35e5dc1d7e8244729fcba860e1a218e5f58fd32f8c42190cbdfd842e8b26ce35","round":1,"task_id":"d18"},{"arm":"empty","attempt":2,"id":"p31-d14-empty-a2","prompt_id":"5934be41b7a176e54bce86be0e5c34011906d47241eba15efd9839705fd55196","round":1,"task_id":"d14"},{"arm":"empty","attempt":2,"id":"p31-d08-empty-a2","prompt_id":"c7639535a63753837e66590bb931eff09b8383f52f10390b9a87acb3ab98de17","round":1,"task_id":"d08"},{"arm":"empty","attempt":2,"id":"p31-d15-empty-a2","prompt_id":"1a0335c2653f43948726b5a90126eaa8de59b64e0d0ac9b7504c74d34e76854a","round":1,"task_id":"d15"},{"arm":"empty","attempt":2,"id":"p31-d09-empty-a2","prompt_id":"2418861416e75187754cff16b98f99fd9c203e03968719bbade431148e321b7b","round":1,"task_id":"d09"},{"arm":"empty","attempt":2,"id":"p31-d13-empty-a2","prompt_id":"0ed593cb9d84fd251fa322aa58c08be5d5101ff2dfad7f76a01da973618f6bc4","round":1,"task_id":"d13"},{"arm":"empty","attempt":2,"id":"p31-d19-empty-a2","prompt_id":"ce500199d175d23d5de69d21410f3080a91ce2b232ad9bcd3b21ff9675d6e160","round":1,"task_id":"d19"},{"arm":"empty","attempt":2,"id":"p31-d01-empty-a2","prompt_id":"93fe417d52d58be2d4b381b7e50846e1942741e38eb3f8bcafb130c09a391f24","round":1,"task_id":"d01"},{"arm":"empty","attempt":2,"id":"p31-d03-empty-a2","prompt_id":"9c29f27e2fb38b0436c47102ee02bbcf4aebb8593aacc7480fb96f3d32066e53","round":1,"task_id":"d03"},{"arm":"empty","attempt":2,"id":"p31-d07-empty-a2","prompt_id":"75d2e5626d32ff241bf4a9844ef6bcd4177a8425a36f723866d73256673db287","round":1,"task_id":"d07"},{"arm":"empty","attempt":2,"id":"p31-d06-empty-a2","prompt_id":"c9b71a10357e1a2f3f16aacee7049ebdb255ca32928db99536649c80a4b5dd8a","round":1,"task_id":"d06"},{"arm":"empty","attempt":2,"id":"p31-d05-empty-a2","prompt_id":"75c05f85918d82af87af77df8226307ff95830a5136d6033ef81241222203f4f","round":1,"task_id":"d05"},{"arm":"empty","attempt":2,"id":"p31-d12-empty-a2","prompt_id":"9b3bb08697b1ca7065d6864eb6b36659386be7f87d761a8d6d20702e406a7512","round":1,"task_id":"d12"},{"arm":"empty","attempt":2,"id":"p31-d02-empty-a2","prompt_id":"ddab14875d754ee88f6bb7a626eae9359568694ef0cdc650385664163f4005a3","round":1,"task_id":"d02"},{"arm":"empty","attempt":2,"id":"p31-d20-empty-a2","prompt_id":"e3f3590e2049cdebbaf6a7466dd83cf3aad804a1167ea1ba58b516cb5f99c7c3","round":1,"task_id":"d20"},{"arm":"empty","attempt":2,"id":"p31-d17-empty-a2","prompt_id":"202debbf3fd5a8e917eb026aca8ea47fec4c8f777ea0ee0a0f976d146517c4c5","round":1,"task_id":"d17"},{"arm":"empty","attempt":2,"id":"p31-d16-empty-a2","prompt_id":"389dc19e26a313fb2234203ba3fcfb34d790a9478a37c4046035432005a4237b","round":1,"task_id":"d16"},{"arm":"empty","attempt":2,"id":"p31-d11-empty-a2","prompt_id":"7407bd05d6c3dc27caa4003169d5941bb0cdb2b98bfe78a0b73dc2559870cdb1","round":1,"task_id":"d11"},{"arm":"empty","attempt":2,"id":"p31-d04-empty-a2","prompt_id":"556232511826adb9d9b830932d6bf65a0659ad7daccdbb94547decae4ba627c3","round":1,"task_id":"d04"},{"arm":"empty","attempt":2,"id":"p31-d10-empty-a2","prompt_id":"0d328ed229b0b2eac6e6fcc149657771a420cc8fce49ed8a98a549b591d43124","round":1,"task_id":"d10"},{"arm":"empty","attempt":3,"id":"p31-d12-empty-a3","prompt_id":"ee7858179b9272a56cfb01bef67a4dc138326c06bb1b41ac56b0c836f9f85794","round":1,"task_id":"d12"},{"arm":"empty","attempt":3,"id":"p31-d09-empty-a3","prompt_id":"6d1a4d4c5f48b8860c25ffdf5afe257d78735ab03996c44d7f0f4a162c183d22","round":1,"task_id":"d09"},{"arm":"empty","attempt":3,"id":"p31-d02-empty-a3","prompt_id":"820798b91bf998be3ff04c73da20f9276190c8bfd522d08c43e993884ab253a8","round":1,"task_id":"d02"},{"arm":"empty","attempt":3,"id":"p31-d15-empty-a3","prompt_id":"7b8c522bea8d0d8d0e25c7979eabbd2da64981f158381687e3a8306d933fdadd","round":1,"task_id":"d15"},{"arm":"empty","attempt":3,"id":"p31-d04-empty-a3","prompt_id":"afb90750dfce56c7d6aa76a398b6793807e08c61f333b540a00198ba2773a964","round":1,"task_id":"d04"},{"arm":"empty","attempt":3,"id":"p31-d17-empty-a3","prompt_id":"a9c04cbff49927458a48045ae62693b2ab58024b3225af6faf0e0282d9ef6b6f","round":1,"task_id":"d17"},{"arm":"empty","attempt":3,"id":"p31-d07-empty-a3","prompt_id":"8552007290eac3f503cfc0b0baf5fe374ad8c15bc0651fbb0ec7d6917c10bf79","round":1,"task_id":"d07"},{"arm":"empty","attempt":3,"id":"p31-d18-empty-a3","prompt_id":"ea22126bbfb17ffe86e3aa2f7ce180b5dfc7a6d975cc290c7cb3db01ad8724d6","round":1,"task_id":"d18"},{"arm":"empty","attempt":3,"id":"p31-d19-empty-a3","prompt_id":"f06651cab2f1c5065c50ffa3922e117416551c80519947ed7ffab8ef76892d56","round":1,"task_id":"d19"},{"arm":"empty","attempt":3,"id":"p31-d05-empty-a3","prompt_id":"13f576e1a4fbefe4f98ac756d9116625e0bd5d93e8c523eb4515002b6306c11e","round":1,"task_id":"d05"},{"arm":"empty","attempt":3,"id":"p31-d10-empty-a3","prompt_id":"c65a0338be0dc7d55774820fbac72567982744ee1f142021169bc67f2df12661","round":1,"task_id":"d10"},{"arm":"empty","attempt":3,"id":"p31-d06-empty-a3","prompt_id":"719908addba717d7d99a9ae1f97b4357274265803ea06090bfd963f25a5c0414","round":1,"task_id":"d06"},{"arm":"empty","attempt":3,"id":"p31-d16-empty-a3","prompt_id":"2856c6ffc650c084ea05c4ebe4a6c66cbc12180708aab7d549a7cc82b2f47185","round":1,"task_id":"d16"},{"arm":"empty","attempt":3,"id":"p31-d20-empty-a3","prompt_id":"8575a7cb9d308a22062c2aa898ae9314b77de1b3853ef89f98ff400c7226c123","round":1,"task_id":"d20"},{"arm":"empty","attempt":3,"id":"p31-d01-empty-a3","prompt_id":"f1162ebbcd27962640e55e0d62efb8a86c5489adc60ddbbddb8459a931130012","round":1,"task_id":"d01"},{"arm":"empty","attempt":3,"id":"p31-d14-empty-a3","prompt_id":"4d87224a53a9fc05983dfe78e5d51c7292929ed838eb89e3d955a03dfe9e72bf","round":1,"task_id":"d14"},{"arm":"empty","attempt":3,"id":"p31-d13-empty-a3","prompt_id":"2b476862364c917f80bb2597222d72e1013c13e94aa1ea2e2017bd9e412a233e","round":1,"task_id":"d13"},{"arm":"empty","attempt":3,"id":"p31-d08-empty-a3","prompt_id":"08ad076c6319b16806fedb76653709ec906e97df363df67cd8a4220ecb5b1a9c","round":1,"task_id":"d08"},{"arm":"empty","attempt":3,"id":"p31-d11-empty-a3","prompt_id":"daa19feedf8e7040aec3d4af354b05663fa0b3c9c97863c92e8c692b45d61bf8","round":1,"task_id":"d11"},{"arm":"empty","attempt":3,"id":"p31-d03-empty-a3","prompt_id":"638f996410507d0e2d26342170c4714e56bc96b0ace92951ef6676bda05644ec","round":1,"task_id":"d03"},{"arm":"empty","attempt":4,"id":"p31-d04-empty-a4","prompt_id":"2073a5b2b852d274537272a0c98ab0677acb769172fbdbdee05bbeeac587ee23","round":1,"task_id":"d04"},{"arm":"empty","attempt":4,"id":"p31-d13-empty-a4","prompt_id":"8e51fd4332721fc4333f31657761878d5bf718a0c5c8b3b0fb3cdc205ed1c657","round":1,"task_id":"d13"},{"arm":"empty","attempt":4,"id":"p31-d09-empty-a4","prompt_id":"8fcb3238b2e3574d657631351222f0a0d5143724122d6ba713b31e39af7b3170","round":1,"task_id":"d09"},{"arm":"empty","attempt":4,"id":"p31-d15-empty-a4","prompt_id":"62c11c7dba1336831a6b1a5d8a7bbfa15572fb3bd8779874d3700e94b9d414ab","round":1,"task_id":"d15"},{"arm":"empty","attempt":4,"id":"p31-d12-empty-a4","prompt_id":"0e5fdfe539d8857a3423c848aa41e521dec79e12d90fd9378861cf25b821da38","round":1,"task_id":"d12"},{"arm":"empty","attempt":4,"id":"p31-d03-empty-a4","prompt_id":"c141b21dcdae8ba14070472822a278468298ec4a692ee6d794271c314a5b26b3","round":1,"task_id":"d03"},{"arm":"empty","attempt":4,"id":"p31-d06-empty-a4","prompt_id":"e5b2a9fc0e0101139650d0383478063c7a382dffa20a8f3ea4c3c496b1ad77ba","round":1,"task_id":"d06"},{"arm":"empty","attempt":4,"id":"p31-d14-empty-a4","prompt_id":"4c425407776139e44a060c91bf0ec68eb18c15957c671be49ac7df005c163c7b","round":1,"task_id":"d14"},{"arm":"empty","attempt":4,"id":"p31-d20-empty-a4","prompt_id":"791c436116c8fbc9a0ca3556fb209e74a9936c2b443af4a2fbce0a89b8f59f61","round":1,"task_id":"d20"},{"arm":"empty","attempt":4,"id":"p31-d11-empty-a4","prompt_id":"b3cb4b0427cfbb23be618f465aa62d399e6acf1c63fd48cf698e06cbe35212c5","round":1,"task_id":"d11"},{"arm":"empty","attempt":4,"id":"p31-d05-empty-a4","prompt_id":"5a4a5b5ab6c939e124e1531278f279c2226e09cc55a8341e31c976fda20fc75c","round":1,"task_id":"d05"},{"arm":"empty","attempt":4,"id":"p31-d02-empty-a4","prompt_id":"ad606c06045d9a35f7758df20a8c333fd84c9ab27c77fbf836aec52450bc6b73","round":1,"task_id":"d02"},{"arm":"empty","attempt":4,"id":"p31-d17-empty-a4","prompt_id":"99238ba1758441a05bc102684152f975e19ca5f7acd8539121b4024de2d2aa00","round":1,"task_id":"d17"},{"arm":"empty","attempt":4,"id":"p31-d10-empty-a4","prompt_id":"7a7fe161c614341c31201c6e68fc87be338ee0c20897f83f760bc80564e32ee8","round":1,"task_id":"d10"},{"arm":"empty","attempt":4,"id":"p31-d19-empty-a4","prompt_id":"d92c00c7e9fc1fc177ee8c3771baac509bcd1d560032f81cf4dc80205117504a","round":1,"task_id":"d19"},{"arm":"empty","attempt":4,"id":"p31-d18-empty-a4","prompt_id":"e82a98671edcdb9c5372651ec6230e05827a0882a7bd2baf96b323c20df46a09","round":1,"task_id":"d18"},{"arm":"empty","attempt":4,"id":"p31-d07-empty-a4","prompt_id":"44a2644d0b3b211777e8aefc31d89152b37bdfc525b97df796cc43c37ec3783d","round":1,"task_id":"d07"},{"arm":"empty","attempt":4,"id":"p31-d16-empty-a4","prompt_id":"25d3d601836d52acc004c732c3cd58783f7b92bc0ad2ed6b20591cda5d85265b","round":1,"task_id":"d16"},{"arm":"empty","attempt":4,"id":"p31-d08-empty-a4","prompt_id":"e6733902c00c02fb67fb5222b824314fe0ec585519688428849c21f1fff8b354","round":1,"task_id":"d08"},{"arm":"empty","attempt":4,"id":"p31-d01-empty-a4","prompt_id":"091b02790000774d7da0e6d9518965e286c5dc989383d46c481e8e7cc144c58a","round":1,"task_id":"d01"}],"meta":{"model_id":"stepfun-ai/StepFun-Formalizer-7B","model_revision":"fb0dc612761fecd64ebbc489c2a3417e9ea01968","dtype":"float16","base_seed":42,"seeds":{"p31-d04-empty-a1":2107355549,"p31-d01-empty-a1":784965497,"p31-d09-empty-a1":529788028,"p31-d08-empty-a1":1004013771,"p31-d17-empty-a1":2857700321,"p31-d03-empty-a1":2262089819,"p31-d12-empty-a1":1088700187,"p31-d02-empty-a1":3220354503,"p31-d11-empty-a1":1908843707,"p31-d18-empty-a1":564616626,"p31-d13-empty-a1":43759242,"p31-d07-empty-a1":869533688,"p31-d19-empty-a1":3307484334,"p31-d16-empty-a1":3556402278,"p31-d14-empty-a1":3100704720,"p31-d10-empty-a1":2552780221,"p31-d05-empty-a1":1486477147,"p31-d15-empty-a1":2325028708,"p31-d06-empty-a1":4075942523,"p31-d20-empty-a1":3205227152,"p31-d18-empty-a2":564616627,"p31-d14-empty-a2":3100704721,"p31-d08-empty-a2":1004013772,"p31-d15-empty-a2":2325028709,"p31-d09-empty-a2":529788029,"p31-d13-empty-a2":43759243,"p31-d19-empty-a2":3307484335,"p31-d01-empty-a2":784965498,"p31-d03-empty-a2":2262089820,"p31-d07-empty-a2":869533689,"p31-d06-empty-a2":4075942524,"p31-d05-empty-a2":1486477148,"p31-d12-empty-a2":1088700188,"p31-d02-empty-a2":3220354504,"p31-d20-empty-a2":3205227153,"p31-d17-empty-a2":2857700322,"p31-d16-empty-a2":3556402279,"p31-d11-empty-a2":1908843708,"p31-d04-empty-a2":2107355550,"p31-d10-empty-a2":2552780222,"p31-d12-empty-a3":1088700189,"p31-d09-empty-a3":529788030,"p31-d02-empty-a3":3220354505,"p31-d15-empty-a3":2325028710,"p31-d04-empty-a3":2107355551,"p31-d17-empty-a3":2857700323,"p31-d07-empty-a3":869533690,"p31-d18-empty-a3":564616628,"p31-d19-empty-a3":3307484336,"p31-d05-empty-a3":1486477149,"p31-d10-empty-a3":2552780223,"p31-d06-empty-a3":4075942525,"p31-d16-empty-a3":3556402280,"p31-d20-empty-a3":3205227154,"p31-d01-empty-a3":784965499,"p31-d14-empty-a3":3100704722,"p31-d13-empty-a3":43759244,"p31-d08-empty-a3":1004013773,"p31-d11-empty-a3":1908843709,"p31-d03-empty-a3":2262089821,"p31-d04-empty-a4":2107355552,"p31-d13-empty-a4":43759245,"p31-d09-empty-a4":529788031,"p31-d15-empty-a4":2325028711,"p31-d12-empty-a4":1088700190,"p31-d03-empty-a4":2262089822,"p31-d06-empty-a4":4075942526,"p31-d14-empty-a4":3100704723,"p31-d20-empty-a4":3205227155,"p31-d11-empty-a4":1908843710,"p31-d05-empty-a4":1486477150,"p31-d02-empty-a4":3220354506,"p31-d17-empty-a4":2857700324,"p31-d10-empty-a4":2552780224,"p31-d19-empty-a4":3307484337,"p31-d18-empty-a4":564616629,"p31-d07-empty-a4":869533691,"p31-d16-empty-a4":3556402281,"p31-d08-empty-a4":1004013774,"p31-d01-empty-a4":784965500},"generation_params":{"do_sample":true,"temperature":0.6,"top_p":0.95,"top_k":0,"max_new_tokens":6144},"variant":"empty"},"contexts":{"d04":{"context":[],"docstring":"On `Fin n` the Levi-Civita symbol is the product over pairs `i < j` of the sign of\\n`g j - g i`. Unlike the determinant defining `leviCivitaSymbol`, this product is cheap to\\nevaluate, e.g. by `decide`."},"d01":{"context":[],"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i \\u2260 j` carry the same value, the symbol is zero."},"d09":{"context":[],"docstring":"The chiral indices of the representation `E = (1,1)_{1}` are less then\\nor equal to `3`."},"d08":{"context":[],"docstring":"The complex adjoint representation of `SU(n)` is irreducible for `2 \\u2264 n`."},"d17":{"context":[],"docstring":"Every `SL(2,\\u2102)`-invariant pairing of left-handed with dual-left-handed Weyl fermions is a\\nmultiple of `LeftHandedWeyl.contr`."},"d03":{"context":[],"docstring":"The Poisson bracket is homogeneous of degree one in its second argument."},"d12":{"context":[],"docstring":"The derivative of the functional `k \\u21a6 k \\u2b1d\\u1d65 x` with respect to `k\\u1d62` is `x\\u2071`."},"d02":{"context":[],"docstring":"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = \\u221e` (smooth) and `n = \\u03c9` (analytic)."},"d11":{"context":[],"docstring":"The sum over every charge in any species to some power `m` is invariant under the group\\naction."},"d18":{"context":[],"docstring":"The Clifford algebra of `diracForm` has dimension `2 ^ 4 = 16` over `\\u211d`, one dimension for each\\nsubset of its four generators."},"d13":{"context":[],"docstring":"For a vector in the causal future of the origin, the Euclidean norm of the spatial part is at\\nmost the time component."},"d07":{"context":[],"docstring":"In an orthonormal frame, the inner product is the sum of component products."},"d19":{"context":[],"docstring":"Equality in the reverse triangle inequality holds if and only if equality holds in the\\nreverse Cauchy-Schwarz inequality."},"d16":{"context":[],"docstring":"The components of the complex Levi-Civita tensor as the product over pairs `i < j` of the\\nsign of `b j - b i`, from `[reference hidden]`. Unlike the determinant appearing\\nin `leviCivita_eq_ofGaussianInt`, these components are cheap to evaluate, e.g. by `decide`."},"d14":{"context":[],"docstring":"The multiplication operator corresponding to a function of temperate growth\\ncontains all Schwartz maps in its domain."},"d10":{"context":[],"docstring":"Swapping the elements oddShiftFst j and oddShiftSnd j is equivalent to adding a vector\\nbasisAsCharges j."},"d05":{"context":[],"docstring":"Rescaling a unit by the ratio to a target unit produces that target."},"d15":{"context":[],"docstring":"Every `SL(2,\\u2102)`-invariant pairing of dual-right-handed with right-handed Weyl fermions is a\\nmultiple of `DualRightHandedWeyl.contr`."},"d06":{"context":[],"docstring":"The difference of two diagonal entries lies in the adjoint orbit of the sum of the two\\nelements supported at the corresponding off-diagonal entries."},"d20":{"context":[],"docstring":"At every real Lorentz color, the bases at the color and its dual are dual bases, with\\nlabels matched by the identity."}}}')

if __name__ == '__main__':
    run_shard(P31_INPUTS)
