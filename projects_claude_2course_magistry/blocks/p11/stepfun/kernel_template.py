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
