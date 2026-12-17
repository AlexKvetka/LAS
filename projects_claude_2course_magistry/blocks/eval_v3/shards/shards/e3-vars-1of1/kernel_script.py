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


def header_lines(prompt):
    if "header" not in prompt:
        return []
    return [
        "Namespace and open commands in the target file:",
        *prompt["header"],
        "Use fully qualified names for definitions and theorems.",
    ]


def build_prompt(tokenizer, prompt):
    problem = [f"Claim to formalize: {prompt['docstring']}"]
    problem.extend(header_lines(prompt))
    if prompt.get("variables"):
        problem.extend(["Variable and instance declarations:", *prompt["variables"]])
    if prompt["context"]:
        problem.append("Definitions and notation (already available in the environment):")
        for declaration in prompt["context"]:
            problem.append(f"- {declaration['name']} : {declaration['type']}")
            if declaration["docstring"]:
                problem.append(declaration["docstring"])
            if "body" in declaration:
                problem.append(f"Source definition:\n{declaration['body']}")
            if "usage" in declaration:
                problem.append(f"Example theorem:\n{declaration['usage']}")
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






"""Runtime appended to the P11 template for each P31 shard."""

from collections import Counter


HOURS_8 = 8 * 3600





PREFILL_CHUNK = 1024


def save_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)

"""Appended to the frozen P45 StepFun runtime by build.py."""

from collections import Counter
from copy import deepcopy
from inspect import signature

PREFILL_CHUNK = 1024
HOURS_8 = 8 * 3600


def seeded_sampler(params, seeds):
    import torch
    from transformers import TemperatureLogitsWarper, TopKLogitsWarper, TopPLogitsWarper

    warpers = []
    for key, default, disabled, warper in (
        ("temperature", 1.0, 1.0, TemperatureLogitsWarper),
        ("top_k", 0, 0, TopKLogitsWarper),
        ("top_p", 1.0, 1.0, TopPLogitsWarper),
    ):
        value = params.pop(key, default)
        if value != disabled:
            warpers.append(warper(value))
    # Give each row its original seed even when other rows finish or move after OOM.
    generators = []

    def sample(input_ids, scores):
        if not generators:
            generators.extend(torch.Generator(device=scores.device).manual_seed(seed) for seed in seeds)
        for warper in warpers:
            scores = warper(input_ids, scores)
        probabilities = scores.softmax(dim=-1)
        choices = torch.stack([torch.multinomial(row, 1, generator=generator)
                               for row, generator in zip(probabilities, generators)])
        return torch.full_like(scores, -torch.inf).scatter_(1, choices, 0)

    return sample


def generate_batch(model, tokenizer, rows, params, seeds=()):
    import torch
    from transformers import DynamicCache

    params = dict(params)
    if len(rows) > 1 and params.get("do_sample"):
        if len(seeds) != len(rows):
            raise ValueError("Batched sampling needs one seed per request")
        params["logits_processor"] = [seeded_sampler(params, seeds)]
        params["do_sample"] = False
    tokenizer.padding_side = "left"
    texts = [build_prompt(tokenizer, row["prompt"]) for row in rows]
    encoded = tokenizer(texts, return_tensors="pt", padding=True, add_special_tokens=False)
    device = model.get_input_embeddings().weight.device
    ids = encoded["input_ids"].to(device)
    mask = encoded["attention_mask"].to(device)
    lengths = mask.sum(dim=1).tolist()
    width = ids.shape[1]
    if width > 1:
        positions = (mask.cumsum(dim=1) - 1).clamp_min_(0)
        slots = torch.arange(width, device=device)
        cache = DynamicCache()
        forward = signature(model.forward).parameters
        logit_limit = {key: 1 for key in ("logits_to_keep", "num_logits_to_keep") if key in forward}
        for start in range(0, width - 1, PREFILL_CHUNK):
            end = min(start + PREFILL_CHUNK, width - 1)
            cache = model(input_ids=ids[:, start:end], attention_mask=mask[:, :end],
                          position_ids=positions[:, start:end], cache_position=slots[start:end],
                          past_key_values=cache, use_cache=True, **logit_limit).past_key_values
        params.pop("cache_implementation", None)
        config = deepcopy(model.generation_config)
        config.cache_implementation = None
        params.update(past_key_values=cache, generation_config=config)
    generated = model.generate(input_ids=ids, attention_mask=mask,
                               pad_token_id=tokenizer.pad_token_id, **params)
    return lengths, generated[:, width:].tolist()


def answer_for(row, length, tokens, eos_ids, tokenizer, params, expired):
    eos_at = next((i for i, token in enumerate(tokens) if token in eos_ids), None)
    if eos_at is not None:
        tokens = tokens[:eos_at + 1]
    timed_out = eos_at is None and expired
    truncated = timed_out or (eos_at is None and len(tokens) >= params["max_new_tokens"])
    lean_type = extract_type(tokenizer.decode(tokens, skip_special_tokens=True), truncated=truncated)
    answer = dict(id=row["id"], prompt_id=row["prompt_id"], lean_type=lean_type,
                  input_tokens=length, output_tokens=len(tokens))
    if not lean_type:
        answer["reason"] = ("deadline" if timed_out else "token_limit" if truncated else "no_lean_type")
    return answer


def execute(rows, meta, model, tokenizer, batch, deadline, emit,
            *, generate=generate_batch, clock=None):
    import gc
    import torch
    from transformers import set_seed

    clock = clock or perf_counter
    params = meta["generation_params"]
    eos = params.get("eos_token_id", model.generation_config.eos_token_id)
    eos_ids = {eos} if isinstance(eos, int) else set(eos or ())
    counts = dict(planned=len(rows), sent=0, received=0, discarded=0,
                  calls=0, oom=0, max_batch=0, output_tokens=0)
    reasons = Counter()
    started = clock()
    while counts["sent"] < len(rows) and (remaining := deadline - clock()) > 0:
        offset = counts["sent"]
        group = rows[offset:offset + batch]
        seeds = [meta["seeds"][row["id"]] for row in group]
        set_seed(seeds[0])
        counts["calls"] += 1
        try:
            lengths, tokens = generate(model, tokenizer, group, {**params, "max_time": remaining}, seeds)
        except torch.cuda.OutOfMemoryError:
            counts["oom"] += 1
        else:
            expired = clock() >= deadline
            for row, length, output in zip(group, lengths, tokens, strict=True):
                answer = answer_for(row, length, output, eos_ids, tokenizer, params, expired)
                emit(answer)
                counts["output_tokens"] += answer["output_tokens"]
                if reason := answer.get("reason"):
                    reasons[reason] += 1
            counts["received"] += len(group)
            counts["max_batch"] = max(counts["max_batch"], len(group))
            group = []
        if group:
            # Leave the exception handler before freeing the failed call's cache.
            gc.collect()
            torch.cuda.empty_cache()
            if len(group) > 1:
                batch = len(group) // 2
                print(f"OOM: batch {len(group)} -> {batch} at {group[0]['id']}; retry", flush=True)
                continue
            row = group[0]
            print(f"OOM: batch 1 at {row['id']}; discarded", flush=True)
            emit(dict(id=row["id"], prompt_id=row["prompt_id"], lean_type="",
                      input_tokens=None, output_tokens=None, reason="gpu_oom"))
            reasons["gpu_oom"] += 1
        counts["sent"] = counts["received"] + reasons["gpu_oom"]
        counts["discarded"] = sum(reasons.values())
        print(f"{counts['sent']}/{len(rows)} · "
              f"{(clock() - started) / counts['sent']:.2f} s/request · "
              f"received={counts['received']} discarded={counts['discarded']}", flush=True)
    return {**counts, "unsent": len(rows) - counts["sent"], "reasons": dict(reasons),
            "status": "complete" if counts["sent"] == len(rows) else "deadline"}


def run_shard(data, batch=1, output=Path("/kaggle/working")):
    import torch

    started = perf_counter()
    output.mkdir(parents=True, exist_ok=True)
    rows, meta = data["rows"], data["meta"]
    model, tokenizer = load_model(meta)
    save_json(output / "meta.json", {**meta, "batch": batch, "request_ids": [row["id"] for row in rows]})
    with torch.inference_mode(), (output / "answers.jsonl").open("w", encoding="utf-8") as stream:
        counts = execute(rows, meta, model, tokenizer, batch, started + HOURS_8,
                         lambda row: write_row(stream, row))
    save_json(output / "run_summary.json", counts)


def longest_prompts(rows, tokenizer):
    texts = {}
    for row in rows:
        texts.setdefault(build_prompt(tokenizer, row["prompt"]), row)
    longest = sorted(texts, key=lambda text: len(tokenizer(text, add_special_tokens=False)["input_ids"]),
                     reverse=True)[:4]
    if len(longest) != 4:
        raise ValueError("Probe needs four distinct prompts")
    return [texts[text] for text in longest]


def run_probe(data, output=Path("/kaggle/working")):
    import torch

    output.mkdir(parents=True, exist_ok=True)
    meta = data["meta"]
    model, tokenizer = load_model(meta)
    rows = longest_prompts(data["rows"], tokenizer)
    devices = range(torch.cuda.device_count())
    report = {"request_ids": [row["id"] for row in rows]}
    with torch.inference_mode():
        # Initialize kernels before timing either configuration.
        warmup = {**meta, "generation_params": {**meta["generation_params"], "max_new_tokens": 1}}
        execute(rows[-1:], warmup, model, tokenizer, 1, float("inf"), lambda _: None)
        for batch in (1, 4):
            torch.cuda.empty_cache()
            for device in devices:
                torch.cuda.synchronize(device)
                torch.cuda.reset_peak_memory_stats(device)
            started = perf_counter()
            counts = execute(rows, meta, model, tokenizer, batch, started + HOURS_8, lambda _: None)
            for device in devices:
                torch.cuda.synchronize(device)
            report[f"batch_{batch}"] = {
                **counts, "seconds_per_request": (perf_counter() - started) / len(rows),
                "peak_allocated_bytes_per_gpu": [torch.cuda.max_memory_allocated(i) for i in devices],
                "peak_reserved_bytes_per_gpu": [torch.cuda.max_memory_reserved(i) for i in devices],
            }
    one, four = report["batch_1"], report["batch_4"]
    report["speedup"] = (one["seconds_per_request"] / four["seconds_per_request"]
                         if one["received"] == four["received"] == len(rows) else None)
    save_json(output / "probe.json", report)
    print(json.dumps(report, ensure_ascii=False), flush=True)

INPUTS = json.loads('{"rows":[{"id":"e3-ClassicalMechanics.VisViva.speedCircular_sq-vars-a1","task_id":"p49:ClassicalMechanics.VisViva.speedCircular_sq","arm":"vars","round":1,"attempt":1,"prompt_id":"7f952e3c7964414b71979e9a498cb5ab2161299ac0b6ba788d297916d32ef331","prompt":{"docstring":"Lemma: the square of the circular orbit speed equals G M / r.","context":[],"variables":["(sys : ClassicalMechanics.VisViva)","(cfg : ClassicalMechanics.VisViva.ConfigurationSpace)"]}},{"id":"e3-ClassicalMechanics.VisViva.speedCircular_sq-vars-a2","task_id":"p49:ClassicalMechanics.VisViva.speedCircular_sq","arm":"vars","round":1,"attempt":2,"prompt_id":"a2ef861e87afa6d9752243c1471a88701fba28f8420524e787a05a04124f2fbd","prompt":{"docstring":"Lemma: the square of the circular orbit speed equals G M / r.","context":[],"variables":["(sys : ClassicalMechanics.VisViva)","(cfg : ClassicalMechanics.VisViva.ConfigurationSpace)"]}},{"id":"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-vars-a1","task_id":"p49:RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const","arm":"vars","round":1,"attempt":1,"prompt_id":"aad5dd8a452de28ed3e1bc7a95057034e48b1aeeb879304df5e91692524cd761","prompt":{"docstring":"A rigid body whose centre of mass is stationary has zero centre-of-mass velocity.","context":[],"variables":["{d : \\u2115}","(M : RigidBodyMotion d)","(c : Space d)"]}},{"id":"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-vars-a2","task_id":"p49:RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const","arm":"vars","round":1,"attempt":2,"prompt_id":"9b0a75b57f0395d46142b6650384cc41ed21adece02081ad348b12cd1076225f","prompt":{"docstring":"A rigid body whose centre of mass is stationary has zero centre-of-mass velocity.","context":[],"variables":["{d : \\u2115}","(M : RigidBodyMotion d)","(c : Space d)"]}},{"id":"e3-RigidBodyMotion.massDistribution_mass-vars-a1","task_id":"p49:RigidBodyMotion.massDistribution_mass","arm":"vars","round":1,"attempt":1,"prompt_id":"4da582de8a14bccd589c23575bd4b4fd627cd6694afeb08ffa504b1046487c1a","prompt":{"docstring":"The motion preserves the total mass: the mass distribution at any time `t` has the same total mass as the body.","context":[],"variables":["{d : \\u2115}","(M : RigidBodyMotion d)","(t : Time)"]}},{"id":"e3-RigidBodyMotion.massDistribution_mass-vars-a2","task_id":"p49:RigidBodyMotion.massDistribution_mass","arm":"vars","round":1,"attempt":2,"prompt_id":"38645ea81999b49cf5479393f5b266f3ca1a84e867dc4a4e2754c7791c754fde","prompt":{"docstring":"The motion preserves the total mass: the mass distribution at any time `t` has the same total mass as the body.","context":[],"variables":["{d : \\u2115}","(M : RigidBodyMotion d)","(t : Time)"]}},{"id":"e3-RigidBodyMotion.velocity_of_orientation_const-vars-a1","task_id":"p49:RigidBodyMotion.velocity_of_orientation_const","arm":"vars","round":1,"attempt":1,"prompt_id":"1d65a18571ac2ad33acd940ebf978f4647ce167f187f69570793cd441fb8f02d","prompt":{"docstring":"A rigid body in pure translation (constant orientation) has every point moving with the centre-of-mass velocity: `v = V`.","context":[],"variables":["{d : \\u2115}","(M : RigidBodyMotion d)","(y : Space d)","(R : \\u21a5(Matrix.specialOrthogonalGroup (Fin d) \\u211d))"]}},{"id":"e3-RigidBodyMotion.velocity_of_orientation_const-vars-a2","task_id":"p49:RigidBodyMotion.velocity_of_orientation_const","arm":"vars","round":1,"attempt":2,"prompt_id":"501f507f5740b01eed1d303cd54f1795d03ff036d84d31cfc484c8ab11fd4a47","prompt":{"docstring":"A rigid body in pure translation (constant orientation) has every point moving with the centre-of-mass velocity: `v = V`.","context":[],"variables":["{d : \\u2115}","(M : RigidBodyMotion d)","(y : Space d)","(R : \\u21a5(Matrix.specialOrthogonalGroup (Fin d) \\u211d))"]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-vars-a1","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff","arm":"vars","round":1,"attempt":1,"prompt_id":"6507d7f8b6dd5a61a627674100967588e76740bffefa3d20dba2e3cc80ac593f","prompt":{"docstring":"The embedding of a Bravais lattice is space filling exactly when the primitive vectors span the space.","context":[],"variables":["{d : \\u2115}","{E : Type u_1}","[inst : NormedAddCommGroup E]","[inst : NormedSpace \\u211d E]","(v : Fin d \\u2192 E)"]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-vars-a2","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff","arm":"vars","round":1,"attempt":2,"prompt_id":"4be0c8e98351ff57bb20fe4b2a60c5de978da3ae6eb05db884b855e2d36f1cfa","prompt":{"docstring":"The embedding of a Bravais lattice is space filling exactly when the primitive vectors span the space.","context":[],"variables":["{d : \\u2115}","{E : Type u_1}","[inst : NormedAddCommGroup E]","[inst : NormedSpace \\u211d E]","(v : Fin d \\u2192 E)"]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-vars-a1","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors","arm":"vars","round":1,"attempt":1,"prompt_id":"1d59bd0f473cece3fc34ebaa977d0015c6b8c7a6b0463867525a72616f43e8a0","prompt":{"docstring":"The position of a site is the integer combination of the primitive vectors given by its cell.","context":[],"variables":["{d : \\u2115}","{E : Type u_1}","[inst : NormedAddCommGroup E]","(v : Fin d \\u2192 E)","(x : (Physlib.CondensedMatter.Crystal.bravais d).Site)"]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-vars-a2","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors","arm":"vars","round":1,"attempt":2,"prompt_id":"47b1e7324a6cff2584b04cd0b4c7807fa8b19fc53ff5cf93b89af853bdf8b849","prompt":{"docstring":"The position of a site is the integer combination of the primitive vectors given by its cell.","context":[],"variables":["{d : \\u2115}","{E : Type u_1}","[inst : NormedAddCommGroup E]","(v : Fin d \\u2192 E)","(x : (Physlib.CondensedMatter.Crystal.bravais d).Site)"]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-vars-a1","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective","arm":"vars","round":1,"attempt":1,"prompt_id":"79d1deae146eb3c3ef415c43a4e193d1b53036b3158cd3784fe8c2a84f1f984d","prompt":{"docstring":"Linearly independent primitive vectors give distinct positions to distinct sites.","context":[],"variables":["{d : \\u2115}","{E : Type u_1}","[inst : NormedAddCommGroup E]","[inst : NormedSpace \\u211d E]","{v : Fin d \\u2192 E}"]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-vars-a2","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective","arm":"vars","round":1,"attempt":2,"prompt_id":"88ea489076a0d30a87a26a2b27d428c5c5e33d092df5581a9713e907d0d3ec1c","prompt":{"docstring":"Linearly independent primitive vectors give distinct positions to distinct sites.","context":[],"variables":["{d : \\u2115}","{E : Type u_1}","[inst : NormedAddCommGroup E]","[inst : NormedSpace \\u211d E]","{v : Fin d \\u2192 E}"]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-vars-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann","arm":"vars","round":1,"attempt":1,"prompt_id":"f1b218d2acd830f0c2456f2e6ddd27bd8b3c43b6a0321991e762d677580f0af9","prompt":{"docstring":"The de Sitter scale factor solves the first-order Friedmann equation with `\\u03c1 = 0`, `k = 0` and `\\u039b > 0`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","{G : \\u211d}","{c : SpeedOfLight}","(t : Time)"]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-vars-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann","arm":"vars","round":1,"attempt":2,"prompt_id":"1d896beac9ec1186c3ff5fcd166c08001b73b239533ea867d792c84ed09842cc","prompt":{"docstring":"The de Sitter scale factor solves the first-order Friedmann equation with `\\u03c1 = 0`, `k = 0` and `\\u039b > 0`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","{G : \\u211d}","{c : SpeedOfLight}","(t : Time)"]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-vars-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor","arm":"vars","round":1,"attempt":1,"prompt_id":"1bd329d1856f85e3d9da050e09ba230062b8acef24db507528824f1b4dec37df","prompt":{"docstring":"The deceleration parameter of the de Sitter solution is `q = -1`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","{c : SpeedOfLight}","(t : Time)"]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-vars-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor","arm":"vars","round":1,"attempt":2,"prompt_id":"e2d422dfff3560cfd5c6c7f8ba5ed38eac3432a4c9706c53b15f87e9c33a3421","prompt":{"docstring":"The deceleration parameter of the de Sitter solution is `q = -1`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","{c : SpeedOfLight}","(t : Time)"]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-vars-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor","arm":"vars","round":1,"attempt":1,"prompt_id":"3d901f160aa4bcb4bd47cec367ba18ef841b374b5ac039d92f0a5cefcec1e34c","prompt":{"docstring":"The Hubble parameter of the de Sitter solution is the constant `\\u03c3 \\u221a(\\u039b/3) c`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","{c : SpeedOfLight}","(t : Time)"]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-vars-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor","arm":"vars","round":1,"attempt":2,"prompt_id":"121d6479deddce6ed640499cfe4ad084b7a1b860f78e75b08068bdd730dd8842","prompt":{"docstring":"The Hubble parameter of the de Sitter solution is the constant `\\u03c3 \\u221a(\\u039b/3) c`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","{c : SpeedOfLight}","(t : Time)"]}},{"id":"e3-Cosmology.FLRW.friedmannSolution_deSitter-vars-a1","task_id":"p49:Cosmology.FLRW.friedmannSolution_deSitter","arm":"vars","round":1,"attempt":1,"prompt_id":"c1a376f4643f853b7f0a4e481ee4a743cc884a5b352e58b9e9cdf5b310bcfcad","prompt":{"docstring":"The de Sitter model filled with the empty cosmic fluid solves the Friedmann equations with cosmological constant `\\u039b > 0`, for `\\u03c3 = \\u00b11`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","(G : \\u211d)","(c : SpeedOfLight)"]}},{"id":"e3-Cosmology.FLRW.friedmannSolution_deSitter-vars-a2","task_id":"p49:Cosmology.FLRW.friedmannSolution_deSitter","arm":"vars","round":1,"attempt":2,"prompt_id":"ca3f61e13c550517015b9ab22448265aeb3fa6df0346fdb9ae0a72863ea18837","prompt":{"docstring":"The de Sitter model filled with the empty cosmic fluid solves the Friedmann equations with cosmological constant `\\u039b > 0`, for `\\u03c3 = \\u00b11`.","context":[],"variables":["{a\\u2080 : \\u211d}","{\\u03c3 : \\u211d}","{\\u039b : \\u211d}","(G : \\u211d)","(c : SpeedOfLight)"]}},{"id":"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-vars-a1","task_id":"p49:FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation","arm":"vars","round":1,"attempt":1,"prompt_id":"c8b3899d57ea9f1c494179e265955720a8ac85706c371e2a244736bbae4e6d26","prompt":{"docstring":"A smooth continuity equation satisfies the guarded classical continuity equation.","context":[],"variables":["(d : \\u2115)","(fluid : FluidDynamics.FluidFlow d)"]}},{"id":"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-vars-a2","task_id":"p49:FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation","arm":"vars","round":1,"attempt":2,"prompt_id":"539a301369db42b4ed767818150a808da7f0a570bb04940a7970799a960cb673","prompt":{"docstring":"A smooth continuity equation satisfies the guarded classical continuity equation.","context":[],"variables":["(d : \\u2115)","(fluid : FluidDynamics.FluidFlow d)"]}},{"id":"e3-hasGradientAt_coord-vars-a1","task_id":"p49:hasGradientAt_coord","arm":"vars","round":1,"attempt":1,"prompt_id":"0825c81c7e17bed456d4befbed17711baaae5e956e77a1fad6d823b21bb4a2f5","prompt":{"docstring":"The gradient of the `i`-th coordinate functional on Euclidean space is the `i`-th basis vector.","context":[],"variables":["{\\u03b9 : Type u_2}","[inst : Fintype \\u03b9]","[inst : DecidableEq \\u03b9]","(i : \\u03b9)","(x : EuclideanSpace \\u211d \\u03b9)"]}},{"id":"e3-hasGradientAt_coord-vars-a2","task_id":"p49:hasGradientAt_coord","arm":"vars","round":1,"attempt":2,"prompt_id":"409d4c33bee39b4b8e02ec77cf656faf18a0a6f94d87218cf1188cc16efe155c","prompt":{"docstring":"The gradient of the `i`-th coordinate functional on Euclidean space is the `i`-th basis vector.","context":[],"variables":["{\\u03b9 : Type u_2}","[inst : Fintype \\u03b9]","[inst : DecidableEq \\u03b9]","(i : \\u03b9)","(x : EuclideanSpace \\u211d \\u03b9)"]}},{"id":"e3-Module.Basis.isPerfPair_coordPairing-vars-a1","task_id":"p49:Module.Basis.isPerfPair_coordPairing","arm":"vars","round":1,"attempt":1,"prompt_id":"35c279b5d6fae8097eef4fea0eae5ba0124a3aa2de8445e7d05753e58b4e9a0a","prompt":{"docstring":"The coordinate pairing of two bases with the same labels is a perfect pairing.","context":[],"variables":["{R : Type u_1}","{\\u03b9 : Type u_2}","{M : Type u_3}","{N : Type u_4}","[inst : CommSemiring R]","[inst : Fintype \\u03b9]","[inst : DecidableEq \\u03b9]","[inst : AddCommMonoid M]","[inst : _root_.Module R M]","[inst : AddCommMonoid N]","[inst : _root_.Module R N]","(b : Module.Basis \\u03b9 R M)","(b\' : Module.Basis \\u03b9 R N)"]}},{"id":"e3-Module.Basis.isPerfPair_coordPairing-vars-a2","task_id":"p49:Module.Basis.isPerfPair_coordPairing","arm":"vars","round":1,"attempt":2,"prompt_id":"54c79f172298c464c90726a7ddbb757d1a7234ab684af7e295c0cf4b15a91609","prompt":{"docstring":"The coordinate pairing of two bases with the same labels is a perfect pairing.","context":[],"variables":["{R : Type u_1}","{\\u03b9 : Type u_2}","{M : Type u_3}","{N : Type u_4}","[inst : CommSemiring R]","[inst : Fintype \\u03b9]","[inst : DecidableEq \\u03b9]","[inst : AddCommMonoid M]","[inst : _root_.Module R M]","[inst : AddCommMonoid N]","[inst : _root_.Module R N]","(b : Module.Basis \\u03b9 R M)","(b\' : Module.Basis \\u03b9 R N)"]}},{"id":"e3-SULieAlgebra.commute_of_forall_commute_val-vars-a1","task_id":"p49:SULieAlgebra.commute_of_forall_commute_val","arm":"vars","round":1,"attempt":1,"prompt_id":"c4332b71d4cd20047263d01a93c37533bfbe4ff7fe8068353155a19cced14ba1","prompt":{"docstring":"A matrix commuting with every element of `su(n)` commutes with every matrix: it commutes with the traceless matrices, which `su(n)` spans over `\\u2102`, and with the identity.","context":[],"variables":["{n : \\u2115}","{M : Matrix (Fin n) (Fin n) \\u2102}","(N : Matrix (Fin n) (Fin n) \\u2102)"]}},{"id":"e3-SULieAlgebra.commute_of_forall_commute_val-vars-a2","task_id":"p49:SULieAlgebra.commute_of_forall_commute_val","arm":"vars","round":1,"attempt":2,"prompt_id":"1ed447b7f8c22ef891122d09d7cba8c035a19ed250f9c37c98e694b8b317ba85","prompt":{"docstring":"A matrix commuting with every element of `su(n)` commutes with every matrix: it commutes with the traceless matrices, which `su(n)` spans over `\\u2102`, and with the identity.","context":[],"variables":["{n : \\u2115}","{M : Matrix (Fin n) (Fin n) \\u2102}","(N : Matrix (Fin n) (Fin n) \\u2102)"]}},{"id":"e3-SULieAlgebra.trace_toMatrix\\u2102-vars-a1","task_id":"p49:SULieAlgebra.trace_toMatrix\\u2102","arm":"vars","round":1,"attempt":1,"prompt_id":"5b1b9a684489221f0cce6d73eb75e436cf43ea0a491b05c80a42f18f1e39573f","prompt":{"docstring":"The underlying matrix of an element of the complexification is traceless.","context":[],"variables":["{n : \\u2115}","(A : SULieAlgebra.Complexification n)"]}},{"id":"e3-SULieAlgebra.trace_toMatrix\\u2102-vars-a2","task_id":"p49:SULieAlgebra.trace_toMatrix\\u2102","arm":"vars","round":1,"attempt":2,"prompt_id":"c060e584cfbfbd104f0220889653bffe73e03e714d42dd2c3c46d1f3078ff5dc","prompt":{"docstring":"The underlying matrix of an element of the complexification is traceless.","context":[],"variables":["{n : \\u2115}","(A : SULieAlgebra.Complexification n)"]}},{"id":"e3-CKMMatrix.cRow_normalized-vars-a1","task_id":"p49:CKMMatrix.cRow_normalized","arm":"vars","round":1,"attempt":1,"prompt_id":"1bccfe4b61e6c9c0687791deb06d63f999ef4664ee786ced82c05577697a1d7a","prompt":{"docstring":"The charm-quark row of the CKM matrix is normalized to `1`.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.cRow_normalized-vars-a2","task_id":"p49:CKMMatrix.cRow_normalized","arm":"vars","round":1,"attempt":2,"prompt_id":"dd6944e464e5c88442cc3a485dcdf7ae0d994dc8a32afcb2fa5694d4bd943e79","prompt":{"docstring":"The charm-quark row of the CKM matrix is normalized to `1`.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.cRow_tRow_orthog-vars-a1","task_id":"p49:CKMMatrix.cRow_tRow_orthog","arm":"vars","round":1,"attempt":1,"prompt_id":"1f83cb5c0de91a95878da30ff3f24e509a8d259c8ac7e6990e1c0c4d001e5dd8","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.cRow_tRow_orthog-vars-a2","task_id":"p49:CKMMatrix.cRow_tRow_orthog","arm":"vars","round":1,"attempt":2,"prompt_id":"89155cf516a19a0cf7f099b81a5f926818d86b1cd74a0e02f0be24c20f15b8ad","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.cRow_uRow_orthog-vars-a1","task_id":"p49:CKMMatrix.cRow_uRow_orthog","arm":"vars","round":1,"attempt":1,"prompt_id":"81c667c5add6b32f121c5aa09946f503430bfec41d4992e1fd992f512589c861","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.cRow_uRow_orthog-vars-a2","task_id":"p49:CKMMatrix.cRow_uRow_orthog","arm":"vars","round":1,"attempt":2,"prompt_id":"f96d923f7aa58b031a2365b551a8f8b3bac8150b12557c4fdd2a0c33f770a46a","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.rows_linearly_independent-vars-a1","task_id":"p49:CKMMatrix.rows_linearly_independent","arm":"vars","round":1,"attempt":1,"prompt_id":"b9ae35502fa936fb888faea08faa9756aac81e4c12e15e57e5d41eaed9ba89c8","prompt":{"docstring":"The rows of a CKM matrix are linearly independent.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.rows_linearly_independent-vars-a2","task_id":"p49:CKMMatrix.rows_linearly_independent","arm":"vars","round":1,"attempt":2,"prompt_id":"30bb84da64624414cd36038aeb6bd1e4f8d5fbfc7e5b7ba29e5d142b042854c5","prompt":{"docstring":"The rows of a CKM matrix are linearly independent.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.tRow_cRow_orthog-vars-a1","task_id":"p49:CKMMatrix.tRow_cRow_orthog","arm":"vars","round":1,"attempt":1,"prompt_id":"24cab941e16cf88ed8b2e28783123d9b9f2080416b5b55a7f2c634c630cfe251","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.tRow_cRow_orthog-vars-a2","task_id":"p49:CKMMatrix.tRow_cRow_orthog","arm":"vars","round":1,"attempt":2,"prompt_id":"ee91af576855b876666d7cf0417cd4d6081f1a54ecd08cf2ad9fc4e774f6c02b","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.tRow_normalized-vars-a1","task_id":"p49:CKMMatrix.tRow_normalized","arm":"vars","round":1,"attempt":1,"prompt_id":"5dec71864c59aa3adbc26bc3650c18f04d080169db8586bde0d461a4508466f4","prompt":{"docstring":"The top-quark row of the CKM matrix is normalized to `1`.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.tRow_normalized-vars-a2","task_id":"p49:CKMMatrix.tRow_normalized","arm":"vars","round":1,"attempt":2,"prompt_id":"960c8a28d82c84b7ef7b6bd1fd537969cb4d77ba6e480e7b18d3fe2683a15e70","prompt":{"docstring":"The top-quark row of the CKM matrix is normalized to `1`.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.tRow_uRow_orthog-vars-a1","task_id":"p49:CKMMatrix.tRow_uRow_orthog","arm":"vars","round":1,"attempt":1,"prompt_id":"fc7cad42f7ebbe002b20fa6fe7239f48dbf95145285fc7326c640dabd2e9955b","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.tRow_uRow_orthog-vars-a2","task_id":"p49:CKMMatrix.tRow_uRow_orthog","arm":"vars","round":1,"attempt":2,"prompt_id":"8d5bf7c3f2f13309f8a47f7ebda696e539968d0233823a1eeb5e3564abecef2a","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.uRow_cRow_orthog-vars-a1","task_id":"p49:CKMMatrix.uRow_cRow_orthog","arm":"vars","round":1,"attempt":1,"prompt_id":"97c5d724aa23fcbf80f6553addd77af55c5a58e043ed86ea39b351a12ba0c6e3","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.uRow_cRow_orthog-vars-a2","task_id":"p49:CKMMatrix.uRow_cRow_orthog","arm":"vars","round":1,"attempt":2,"prompt_id":"e1be13dd4ceaba308132992346354a573645e431d8c97cd252d9c3679e39675d","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.uRow_normalized-vars-a1","task_id":"p49:CKMMatrix.uRow_normalized","arm":"vars","round":1,"attempt":1,"prompt_id":"bc2f4b93946009c866c4f85aa3e337c3e08b4f47cf5dc72b78a9f1d01a6e99c3","prompt":{"docstring":"The up-quark row of the CKM matrix is normalized to `1`.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.uRow_normalized-vars-a2","task_id":"p49:CKMMatrix.uRow_normalized","arm":"vars","round":1,"attempt":2,"prompt_id":"feb6e25cacbe03cbc2865fef21dd4839e43bf94c5c532dd17b589796963334eb","prompt":{"docstring":"The up-quark row of the CKM matrix is normalized to `1`.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.uRow_tRow_orthog-vars-a1","task_id":"p49:CKMMatrix.uRow_tRow_orthog","arm":"vars","round":1,"attempt":1,"prompt_id":"ef6448e974e92988d51597a019b4353b271e433ee146abecdd70d266272164f9","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-CKMMatrix.uRow_tRow_orthog-vars-a2","task_id":"p49:CKMMatrix.uRow_tRow_orthog","arm":"vars","round":1,"attempt":2,"prompt_id":"6dd2104d2317a3f0fe578bae9dda272310d341996e2266f178b7703adf654866","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[],"variables":["(V : CKMMatrix)"]}},{"id":"e3-ACCSystem.Hom.commute-vars-a1","task_id":"p49:ACCSystem.Hom.commute","arm":"vars","round":1,"attempt":1,"prompt_id":"21e190fbef6afc1a1463a47674fdd621daf5066fb1b6b6940aa0c0f29255229c","prompt":{"docstring":"The condition that the map commutes with the relevant inclusions.","context":[],"variables":["{\\u03c7 : ACCSystem}","{\\u03b7 : ACCSystem}","(self : \\u03c7.Hom \\u03b7)"]}},{"id":"e3-ACCSystem.Hom.commute-vars-a2","task_id":"p49:ACCSystem.Hom.commute","arm":"vars","round":1,"attempt":2,"prompt_id":"d7095f41f59797629376e5219ae4d0a74726de7352a797acb5a37f6c69500c5d","prompt":{"docstring":"The condition that the map commutes with the relevant inclusions.","context":[],"variables":["{\\u03c7 : ACCSystem}","{\\u03b7 : ACCSystem}","(self : \\u03c7.Hom \\u03b7)"]}},{"id":"e3-ACCSystem.Sols.ext-vars-a1","task_id":"p49:ACCSystem.Sols.ext","arm":"vars","round":1,"attempt":1,"prompt_id":"213ca7fc99fe87a8955f2d75fb1ff05171e19768d729dff0281da561febba67a","prompt":{"docstring":"Two solutions are equal if the underlying charges are equal.","context":[],"variables":["{\\u03c7 : ACCSystem}","{S : \\u03c7.Sols}","{T : \\u03c7.Sols}"]}},{"id":"e3-ACCSystem.Sols.ext-vars-a2","task_id":"p49:ACCSystem.Sols.ext","arm":"vars","round":1,"attempt":2,"prompt_id":"948e79ac815a281375ebf21c2e812f5a73fb1732ecfdde120c8f75b39c8716a8","prompt":{"docstring":"Two solutions are equal if the underlying charges are equal.","context":[],"variables":["{\\u03c7 : ACCSystem}","{S : \\u03c7.Sols}","{T : \\u03c7.Sols}"]}},{"id":"e3-ACCSystemLinear.LinSols.linearSol-vars-a1","task_id":"p49:ACCSystemLinear.LinSols.linearSol","arm":"vars","round":1,"attempt":1,"prompt_id":"acbf0fe2f3322f9784691f08698e8cb803eedc61d7350fbe11d56bc33e59cba6","prompt":{"docstring":"The condition that the charge satisfies the linear ACCs.","context":[],"variables":["{\\u03c7 : ACCSystemLinear}","(self : \\u03c7.LinSols)","(i : Fin \\u03c7.numberLinear)"]}},{"id":"e3-ACCSystemLinear.LinSols.linearSol-vars-a2","task_id":"p49:ACCSystemLinear.LinSols.linearSol","arm":"vars","round":1,"attempt":2,"prompt_id":"57fa013b812a095b9df5ea2901e801654df905acf43241e572fc7ea0a1df3e44","prompt":{"docstring":"The condition that the charge satisfies the linear ACCs.","context":[],"variables":["{\\u03c7 : ACCSystemLinear}","(self : \\u03c7.LinSols)","(i : Fin \\u03c7.numberLinear)"]}},{"id":"e3-ACCSystemQuad.QuadSols.quadSol-vars-a1","task_id":"p49:ACCSystemQuad.QuadSols.quadSol","arm":"vars","round":1,"attempt":1,"prompt_id":"09230c4597be157ebb53b35ff125f5792f46a4cc0efbdd895245d4cb8f0c162c","prompt":{"docstring":"The condition that the charge satisfies the quadratic ACCs.","context":[],"variables":["{\\u03c7 : ACCSystemQuad}","(self : \\u03c7.QuadSols)","(i : Fin \\u03c7.numberQuadratic)"]}},{"id":"e3-ACCSystemQuad.QuadSols.quadSol-vars-a2","task_id":"p49:ACCSystemQuad.QuadSols.quadSol","arm":"vars","round":1,"attempt":2,"prompt_id":"7078d8e473f3576c51a4c3fa2f2de6010289dd86338af96b3d47b0316799eadd","prompt":{"docstring":"The condition that the charge satisfies the quadratic ACCs.","context":[],"variables":["{\\u03c7 : ACCSystemQuad}","(self : \\u03c7.QuadSols)","(i : Fin \\u03c7.numberQuadratic)"]}},{"id":"e3-LinearPMap.IsClosed.resolventSet_eq\'-vars-a1","task_id":"p49:LinearPMap.IsClosed.resolventSet_eq\'","arm":"vars","round":1,"attempt":1,"prompt_id":"5fce2187f4e33eac7d3513314482240bb5f54b1f53f919f4c57cdeff1b7097a9","prompt":{"docstring":"For a closed operator the resolvent set consists of those regular points for which the defect number is zero.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}"]}},{"id":"e3-LinearPMap.IsClosed.resolventSet_eq\'-vars-a2","task_id":"p49:LinearPMap.IsClosed.resolventSet_eq\'","arm":"vars","round":1,"attempt":2,"prompt_id":"188f3f4b39fa44796a7eefd9b5f81ef668a18f9ae910612967f6f1206eb2447e","prompt":{"docstring":"For a closed operator the resolvent set consists of those regular points for which the defect number is zero.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}"]}},{"id":"e3-LinearPMap.ball_subset_regularityDomain-vars-a1","task_id":"p49:LinearPMap.ball_subset_regularityDomain","arm":"vars","round":1,"attempt":1,"prompt_id":"5eba7fb18d04cba539bc6c0238f4371fce3f049fb2f4f7530cd6b0faccbdde7c","prompt":{"docstring":"The regularity domain of `T` contains open balls with radii controlled by the lower bounds.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}","{z : \\u2102}","{c : \\u211d}"]}},{"id":"e3-LinearPMap.ball_subset_regularityDomain-vars-a2","task_id":"p49:LinearPMap.ball_subset_regularityDomain","arm":"vars","round":1,"attempt":2,"prompt_id":"5371e20a04f22077b49117d9a4d1b31a19077515216101a5e6d8bbfe9ec19a7c","prompt":{"docstring":"The regularity domain of `T` contains open balls with radii controlled by the lower bounds.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}","{z : \\u2102}","{c : \\u211d}"]}},{"id":"e3-LinearPMap.resolventSet_eq_empty-vars-a1","task_id":"p49:LinearPMap.resolventSet_eq_empty","arm":"vars","round":1,"attempt":1,"prompt_id":"87e5d11306fa5450ebfab163b247153a352a0d9085c54cb4ac2aa7ff0c082776","prompt":{"docstring":"If an operator is not closed then its resolvent set is empty.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}"]}},{"id":"e3-LinearPMap.resolventSet_eq_empty-vars-a2","task_id":"p49:LinearPMap.resolventSet_eq_empty","arm":"vars","round":1,"attempt":2,"prompt_id":"15a4228df988584367bcbb6ee6ba65e1e3aea8ed4405f3645daa8ca44538e726","prompt":{"docstring":"If an operator is not closed then its resolvent set is empty.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}"]}},{"id":"e3-LinearPMap.spectrum_eq_univ-vars-a1","task_id":"p49:LinearPMap.spectrum_eq_univ","arm":"vars","round":1,"attempt":1,"prompt_id":"efdbb7639c73dc50c6829cd423bb84cc3de23dc596ae3b46e2845faab57a93f3","prompt":{"docstring":"If an operator is not closed then its spectrum is all of \\u2102.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}"]}},{"id":"e3-LinearPMap.spectrum_eq_univ-vars-a2","task_id":"p49:LinearPMap.spectrum_eq_univ","arm":"vars","round":1,"attempt":2,"prompt_id":"74894a20983709234ae02b945e65017a9008ca36f152c272c44553a275e6ef33","prompt":{"docstring":"If an operator is not closed then its spectrum is all of \\u2102.","context":[],"variables":["{H : Type u_1}","[inst : NormedAddCommGroup H]","[inst : InnerProductSpace \\u2102 H]","{T : H \\u2192\\u2097.[\\u2102] H}"]}},{"id":"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-vars-a1","task_id":"p49:Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations","arm":"vars","round":1,"attempt":1,"prompt_id":"1a7d5dd267d78d088b7fd172db867c65446f51a7f14aea841e2604cff2ed38c4","prompt":{"docstring":"The image of a Cayley\\u2013Klein element is a rotation.","context":[],"variables":["(a : \\u2102)","(b : \\u2102)"]}},{"id":"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-vars-a2","task_id":"p49:Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations","arm":"vars","round":1,"attempt":2,"prompt_id":"0a0fd14557e28b736d4739972e86cbdeb05496f1f6597174125f10792d5df914","prompt":{"docstring":"The image of a Cayley\\u2013Klein element is a rotation.","context":[],"variables":["(a : \\u2102)","(b : \\u2102)"]}},{"id":"e3-Space.distCurl_distGrad_eq_zero-vars-a1","task_id":"p49:Space.distCurl_distGrad_eq_zero","arm":"vars","round":1,"attempt":1,"prompt_id":"1b3358a3c219d2079d00e5a712c93b366ed42198a76e7c71339bb545fd888488","prompt":{"docstring":"The curl of a grad is equal to zero.","context":[],"variables":["(f : Space\\u2192d[\\u211d] \\u211d)"]}},{"id":"e3-Space.distCurl_distGrad_eq_zero-vars-a2","task_id":"p49:Space.distCurl_distGrad_eq_zero","arm":"vars","round":1,"attempt":2,"prompt_id":"0f3b87c1510cd8123cafe7dd0feca779a07033a34c63ca93fd1ec326c4789725","prompt":{"docstring":"The curl of a grad is equal to zero.","context":[],"variables":["(f : Space\\u2192d[\\u211d] \\u211d)"]}},{"id":"e3-Space.eq_grad_integral_of_curl_zero-vars-a1","task_id":"p49:Space.eq_grad_integral_of_curl_zero","arm":"vars","round":1,"attempt":1,"prompt_id":"b795f7f801839b88cb17d61c034264fa4d6e77db631fe9d21d358724826fb198","prompt":{"docstring":"A constructive form of the statement that if the curl of a function is zero, then it is equal to the grad of another function. In the context of e.g. electromagnetism the potential given by this lemma corresponds to that defined by the work done to move a unit charge from the origin to the point `x` along a straight line.","context":[],"variables":["(f : Space \\u2192 EuclideanSpace \\u211d (Fin 3))"]}},{"id":"e3-Space.eq_grad_integral_of_curl_zero-vars-a2","task_id":"p49:Space.eq_grad_integral_of_curl_zero","arm":"vars","round":1,"attempt":2,"prompt_id":"8aaabea37486347413d9db9801d936941ce920de870293d028c5da1fdebf2ece","prompt":{"docstring":"A constructive form of the statement that if the curl of a function is zero, then it is equal to the grad of another function. In the context of e.g. electromagnetism the potential given by this lemma corresponds to that defined by the work done to move a unit charge from the origin to the point `x` along a straight line.","context":[],"variables":["(f : Space \\u2192 EuclideanSpace \\u211d (Fin 3))"]}},{"id":"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-vars-a1","task_id":"p49:Space.oddNormIteratedLaplacianCoeff_ne_zero","arm":"vars","round":1,"attempt":1,"prompt_id":"4c1d2d4d93414e9aa6c77b51fcef5be707bb504531e157dbf8fd7bfcfb957ffb","prompt":{"docstring":"The scalar factor in the odd-dimensional iterated Laplacian of the norm is nonzero.","context":[],"variables":["(m : \\u2115)"]}},{"id":"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-vars-a2","task_id":"p49:Space.oddNormIteratedLaplacianCoeff_ne_zero","arm":"vars","round":1,"attempt":2,"prompt_id":"321b6e8699c84b8fd8daa3990c13ae848939df1e486956daa0b0e76a5252a642","prompt":{"docstring":"The scalar factor in the odd-dimensional iterated Laplacian of the norm is nonzero.","context":[],"variables":["(m : \\u2115)"]}},{"id":"e3-Space.normRegularizedPow_pos-vars-a1","task_id":"p49:Space.normRegularizedPow_pos","arm":"vars","round":1,"attempt":1,"prompt_id":"826218e2bb8173ca4b7a4def453d62070dbf516740189ff866b27b4ad75a30e2","prompt":{"docstring":"The regularized norm power is positive for nonzero regularization parameter.","context":[],"variables":["(d : \\u2115)","(\\u03b5 : \\u211d\\u02e3)","(s : \\u211d)","(x : Space d)"]}},{"id":"e3-Space.normRegularizedPow_pos-vars-a2","task_id":"p49:Space.normRegularizedPow_pos","arm":"vars","round":1,"attempt":2,"prompt_id":"75e8f07b013b63876838635976b75d247fa6638729b424dbc3f5cdbaf9bfe49e","prompt":{"docstring":"The regularized norm power is positive for nonzero regularization parameter.","context":[],"variables":["(d : \\u2115)","(\\u03b5 : \\u211d\\u02e3)","(s : \\u211d)","(x : Space d)"]}}],"meta":{"model_id":"stepfun-ai/StepFun-Formalizer-7B","model_revision":"fb0dc612761fecd64ebbc489c2a3417e9ea01968","dtype":"float16","base_seed":42,"seeds":{"e3-ClassicalMechanics.VisViva.speedCircular_sq-vars-a1":3548445399,"e3-ClassicalMechanics.VisViva.speedCircular_sq-vars-a2":3548445400,"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-vars-a1":99327900,"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-vars-a2":99327901,"e3-RigidBodyMotion.massDistribution_mass-vars-a1":2515749630,"e3-RigidBodyMotion.massDistribution_mass-vars-a2":2515749631,"e3-RigidBodyMotion.velocity_of_orientation_const-vars-a1":576038416,"e3-RigidBodyMotion.velocity_of_orientation_const-vars-a2":576038417,"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-vars-a1":2400582318,"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-vars-a2":2400582319,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-vars-a1":3845060625,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-vars-a2":3845060626,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-vars-a1":1449962546,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-vars-a2":1449962547,"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-vars-a1":437315327,"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-vars-a2":437315328,"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-vars-a1":2254811869,"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-vars-a2":2254811870,"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-vars-a1":3959425452,"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-vars-a2":3959425453,"e3-Cosmology.FLRW.friedmannSolution_deSitter-vars-a1":3368433672,"e3-Cosmology.FLRW.friedmannSolution_deSitter-vars-a2":3368433673,"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-vars-a1":18220394,"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-vars-a2":18220395,"e3-hasGradientAt_coord-vars-a1":4124506652,"e3-hasGradientAt_coord-vars-a2":4124506653,"e3-Module.Basis.isPerfPair_coordPairing-vars-a1":3401918682,"e3-Module.Basis.isPerfPair_coordPairing-vars-a2":3401918683,"e3-SULieAlgebra.commute_of_forall_commute_val-vars-a1":912225132,"e3-SULieAlgebra.commute_of_forall_commute_val-vars-a2":912225133,"e3-SULieAlgebra.trace_toMatrix\\u2102-vars-a1":1693138527,"e3-SULieAlgebra.trace_toMatrix\\u2102-vars-a2":1693138528,"e3-CKMMatrix.cRow_normalized-vars-a1":1524024114,"e3-CKMMatrix.cRow_normalized-vars-a2":1524024115,"e3-CKMMatrix.cRow_tRow_orthog-vars-a1":281908012,"e3-CKMMatrix.cRow_tRow_orthog-vars-a2":281908013,"e3-CKMMatrix.cRow_uRow_orthog-vars-a1":3368597652,"e3-CKMMatrix.cRow_uRow_orthog-vars-a2":3368597653,"e3-CKMMatrix.rows_linearly_independent-vars-a1":1714132817,"e3-CKMMatrix.rows_linearly_independent-vars-a2":1714132818,"e3-CKMMatrix.tRow_cRow_orthog-vars-a1":3946400075,"e3-CKMMatrix.tRow_cRow_orthog-vars-a2":3946400076,"e3-CKMMatrix.tRow_normalized-vars-a1":3850610662,"e3-CKMMatrix.tRow_normalized-vars-a2":3850610663,"e3-CKMMatrix.tRow_uRow_orthog-vars-a1":3318597750,"e3-CKMMatrix.tRow_uRow_orthog-vars-a2":3318597751,"e3-CKMMatrix.uRow_cRow_orthog-vars-a1":1454387254,"e3-CKMMatrix.uRow_cRow_orthog-vars-a2":1454387255,"e3-CKMMatrix.uRow_normalized-vars-a1":2842048426,"e3-CKMMatrix.uRow_normalized-vars-a2":2842048427,"e3-CKMMatrix.uRow_tRow_orthog-vars-a1":4068323897,"e3-CKMMatrix.uRow_tRow_orthog-vars-a2":4068323898,"e3-ACCSystem.Hom.commute-vars-a1":1535871647,"e3-ACCSystem.Hom.commute-vars-a2":1535871648,"e3-ACCSystem.Sols.ext-vars-a1":3918205529,"e3-ACCSystem.Sols.ext-vars-a2":3918205530,"e3-ACCSystemLinear.LinSols.linearSol-vars-a1":1875669102,"e3-ACCSystemLinear.LinSols.linearSol-vars-a2":1875669103,"e3-ACCSystemQuad.QuadSols.quadSol-vars-a1":2704714048,"e3-ACCSystemQuad.QuadSols.quadSol-vars-a2":2704714049,"e3-LinearPMap.IsClosed.resolventSet_eq\'-vars-a1":3061866081,"e3-LinearPMap.IsClosed.resolventSet_eq\'-vars-a2":3061866082,"e3-LinearPMap.ball_subset_regularityDomain-vars-a1":4250628781,"e3-LinearPMap.ball_subset_regularityDomain-vars-a2":4250628782,"e3-LinearPMap.resolventSet_eq_empty-vars-a1":1906516499,"e3-LinearPMap.resolventSet_eq_empty-vars-a2":1906516500,"e3-LinearPMap.spectrum_eq_univ-vars-a1":3260587694,"e3-LinearPMap.spectrum_eq_univ-vars-a2":3260587695,"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-vars-a1":3284132744,"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-vars-a2":3284132745,"e3-Space.distCurl_distGrad_eq_zero-vars-a1":2229789642,"e3-Space.distCurl_distGrad_eq_zero-vars-a2":2229789643,"e3-Space.eq_grad_integral_of_curl_zero-vars-a1":3043049127,"e3-Space.eq_grad_integral_of_curl_zero-vars-a2":3043049128,"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-vars-a1":4093350329,"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-vars-a2":4093350330,"e3-Space.normRegularizedPow_pos-vars-a1":289354897,"e3-Space.normRegularizedPow_pos-vars-a2":289354898},"generation_params":{"do_sample":true,"temperature":0.6,"top_p":0.95,"top_k":0,"max_new_tokens":6144},"variant":"vars"}}')

if __name__ == '__main__':
    run_shard(INPUTS, batch=1)
