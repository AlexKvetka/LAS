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

INPUTS = json.loads('{"rows":[{"id":"e3-ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate-empty-a1","task_id":"p49:ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate","arm":"empty","round":1,"attempt":1,"prompt_id":"a33b2fe8dc43d182d11fb480a3f9e46e8728902707fc2434b54ae944b3b68463","prompt":{"docstring":"The circular speed equals the orbital radius times the positive circular angular rate.","context":[]}},{"id":"e3-ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate-empty-a2","task_id":"p49:ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate","arm":"empty","round":1,"attempt":2,"prompt_id":"2047a84bff274658821a502c86d6f1d73e0b9d1fec88c3bebccc3c053c706913","prompt":{"docstring":"The circular speed equals the orbital radius times the positive circular angular rate.","context":[]}},{"id":"e3-ClassicalMechanics.VisViva.speedCircular_sq-empty-a1","task_id":"p49:ClassicalMechanics.VisViva.speedCircular_sq","arm":"empty","round":1,"attempt":1,"prompt_id":"fedad52d626e065bae089543ad33988a35c94749f10d19f9b4272a386830d8f5","prompt":{"docstring":"Lemma: the square of the circular orbit speed equals G M / r.","context":[]}},{"id":"e3-ClassicalMechanics.VisViva.speedCircular_sq-empty-a2","task_id":"p49:ClassicalMechanics.VisViva.speedCircular_sq","arm":"empty","round":1,"attempt":2,"prompt_id":"a225bc99ee051cc3cf9b34857d3ab138cf7c261a0a1884a9502ade7712b978df","prompt":{"docstring":"Lemma: the square of the circular orbit speed equals G M / r.","context":[]}},{"id":"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-empty-a1","task_id":"p49:RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const","arm":"empty","round":1,"attempt":1,"prompt_id":"c6842e9b2387b163dbdec96d02ded2fadb090a961c45c7f44f3bc11440083d6d","prompt":{"docstring":"A rigid body whose centre of mass is stationary has zero centre-of-mass velocity.","context":[]}},{"id":"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-empty-a2","task_id":"p49:RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const","arm":"empty","round":1,"attempt":2,"prompt_id":"d829a32804e77933d93e95067c554b91fc96d482bfaf04cd8d240377c15d68d1","prompt":{"docstring":"A rigid body whose centre of mass is stationary has zero centre-of-mass velocity.","context":[]}},{"id":"e3-RigidBodyMotion.contDiff_velocityClosedForm_inner-empty-a1","task_id":"p49:RigidBodyMotion.contDiff_velocityClosedForm_inner","arm":"empty","round":1,"attempt":1,"prompt_id":"03bdbbb1e02787f8ebd29383c64807e468625bd6c2801eec78d56845ec928147","prompt":{"docstring":"The squared speed of a body point, in closed form, is a smooth function of the point.","context":[]}},{"id":"e3-RigidBodyMotion.contDiff_velocityClosedForm_inner-empty-a2","task_id":"p49:RigidBodyMotion.contDiff_velocityClosedForm_inner","arm":"empty","round":1,"attempt":2,"prompt_id":"9abe91ad662059955b4ed094ef921dbfbf7f8bf4bc2bc72fb0659ef8730a9c00","prompt":{"docstring":"The squared speed of a body point, in closed form, is a smooth function of the point.","context":[]}},{"id":"e3-RigidBodyMotion.massDistribution_mass-empty-a1","task_id":"p49:RigidBodyMotion.massDistribution_mass","arm":"empty","round":1,"attempt":1,"prompt_id":"cfe26c9f57989e0da2daab1fe20fed97e53f9a9e65538d5ac4d7d1b882e0a982","prompt":{"docstring":"The motion preserves the total mass: the mass distribution at any time `t` has the same total mass as the body.","context":[]}},{"id":"e3-RigidBodyMotion.massDistribution_mass-empty-a2","task_id":"p49:RigidBodyMotion.massDistribution_mass","arm":"empty","round":1,"attempt":2,"prompt_id":"c857021452f14ba917086b8fc0fdc49d4c03688b3f564102520adfc20aab147d","prompt":{"docstring":"The motion preserves the total mass: the mass distribution at any time `t` has the same total mass as the body.","context":[]}},{"id":"e3-RigidBodyMotion.velocity_apply-empty-a1","task_id":"p49:RigidBodyMotion.velocity_apply","arm":"empty","round":1,"attempt":1,"prompt_id":"73272f8ea99629fc5ca23728d9081923c701288ce8ef608123cec8748d2de9ed","prompt":{"docstring":"The `i`-th component of the velocity of a body point is the time derivative of the `i`-th coordinate of its inertial-frame trajectory.","context":[]}},{"id":"e3-RigidBodyMotion.velocity_apply-empty-a2","task_id":"p49:RigidBodyMotion.velocity_apply","arm":"empty","round":1,"attempt":2,"prompt_id":"7e8f4054b09f66557e81b2ce8a34740c9fd9be4d4263253728f43e1643325065","prompt":{"docstring":"The `i`-th component of the velocity of a body point is the time derivative of the `i`-th coordinate of its inertial-frame trajectory.","context":[]}},{"id":"e3-RigidBodyMotion.velocity_of_orientation_const-empty-a1","task_id":"p49:RigidBodyMotion.velocity_of_orientation_const","arm":"empty","round":1,"attempt":1,"prompt_id":"34b4ee1466190f4482e13c512939a3eb8ac1c73151388762500a8a05d2f9597c","prompt":{"docstring":"A rigid body in pure translation (constant orientation) has every point moving with the centre-of-mass velocity: `v = V`.","context":[]}},{"id":"e3-RigidBodyMotion.velocity_of_orientation_const-empty-a2","task_id":"p49:RigidBodyMotion.velocity_of_orientation_const","arm":"empty","round":1,"attempt":2,"prompt_id":"de1a0e2ac3d235fea9c3e39e33bbb2d1af9cdb45584c9d0b7aac32ef5b661097","prompt":{"docstring":"A rigid body in pure translation (constant orientation) has every point moving with the centre-of-mass velocity: `v = V`.","context":[]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-empty-a1","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff","arm":"empty","round":1,"attempt":1,"prompt_id":"f711c1d9bc1850b12a1586ce5f677eab148197713a11a9c51b596a24d18bd65b","prompt":{"docstring":"The embedding of a Bravais lattice is space filling exactly when the primitive vectors span the space.","context":[]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-empty-a2","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff","arm":"empty","round":1,"attempt":2,"prompt_id":"1b7c2caf69cb9cc17f4440135784d6d931035b16bc2da27d3f046cee632d793a","prompt":{"docstring":"The embedding of a Bravais lattice is space filling exactly when the primitive vectors span the space.","context":[]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-empty-a1","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors","arm":"empty","round":1,"attempt":1,"prompt_id":"966a9eb5d7cfd36ddbc77e6b7c1c5bc0a2559d2c6d29b75b4f01684f02ee5ac7","prompt":{"docstring":"The position of a site is the integer combination of the primitive vectors given by its cell.","context":[]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-empty-a2","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors","arm":"empty","round":1,"attempt":2,"prompt_id":"7a96670797ab8999090d198f139f4c760d870e595013d44bb0a0fb510381a056","prompt":{"docstring":"The position of a site is the integer combination of the primitive vectors given by its cell.","context":[]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-empty-a1","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective","arm":"empty","round":1,"attempt":1,"prompt_id":"f086797e84025b5a26f909abef669e74408cc3c31f445c74da999f97ca9b7c1f","prompt":{"docstring":"Linearly independent primitive vectors give distinct positions to distinct sites.","context":[]}},{"id":"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-empty-a2","task_id":"p49:Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective","arm":"empty","round":1,"attempt":2,"prompt_id":"e9c142b5261e22cc23826fb3259c8159c92d58663ac0a4f7703d891396ba5a92","prompt":{"docstring":"Linearly independent primitive vectors give distinct positions to distinct sites.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-empty-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann","arm":"empty","round":1,"attempt":1,"prompt_id":"7856f47900ebce0a51c02700bc39255f3f3aa4da3f352758b648ae57c2a9bfd1","prompt":{"docstring":"The de Sitter scale factor solves the first-order Friedmann equation with `\\u03c1 = 0`, `k = 0` and `\\u039b > 0`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-empty-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann","arm":"empty","round":1,"attempt":2,"prompt_id":"46aed8a24c8f19c8f4b42466577c7df668da726cfe2dbe00b873a0533ec13ac2","prompt":{"docstring":"The de Sitter scale factor solves the first-order Friedmann equation with `\\u03c1 = 0`, `k = 0` and `\\u039b > 0`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann-empty-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann","arm":"empty","round":1,"attempt":1,"prompt_id":"60857e188a890c472a526966d07c2d0d28141d97a304f3389a5355edc2f5fbd3","prompt":{"docstring":"The de Sitter scale factor solves the second-order Friedmann equation with `\\u03c1 = 0`, `p = 0` and `\\u039b > 0`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann-empty-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann","arm":"empty","round":1,"attempt":2,"prompt_id":"43b6580b13a7fb7f4dc5174b7a5161a1b687a70685d042eee7ee6e7929bffb3d","prompt":{"docstring":"The de Sitter scale factor solves the second-order Friedmann equation with `\\u03c1 = 0`, `p = 0` and `\\u039b > 0`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-empty-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor","arm":"empty","round":1,"attempt":1,"prompt_id":"2e01071adaa6b4eac76fd9fd5e978be45e7cd13b9429897a6c0c156769b1bb6f","prompt":{"docstring":"The deceleration parameter of the de Sitter solution is `q = -1`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-empty-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor","arm":"empty","round":1,"attempt":2,"prompt_id":"554a02a6e1b388ec770bcf3ab117b5600bb81f21eee8557346c4fd06cfc0c198","prompt":{"docstring":"The deceleration parameter of the de Sitter solution is `q = -1`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-empty-a1","task_id":"p49:Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor","arm":"empty","round":1,"attempt":1,"prompt_id":"3adcf27d058a8307cf53db01a98490e68af0fd56f54364d6de71c873369a101e","prompt":{"docstring":"The Hubble parameter of the de Sitter solution is the constant `\\u03c3 \\u221a(\\u039b/3) c`.","context":[]}},{"id":"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-empty-a2","task_id":"p49:Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor","arm":"empty","round":1,"attempt":2,"prompt_id":"c0c1138a812a605c498481e7f78d4dc5ef66141c5ce59d3c162da5cd80d77590","prompt":{"docstring":"The Hubble parameter of the de Sitter solution is the constant `\\u03c3 \\u221a(\\u039b/3) c`.","context":[]}},{"id":"e3-Cosmology.FLRW.friedmannSolution_deSitter-empty-a1","task_id":"p49:Cosmology.FLRW.friedmannSolution_deSitter","arm":"empty","round":1,"attempt":1,"prompt_id":"12f81713f73499a5e72ebbfd95c0749844d59becefbc1482f72dc953704c6681","prompt":{"docstring":"The de Sitter model filled with the empty cosmic fluid solves the Friedmann equations with cosmological constant `\\u039b > 0`, for `\\u03c3 = \\u00b11`.","context":[]}},{"id":"e3-Cosmology.FLRW.friedmannSolution_deSitter-empty-a2","task_id":"p49:Cosmology.FLRW.friedmannSolution_deSitter","arm":"empty","round":1,"attempt":2,"prompt_id":"5c7ad0a2bf6ebba6dbcb4bfd4ae5a439b39cd6cb7797fd11cb3035c1ad30e5aa","prompt":{"docstring":"The de Sitter model filled with the empty cosmic fluid solves the Friedmann equations with cosmological constant `\\u039b > 0`, for `\\u03c3 = \\u00b11`.","context":[]}},{"id":"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-empty-a1","task_id":"p49:FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation","arm":"empty","round":1,"attempt":1,"prompt_id":"eeb30e633a6de639080fba0d8e66eeb34f07f7fdbd8d14a68750099d9b6807b1","prompt":{"docstring":"A smooth continuity equation satisfies the guarded classical continuity equation.","context":[]}},{"id":"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-empty-a2","task_id":"p49:FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation","arm":"empty","round":1,"attempt":2,"prompt_id":"8dbd893165c8a258b1e3d7ddca9aa48fe867a5bd01b27e84d2b387b753acbeda","prompt":{"docstring":"A smooth continuity equation satisfies the guarded classical continuity equation.","context":[]}},{"id":"e3-HasDerivAt.comp_hasGradientAt-empty-a1","task_id":"p49:HasDerivAt.comp_hasGradientAt","arm":"empty","round":1,"attempt":1,"prompt_id":"9d2ff90e6b49e7b5cfc3ff5946ebd5428ff05c21e71ecb77b39df808ac80871f","prompt":{"docstring":"The gradient of `y \\u21a6 \\u03c6 (f y)` is `\\u03c6\'` times the gradient of `f`, for `\\u03c6\'` the derivative of `\\u03c6` at `f x`.","context":[]}},{"id":"e3-HasDerivAt.comp_hasGradientAt-empty-a2","task_id":"p49:HasDerivAt.comp_hasGradientAt","arm":"empty","round":1,"attempt":2,"prompt_id":"7d0bff3caad0bb95ff2f90a8d4e34b46f97c4fe7f96a8b36305c7c4996e127d4","prompt":{"docstring":"The gradient of `y \\u21a6 \\u03c6 (f y)` is `\\u03c6\'` times the gradient of `f`, for `\\u03c6\'` the derivative of `\\u03c6` at `f x`.","context":[]}},{"id":"e3-HasGradientAt.add-empty-a1","task_id":"p49:HasGradientAt.add","arm":"empty","round":1,"attempt":1,"prompt_id":"ba66dafb2158740a9234d12fda00cf103f9810ddeda9a98637ab7d3cff0e074c","prompt":{"docstring":"The gradient of a sum is the sum of the gradients.","context":[]}},{"id":"e3-HasGradientAt.add-empty-a2","task_id":"p49:HasGradientAt.add","arm":"empty","round":1,"attempt":2,"prompt_id":"469067cfc5187a7db160e30cb30ec0c15e75adb770592547d3007be02931c55d","prompt":{"docstring":"The gradient of a sum is the sum of the gradients.","context":[]}},{"id":"e3-HasGradientAt.const_mul-empty-a1","task_id":"p49:HasGradientAt.const_mul","arm":"empty","round":1,"attempt":1,"prompt_id":"536d61a3d1ca463f13c0a11e4c5cbcd25f00ef52cf422ec5c3d8bbbd7ba78232","prompt":{"docstring":"The gradient of a constant multiple is the constant multiple of the gradient.","context":[]}},{"id":"e3-HasGradientAt.const_mul-empty-a2","task_id":"p49:HasGradientAt.const_mul","arm":"empty","round":1,"attempt":2,"prompt_id":"5f79f0b8f8420a8b5d53b0a84c55d738290741528fd76e5c3a346657a00883e7","prompt":{"docstring":"The gradient of a constant multiple is the constant multiple of the gradient.","context":[]}},{"id":"e3-HasGradientAt.mul-empty-a1","task_id":"p49:HasGradientAt.mul","arm":"empty","round":1,"attempt":1,"prompt_id":"e94ed6f6bb34e7a380cfe256c8557236e3c6ef1bad87a7be364220ee2d3e4e0d","prompt":{"docstring":"The gradient of a product is given by the Leibniz rule.","context":[]}},{"id":"e3-HasGradientAt.mul-empty-a2","task_id":"p49:HasGradientAt.mul","arm":"empty","round":1,"attempt":2,"prompt_id":"865d71c7391f82c0933b1325a3a3cba72220a672b89b0e577c52e63bed0ee0b5","prompt":{"docstring":"The gradient of a product is given by the Leibniz rule.","context":[]}},{"id":"e3-HasGradientAt.sub-empty-a1","task_id":"p49:HasGradientAt.sub","arm":"empty","round":1,"attempt":1,"prompt_id":"d510237ff01e8b12084c24595ccbb006a4238e33882093578ac61e1ab7dcba1f","prompt":{"docstring":"The gradient of a difference is the difference of the gradients.","context":[]}},{"id":"e3-HasGradientAt.sub-empty-a2","task_id":"p49:HasGradientAt.sub","arm":"empty","round":1,"attempt":2,"prompt_id":"19032f4844371924b7947a79cb67d9b4b9ba589d3144a2086df59b9782eb4940","prompt":{"docstring":"The gradient of a difference is the difference of the gradients.","context":[]}},{"id":"e3-gradient_add-empty-a1","task_id":"p49:gradient_add","arm":"empty","round":1,"attempt":1,"prompt_id":"3624a2062af49c2882638b398c9f0ad9af44a90f6626976db42dd310b1ed6587","prompt":{"docstring":"The gradient of a sum of differentiable functions is the sum of their gradients.","context":[]}},{"id":"e3-gradient_add-empty-a2","task_id":"p49:gradient_add","arm":"empty","round":1,"attempt":2,"prompt_id":"90cd8d6c6ac1cb6b7e9f7584aded2731dfed10ed96890dc11fc85f0ebf241631","prompt":{"docstring":"The gradient of a sum of differentiable functions is the sum of their gradients.","context":[]}},{"id":"e3-gradient_add_const-empty-a1","task_id":"p49:gradient_add_const","arm":"empty","round":1,"attempt":1,"prompt_id":"43d69a8233f83ce7d266b8b8585729264a7af44fe8491d1a948a2955450ac242","prompt":{"docstring":"Adding a constant to a function does not change its gradient.","context":[]}},{"id":"e3-gradient_add_const-empty-a2","task_id":"p49:gradient_add_const","arm":"empty","round":1,"attempt":2,"prompt_id":"e48e4407d4de3d7a059ebecf9efcc69f8b7ca50dfe79b218875f2ecc70d4c5c7","prompt":{"docstring":"Adding a constant to a function does not change its gradient.","context":[]}},{"id":"e3-gradient_const_mul-empty-a1","task_id":"p49:gradient_const_mul","arm":"empty","round":1,"attempt":1,"prompt_id":"6b1a6688d2a41a550db8268d8c088e7f0317b9adec76d5923dbbb0d0cd89064a","prompt":{"docstring":"The gradient of a constant multiple of a differentiable function is the constant multiple of the gradient.","context":[]}},{"id":"e3-gradient_const_mul-empty-a2","task_id":"p49:gradient_const_mul","arm":"empty","round":1,"attempt":2,"prompt_id":"eb4a40680a330edabb593168ef7723931c23b961fa7bbec6342914ca6c899cec","prompt":{"docstring":"The gradient of a constant multiple of a differentiable function is the constant multiple of the gradient.","context":[]}},{"id":"e3-gradient_coord-empty-a1","task_id":"p49:gradient_coord","arm":"empty","round":1,"attempt":1,"prompt_id":"48dbe1e6632a05ee180b70a50b52820308a79739f39da82fd573996d5c501d90","prompt":{"docstring":"The gradient of the `i`-th coordinate functional on Euclidean space is the `i`-th basis vector.","context":[]}},{"id":"e3-gradient_coord-empty-a2","task_id":"p49:gradient_coord","arm":"empty","round":1,"attempt":2,"prompt_id":"d512437f4ee37bbfde202c0688c9393952bdc3ea63d61ca7a80d64673f13a15c","prompt":{"docstring":"The gradient of the `i`-th coordinate functional on Euclidean space is the `i`-th basis vector.","context":[]}},{"id":"e3-hasGradientAt_coord-empty-a1","task_id":"p49:hasGradientAt_coord","arm":"empty","round":1,"attempt":1,"prompt_id":"f1a806157f2ba595a3977a8797973a45951cf570c2d2a960a01db69b0d3a9030","prompt":{"docstring":"The gradient of the `i`-th coordinate functional on Euclidean space is the `i`-th basis vector.","context":[]}},{"id":"e3-hasGradientAt_coord-empty-a2","task_id":"p49:hasGradientAt_coord","arm":"empty","round":1,"attempt":2,"prompt_id":"0880609a2411bd3b76ae06ffce0462e5dbaf8d22b48354e7966e71182487364c","prompt":{"docstring":"The gradient of the `i`-th coordinate functional on Euclidean space is the `i`-th basis vector.","context":[]}},{"id":"e3-hasGradientAt_norm-empty-a1","task_id":"p49:hasGradientAt_norm","arm":"empty","round":1,"attempt":1,"prompt_id":"e3165204f1abdbaa057b36b7b4101b58dedb624c332d3f6c297104e1f606bd20","prompt":{"docstring":"Away from the origin, the gradient of the norm is the unit vector `\\u2016x\\u2016\\u207b\\u00b9 \\u2022 x`.","context":[]}},{"id":"e3-hasGradientAt_norm-empty-a2","task_id":"p49:hasGradientAt_norm","arm":"empty","round":1,"attempt":2,"prompt_id":"d828d18ff87a17f9e8f3155d2db6a989b24ebd0e1af89de6abf4f3097908bbc4","prompt":{"docstring":"Away from the origin, the gradient of the norm is the unit vector `\\u2016x\\u2016\\u207b\\u00b9 \\u2022 x`.","context":[]}},{"id":"e3-deriv_fderiv_apply_comm-empty-a1","task_id":"p49:deriv_fderiv_apply_comm","arm":"empty","round":1,"attempt":1,"prompt_id":"401851334983017b86ed21c9724efde06aa5aef4c1e4f374a03f65f627684c58","prompt":{"docstring":"Mixed partial derivatives of a two-parameter family, `C\\u00b2` at the point, commute.","context":[]}},{"id":"e3-deriv_fderiv_apply_comm-empty-a2","task_id":"p49:deriv_fderiv_apply_comm","arm":"empty","round":1,"attempt":2,"prompt_id":"e7c485bad50affe494cd43d1db7d1cf44f42117b4b13296850d6784aa3090270","prompt":{"docstring":"Mixed partial derivatives of a two-parameter family, `C\\u00b2` at the point, commute.","context":[]}},{"id":"e3-Module.Basis.eq_coordPairing-empty-a1","task_id":"p49:Module.Basis.eq_coordPairing","arm":"empty","round":1,"attempt":1,"prompt_id":"aa96662bcc841c4e79bd5b52cc9b89b4f783bc08da5f4b713c7afb8f9a3fec43","prompt":{"docstring":"A pairing for which the two bases are dual is the coordinate pairing.","context":[]}},{"id":"e3-Module.Basis.eq_coordPairing-empty-a2","task_id":"p49:Module.Basis.eq_coordPairing","arm":"empty","round":1,"attempt":2,"prompt_id":"d88277a26af8b71c86ce7864561a3d05563756f37c0806aea91097f4524ee8c1","prompt":{"docstring":"A pairing for which the two bases are dual is the coordinate pairing.","context":[]}},{"id":"e3-Module.Basis.isPerfPair_coordPairing-empty-a1","task_id":"p49:Module.Basis.isPerfPair_coordPairing","arm":"empty","round":1,"attempt":1,"prompt_id":"c67b047619c39952540c1912cad000bc13b5ec34cd6e384e06be47d86aa26616","prompt":{"docstring":"The coordinate pairing of two bases with the same labels is a perfect pairing.","context":[]}},{"id":"e3-Module.Basis.isPerfPair_coordPairing-empty-a2","task_id":"p49:Module.Basis.isPerfPair_coordPairing","arm":"empty","round":1,"attempt":2,"prompt_id":"d59eea7cef3e27eacf859b45fd2868e095cb3ceadd7de6c88087ec446382c9e7","prompt":{"docstring":"The coordinate pairing of two bases with the same labels is a perfect pairing.","context":[]}},{"id":"e3-UnitaryOneParameterGroup.generator_isSelfAdjoint-empty-a1","task_id":"p49:UnitaryOneParameterGroup.generator_isSelfAdjoint","arm":"empty","round":1,"attempt":1,"prompt_id":"da1a0cfb8261df9448a21157631634d0657d427d735a7c41da139d162fd87ae8","prompt":{"docstring":"The generator of a unitary one-parameter group is self-adjoint.","context":[]}},{"id":"e3-UnitaryOneParameterGroup.generator_isSelfAdjoint-empty-a2","task_id":"p49:UnitaryOneParameterGroup.generator_isSelfAdjoint","arm":"empty","round":1,"attempt":2,"prompt_id":"fa9bc68c24eec5ed926a511769f000177b63a374a0dad42ee64b593ee734a093","prompt":{"docstring":"The generator of a unitary one-parameter group is self-adjoint.","context":[]}},{"id":"e3-SULieAlgebra.commute_of_forall_commute_val-empty-a1","task_id":"p49:SULieAlgebra.commute_of_forall_commute_val","arm":"empty","round":1,"attempt":1,"prompt_id":"1e4fdbf97bd9e7860f2ad6128557ad8f45aa186b17d1ef1f6df7b50d52479957","prompt":{"docstring":"A matrix commuting with every element of `su(n)` commutes with every matrix: it commutes with the traceless matrices, which `su(n)` spans over `\\u2102`, and with the identity.","context":[]}},{"id":"e3-SULieAlgebra.commute_of_forall_commute_val-empty-a2","task_id":"p49:SULieAlgebra.commute_of_forall_commute_val","arm":"empty","round":1,"attempt":2,"prompt_id":"b26fb066ca13e3806ab8ab13e4560a563db23a6c1f7e3a15c435f8eccc6e0fc4","prompt":{"docstring":"A matrix commuting with every element of `su(n)` commutes with every matrix: it commutes with the traceless matrices, which `su(n)` spans over `\\u2102`, and with the identity.","context":[]}},{"id":"e3-SULieAlgebra.finrank_complexification-empty-a1","task_id":"p49:SULieAlgebra.finrank_complexification","arm":"empty","round":1,"attempt":1,"prompt_id":"bb7acca7fc2fd7927bc9e7ff7fb22a5b19360d27437ef9c78dd75a45354fc77c","prompt":{"docstring":"The complexification `\\u2102 \\u2297[\\u211d] su(n)` has complex dimension `n\\u00b2 - 1`: it is the traceless matrices, and the trace is onto for `0 < n`.","context":[]}},{"id":"e3-SULieAlgebra.finrank_complexification-empty-a2","task_id":"p49:SULieAlgebra.finrank_complexification","arm":"empty","round":1,"attempt":2,"prompt_id":"9316d94e448a6d8e90eb3f4a209ca5b442c07924452473075522fbe1262be7f0","prompt":{"docstring":"The complexification `\\u2102 \\u2297[\\u211d] su(n)` has complex dimension `n\\u00b2 - 1`: it is the traceless matrices, and the trace is onto for `0 < n`.","context":[]}},{"id":"e3-SULieAlgebra.finrank_eq-empty-a1","task_id":"p49:SULieAlgebra.finrank_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"a1ef129992e79d19382a24f9ec20ca4ea37925ead220db78390100f8c8735960","prompt":{"docstring":"`su(n)` has real dimension `n\\u00b2 - 1`, the dimension of its complexification.","context":[]}},{"id":"e3-SULieAlgebra.finrank_eq-empty-a2","task_id":"p49:SULieAlgebra.finrank_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"e619e570e0ba09f426a026d74843b47f674c51f3897d97dfb6478f86c2144a66","prompt":{"docstring":"`su(n)` has real dimension `n\\u00b2 - 1`, the dimension of its complexification.","context":[]}},{"id":"e3-SULieAlgebra.range_toMatrix\\u2102-empty-a1","task_id":"p49:SULieAlgebra.range_toMatrix\\u2102","arm":"empty","round":1,"attempt":1,"prompt_id":"fb720590da05c78fad3ca35be9d74aeaff974b05a0fe2b800bfca41592ff39e6","prompt":{"docstring":"The matrices of elements of the complexification are exactly the traceless matrices.","context":[]}},{"id":"e3-SULieAlgebra.range_toMatrix\\u2102-empty-a2","task_id":"p49:SULieAlgebra.range_toMatrix\\u2102","arm":"empty","round":1,"attempt":2,"prompt_id":"617c8d46c16a9450501daf0bca075c4cae8d5888e212802c13fbaa375752ea83","prompt":{"docstring":"The matrices of elements of the complexification are exactly the traceless matrices.","context":[]}},{"id":"e3-SULieAlgebra.submodule_eq_top_of_single\\u2102_mem_of_diagDiff\\u2102_mem-empty-a1","task_id":"p49:SULieAlgebra.submodule_eq_top_of_single\\u2102_mem_of_diagDiff\\u2102_mem","arm":"empty","round":1,"attempt":1,"prompt_id":"991f9b12e27f416dface7477db67d16e5dc51985017877b4ce79984efa45be61","prompt":{"docstring":"A submodule of the complexification containing every element supported at a single off-diagonal entry, and every difference of two diagonal entries, is everything.","context":[]}},{"id":"e3-SULieAlgebra.submodule_eq_top_of_single\\u2102_mem_of_diagDiff\\u2102_mem-empty-a2","task_id":"p49:SULieAlgebra.submodule_eq_top_of_single\\u2102_mem_of_diagDiff\\u2102_mem","arm":"empty","round":1,"attempt":2,"prompt_id":"5ffd13ea16fd6eeff9d53edcebf0dc622f7acde06f9553ed6f3773bc195f6c4d","prompt":{"docstring":"A submodule of the complexification containing every element supported at a single off-diagonal entry, and every difference of two diagonal entries, is everything.","context":[]}},{"id":"e3-SULieAlgebra.toMatrix\\u2102_lie-empty-a1","task_id":"p49:SULieAlgebra.toMatrix\\u2102_lie","arm":"empty","round":1,"attempt":1,"prompt_id":"cea18bec160d355258b0a5e10a88307c43712f06bd24caf68900a07fd240d5fd","prompt":{"docstring":"The matrix of a bracket is `i` times the commutator of the matrices, `[A, B] \\u21a6 i (A B - B A)`, as in `su(n)` itself.","context":[]}},{"id":"e3-SULieAlgebra.toMatrix\\u2102_lie-empty-a2","task_id":"p49:SULieAlgebra.toMatrix\\u2102_lie","arm":"empty","round":1,"attempt":2,"prompt_id":"ee10d305b134b595c29c9cb45175bd6547200383064f447a6640727232a2cc31","prompt":{"docstring":"The matrix of a bracket is `i` times the commutator of the matrices, `[A, B] \\u21a6 i (A B - B A)`, as in `su(n)` itself.","context":[]}},{"id":"e3-SULieAlgebra.trace_toMatrix\\u2102-empty-a1","task_id":"p49:SULieAlgebra.trace_toMatrix\\u2102","arm":"empty","round":1,"attempt":1,"prompt_id":"2ec379139696b05adff6992efceebc91325db01c5c949ebedff8a0b2996612d9","prompt":{"docstring":"The underlying matrix of an element of the complexification is traceless.","context":[]}},{"id":"e3-SULieAlgebra.trace_toMatrix\\u2102-empty-a2","task_id":"p49:SULieAlgebra.trace_toMatrix\\u2102","arm":"empty","round":1,"attempt":2,"prompt_id":"a8d5763dcd413c5eca1010a27ff2ec82fa63836aa15922ba9ac12cd3cbdf4249","prompt":{"docstring":"The underlying matrix of an element of the complexification is traceless.","context":[]}},{"id":"e3-InnerProductSpace.gaussianExpMul_apply-empty-a1","task_id":"p49:InnerProductSpace.gaussianExpMul_apply","arm":"empty","round":1,"attempt":1,"prompt_id":"4f6b5c4c642fce2ef19ebb5d7b4cc3603b258b7467d1d849a85fb351f45ea87f","prompt":{"docstring":"Evaluation of the bundled product agrees with pointwise multiplication by the exponential.","context":[]}},{"id":"e3-InnerProductSpace.gaussianExpMul_apply-empty-a2","task_id":"p49:InnerProductSpace.gaussianExpMul_apply","arm":"empty","round":1,"attempt":2,"prompt_id":"8af40feb03194d849a1c1da26fe61c6361b3a4a61aa3f20f060727042a1a5611","prompt":{"docstring":"Evaluation of the bundled product agrees with pointwise multiplication by the exponential.","context":[]}},{"id":"e3-Tensor.Color.dual_dual-empty-a1","task_id":"p49:Tensor.Color.dual_dual","arm":"empty","round":1,"attempt":1,"prompt_id":"2fa71bcb25a32cb7e4f13768d2b07c9167d6a98515f080867c496b923a2313e0","prompt":{"docstring":"Taking the dual twice gives back the color.","context":[]}},{"id":"e3-Tensor.Color.dual_dual-empty-a2","task_id":"p49:Tensor.Color.dual_dual","arm":"empty","round":1,"attempt":2,"prompt_id":"d7f7e6b45c60d1e032812a4e96edb39564b8abe3adfa98e48d4c6078248d32df","prompt":{"docstring":"Taking the dual twice gives back the color.","context":[]}},{"id":"e3-CKMMatrix.cRow_normalized-empty-a1","task_id":"p49:CKMMatrix.cRow_normalized","arm":"empty","round":1,"attempt":1,"prompt_id":"ab842796d4d21720b0c5ff91df340c2c648c75268a78ed0a4a315935d8b79406","prompt":{"docstring":"The charm-quark row of the CKM matrix is normalized to `1`.","context":[]}},{"id":"e3-CKMMatrix.cRow_normalized-empty-a2","task_id":"p49:CKMMatrix.cRow_normalized","arm":"empty","round":1,"attempt":2,"prompt_id":"d47d015ebf06c53197b0aaf83060cf5a22c371a07dd220e55636fccc27fd0072","prompt":{"docstring":"The charm-quark row of the CKM matrix is normalized to `1`.","context":[]}},{"id":"e3-CKMMatrix.cRow_tRow_orthog-empty-a1","task_id":"p49:CKMMatrix.cRow_tRow_orthog","arm":"empty","round":1,"attempt":1,"prompt_id":"2711457fbb55f3acbe1f9d38590b801eee11a1f68f91f34a1057d141c4b7ab38","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[]}},{"id":"e3-CKMMatrix.cRow_tRow_orthog-empty-a2","task_id":"p49:CKMMatrix.cRow_tRow_orthog","arm":"empty","round":1,"attempt":2,"prompt_id":"446039056ca90e0c687e71d95bb99b918c057cb3c2ed4125817a4c10051f66d4","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[]}},{"id":"e3-CKMMatrix.cRow_uRow_orthog-empty-a1","task_id":"p49:CKMMatrix.cRow_uRow_orthog","arm":"empty","round":1,"attempt":1,"prompt_id":"e976da9d629f12e5256ad0f937feae5a7527268c0c1ddc9dcd936cdb864ade7a","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[]}},{"id":"e3-CKMMatrix.cRow_uRow_orthog-empty-a2","task_id":"p49:CKMMatrix.cRow_uRow_orthog","arm":"empty","round":1,"attempt":2,"prompt_id":"05c10b29c5810324c5575f07835f7dfc7fa58e58bdc43e903d8cba312ff575c4","prompt":{"docstring":"The charm-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[]}},{"id":"e3-CKMMatrix.rows_linearly_independent-empty-a1","task_id":"p49:CKMMatrix.rows_linearly_independent","arm":"empty","round":1,"attempt":1,"prompt_id":"7ea5b61d941dbacc31db14e50a87f737b1c86bd61441270cd5ec24453074b131","prompt":{"docstring":"The rows of a CKM matrix are linearly independent.","context":[]}},{"id":"e3-CKMMatrix.rows_linearly_independent-empty-a2","task_id":"p49:CKMMatrix.rows_linearly_independent","arm":"empty","round":1,"attempt":2,"prompt_id":"8462a830a92e94299117d2146e14ef039695cf6a9f1a0ae2d55e93b7996b8b32","prompt":{"docstring":"The rows of a CKM matrix are linearly independent.","context":[]}},{"id":"e3-CKMMatrix.tRow_cRow_orthog-empty-a1","task_id":"p49:CKMMatrix.tRow_cRow_orthog","arm":"empty","round":1,"attempt":1,"prompt_id":"68996c33e31719beaa1e5284050860a85be0eb5ef6866d492eca318ab34196f4","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[]}},{"id":"e3-CKMMatrix.tRow_cRow_orthog-empty-a2","task_id":"p49:CKMMatrix.tRow_cRow_orthog","arm":"empty","round":1,"attempt":2,"prompt_id":"1eebfc1a5afbe50cfe0282d53a03919c8441f69066072d6e578aa315312fd804","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[]}},{"id":"e3-CKMMatrix.tRow_normalized-empty-a1","task_id":"p49:CKMMatrix.tRow_normalized","arm":"empty","round":1,"attempt":1,"prompt_id":"e262bfd4c287e3cc3c80f9bc93c18dc5cf01f7cc715795739795c37b7aca7e86","prompt":{"docstring":"The top-quark row of the CKM matrix is normalized to `1`.","context":[]}},{"id":"e3-CKMMatrix.tRow_normalized-empty-a2","task_id":"p49:CKMMatrix.tRow_normalized","arm":"empty","round":1,"attempt":2,"prompt_id":"f310eb3cdf4f57b7e3d4c7b573f4fa9847614eff14338d7226e0d3880674db98","prompt":{"docstring":"The top-quark row of the CKM matrix is normalized to `1`.","context":[]}},{"id":"e3-CKMMatrix.tRow_uRow_orthog-empty-a1","task_id":"p49:CKMMatrix.tRow_uRow_orthog","arm":"empty","round":1,"attempt":1,"prompt_id":"d21a0cd9182ea24632584033a092506986adf81d884f2a9dc7aafb73afed6539","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[]}},{"id":"e3-CKMMatrix.tRow_uRow_orthog-empty-a2","task_id":"p49:CKMMatrix.tRow_uRow_orthog","arm":"empty","round":1,"attempt":2,"prompt_id":"65695c124a3fb4a54a541913ff50dd4843fc2d931aee1aa9709f0cce4281db5a","prompt":{"docstring":"The top-quark row of the CKM matrix is orthogonal to the up-quark row.","context":[]}},{"id":"e3-CKMMatrix.uRow_cRow_orthog-empty-a1","task_id":"p49:CKMMatrix.uRow_cRow_orthog","arm":"empty","round":1,"attempt":1,"prompt_id":"dd5cadf8746d7c15e882eb4d71e471b20d09f9f02a42af52b3550bfb610d811c","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[]}},{"id":"e3-CKMMatrix.uRow_cRow_orthog-empty-a2","task_id":"p49:CKMMatrix.uRow_cRow_orthog","arm":"empty","round":1,"attempt":2,"prompt_id":"978aa97ba2b5cfe6b9fc78fd43fd859fd98c393a07a06a0653ad2bc637e49657","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the charm-quark row.","context":[]}},{"id":"e3-CKMMatrix.uRow_normalized-empty-a1","task_id":"p49:CKMMatrix.uRow_normalized","arm":"empty","round":1,"attempt":1,"prompt_id":"e8c0ef6dc0ddcb236d596a6e1f23251591a5aa3fb132ef2de4f4414a70b289b0","prompt":{"docstring":"The up-quark row of the CKM matrix is normalized to `1`.","context":[]}},{"id":"e3-CKMMatrix.uRow_normalized-empty-a2","task_id":"p49:CKMMatrix.uRow_normalized","arm":"empty","round":1,"attempt":2,"prompt_id":"3ea37cd0691f2839c185412a1177826506c6e7469cd26d4a5f1cf748bcf116e3","prompt":{"docstring":"The up-quark row of the CKM matrix is normalized to `1`.","context":[]}},{"id":"e3-CKMMatrix.uRow_tRow_orthog-empty-a1","task_id":"p49:CKMMatrix.uRow_tRow_orthog","arm":"empty","round":1,"attempt":1,"prompt_id":"e26ff35d0a5518b158140503999fa99abd988292e0f1c797e7292a0654e7a5b7","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[]}},{"id":"e3-CKMMatrix.uRow_tRow_orthog-empty-a2","task_id":"p49:CKMMatrix.uRow_tRow_orthog","arm":"empty","round":1,"attempt":2,"prompt_id":"9bc31a1f54fb1d9e8393a5366313ec28b4766401e36098021786b45bc01b1085","prompt":{"docstring":"The up-quark row of the CKM matrix is orthogonal to the top-quark row.","context":[]}},{"id":"e3-diagPhaseShift_coe_matrix-empty-a1","task_id":"p49:diagPhaseShift_coe_matrix","arm":"empty","round":1,"attempt":1,"prompt_id":"0ae459a05fae1af47632f14d9d82f0ce70ecdcf229e3eda301f03e369290ffea","prompt":{"docstring":"The underlying matrix of the phase-shift element of the unitary group is the phase-shift matrix.","context":[]}},{"id":"e3-diagPhaseShift_coe_matrix-empty-a2","task_id":"p49:diagPhaseShift_coe_matrix","arm":"empty","round":1,"attempt":2,"prompt_id":"fe29928a6b97664252dab0c1ca8159a2b219ca58f5df8cd5cb8f1021f9187fc1","prompt":{"docstring":"The underlying matrix of the phase-shift element of the unitary group is the phase-shift matrix.","context":[]}},{"id":"e3-diagPhase_mul-empty-a1","task_id":"p49:diagPhase_mul","arm":"empty","round":1,"attempt":1,"prompt_id":"28ff12c52c2e25f2a146acfdd394af4ec60abf7f4bf3fafc47fc388d0d581e98","prompt":{"docstring":"lemma stating that multiplying two phase matrices is equivalent to adding the phases","context":[]}},{"id":"e3-diagPhase_mul-empty-a2","task_id":"p49:diagPhase_mul","arm":"empty","round":1,"attempt":2,"prompt_id":"a67eb6b8d4cc53d9cafeca28b3c638141d80e6a501e19aa66d92444c7ef5d69a","prompt":{"docstring":"lemma stating that multiplying two phase matrices is equivalent to adding the phases","context":[]}},{"id":"e3-diagPhase_zero-empty-a1","task_id":"p49:diagPhase_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"cdac491d571f190cf88a123d966b78e7513fedf334941d9fa6b3dccd583012de","prompt":{"docstring":"lemma stating that the diagonal phase matrix with all zeros is the identity matrix","context":[]}},{"id":"e3-diagPhase_zero-empty-a2","task_id":"p49:diagPhase_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"aa094309fef68f2b691c63f66aa6d9b10a4e16d0332ae2238cd76ee2918720e9","prompt":{"docstring":"lemma stating that the diagonal phase matrix with all zeros is the identity matrix","context":[]}},{"id":"e3-SM.SMNoGrav.One.accGravSatisfied-empty-a1","task_id":"p49:SM.SMNoGrav.One.accGravSatisfied","arm":"empty","round":1,"attempt":1,"prompt_id":"0d92ef7c1e898519b43bb1e7868d90340cd2d26d599ab3b88b8e9ba6a38273d3","prompt":{"docstring":"Any solution to the 1-family ACCs without gravity satisfies the gravitational ACC.","context":[]}},{"id":"e3-SM.SMNoGrav.One.accGravSatisfied-empty-a2","task_id":"p49:SM.SMNoGrav.One.accGravSatisfied","arm":"empty","round":1,"attempt":2,"prompt_id":"a8b06ba807b9a59ddb535344b5751eab5729f2d332af07d502df1b67ef3e383a","prompt":{"docstring":"Any solution to the 1-family ACCs without gravity satisfies the gravitational ACC.","context":[]}},{"id":"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq-empty-a1","task_id":"p49:StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"e3a98422d1be131e52ba55cafcbdc77009535893d68cf8b5a4da8f29a08a705b","prompt":{"docstring":"An invariant potential is equal on Higgs vectors with identical norms.","context":[]}},{"id":"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq-empty-a2","task_id":"p49:StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"07fd2b86f27bdcd3e332b5b60a77f3de619227cc6914776802043eee19bedfd2","prompt":{"docstring":"An invariant potential is equal on Higgs vectors with identical norms.","context":[]}},{"id":"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits-empty-a1","task_id":"p49:StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits","arm":"empty","round":1,"attempt":1,"prompt_id":"a03efefce3e64d3cb568344e35c463c1efd04ff3548f4da9ed05fd64080978d0","prompt":{"docstring":"An invariant potential is equal on gauge orbits.","context":[]}},{"id":"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits-empty-a2","task_id":"p49:StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits","arm":"empty","round":1,"attempt":2,"prompt_id":"41abfaf2b7cd76a0600740c9a7aea96e6d6aeca52e497ab642db61e332927553","prompt":{"docstring":"An invariant potential is equal on gauge orbits.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq-empty-a1","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"63e7a739eaaee80af345174e0e83704a2515fcbf8b9a24cf3c8dba03a3fe2bc9","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2085` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq-empty-a2","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"376abdf8aacdcfbd2b262d48e9b49f5887434ecadb6b5c9c62a37f042dfcbafc","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2085` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq-empty-a1","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"9f3025a59d2d64ed7e2f67374d2dcaa7c405e9aa56f45635bcc64f52c571a7b0","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2081` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq-empty-a2","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"159e156edcf4390b9630d6744dcdef3fd210766c4f830f694ef958756e691773","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2081` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq-empty-a1","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"6abe949766fbce7368ecf5bd7c6ac639a11d1859eabe1fdacc33c9c52b820d99","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2083` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq-empty-a2","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"167c144687b173c701279a29ebd8669dc67c1fb2eed603c68861b716834bb5b0","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2083` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq-empty-a1","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"2556175219206dc8cbaed55d03366c479a53944b4a8b0f0e7d558f8e824766c1","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2082` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq-empty-a2","task_id":"p49:SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"36ff2abb4ea35767346c0c710f7b5d7854548d94005186449f700910394b147b","prompt":{"docstring":"This lemma corresponds to the statement that there are no choices of `\\u2124\\u2082` representations which give a phenomenologically viable theory.","context":[]}},{"id":"e3-ACCSystem.Hom.commute-empty-a1","task_id":"p49:ACCSystem.Hom.commute","arm":"empty","round":1,"attempt":1,"prompt_id":"ff22a3fbbd416db7bca169751779370530ecd303fb898af8764795592d8ea2ef","prompt":{"docstring":"The condition that the map commutes with the relevant inclusions.","context":[]}},{"id":"e3-ACCSystem.Hom.commute-empty-a2","task_id":"p49:ACCSystem.Hom.commute","arm":"empty","round":1,"attempt":2,"prompt_id":"58618afa9531cac60bd9a833c21b2789d469765d0b862c7691c1736fe606fd73","prompt":{"docstring":"The condition that the map commutes with the relevant inclusions.","context":[]}},{"id":"e3-ACCSystem.Sols.cubicSol-empty-a1","task_id":"p49:ACCSystem.Sols.cubicSol","arm":"empty","round":1,"attempt":1,"prompt_id":"9048bce650e75962e2b8e5589526e67f53fb396a5491b00a6a9e1ff9c2ed8a6a","prompt":{"docstring":"The condition that the charge satisfies the cubic ACC.","context":[]}},{"id":"e3-ACCSystem.Sols.cubicSol-empty-a2","task_id":"p49:ACCSystem.Sols.cubicSol","arm":"empty","round":1,"attempt":2,"prompt_id":"66789620a1e27a7e8d90579b53f7de24a3cd7d9f130efff0e6e5d0bc0246248f","prompt":{"docstring":"The condition that the charge satisfies the cubic ACC.","context":[]}},{"id":"e3-ACCSystem.Sols.ext-empty-a1","task_id":"p49:ACCSystem.Sols.ext","arm":"empty","round":1,"attempt":1,"prompt_id":"8549fd862b443f0703137723c33a88d260f93e57305538704db2d5320cd21d72","prompt":{"docstring":"Two solutions are equal if the underlying charges are equal.","context":[]}},{"id":"e3-ACCSystem.Sols.ext-empty-a2","task_id":"p49:ACCSystem.Sols.ext","arm":"empty","round":1,"attempt":2,"prompt_id":"6c71fd0a67ce7c5d30c57a5225519173d6b4ff2996782f9bdd178535a0cd3107","prompt":{"docstring":"Two solutions are equal if the underlying charges are equal.","context":[]}},{"id":"e3-ACCSystemLinear.LinSols.ext-empty-a1","task_id":"p49:ACCSystemLinear.LinSols.ext","arm":"empty","round":1,"attempt":1,"prompt_id":"6744fb6b632580e3a8f29748f50e94e9fc68cc30ea3a773c4c5e98df1ae258af","prompt":{"docstring":"Two solutions are equal if the underlying charges are equal.","context":[]}},{"id":"e3-ACCSystemLinear.LinSols.ext-empty-a2","task_id":"p49:ACCSystemLinear.LinSols.ext","arm":"empty","round":1,"attempt":2,"prompt_id":"c158673a0a85de7d710601b204a04090e171ce1e98d0f575b1572b3e9daeb127","prompt":{"docstring":"Two solutions are equal if the underlying charges are equal.","context":[]}},{"id":"e3-ACCSystemLinear.LinSols.linearSol-empty-a1","task_id":"p49:ACCSystemLinear.LinSols.linearSol","arm":"empty","round":1,"attempt":1,"prompt_id":"c6d06b51fb618bde4576b2459bd1ab0b403faad1ba24ba3da4fc3badc7f06191","prompt":{"docstring":"The condition that the charge satisfies the linear ACCs.","context":[]}},{"id":"e3-ACCSystemLinear.LinSols.linearSol-empty-a2","task_id":"p49:ACCSystemLinear.LinSols.linearSol","arm":"empty","round":1,"attempt":2,"prompt_id":"56babda35aa6a3f1a69ce50532a4fa81133c29a0354cbbdcf0448a6502b3e6b9","prompt":{"docstring":"The condition that the charge satisfies the linear ACCs.","context":[]}},{"id":"e3-ACCSystemQuad.QuadSols.quadSol-empty-a1","task_id":"p49:ACCSystemQuad.QuadSols.quadSol","arm":"empty","round":1,"attempt":1,"prompt_id":"06f96750e78f6d79b1e18d633ff97f3f104f44d0e44a7f3b99458a626f7328e4","prompt":{"docstring":"The condition that the charge satisfies the quadratic ACCs.","context":[]}},{"id":"e3-ACCSystemQuad.QuadSols.quadSol-empty-a2","task_id":"p49:ACCSystemQuad.QuadSols.quadSol","arm":"empty","round":1,"attempt":2,"prompt_id":"4641031bd798a38807c5d212f872c60d7185bca5830d7a1fc3adebc849f81807","prompt":{"docstring":"The condition that the charge satisfies the quadratic ACCs.","context":[]}},{"id":"e3-LinearPMap.IsClosable.defectNumber_const-empty-a1","task_id":"p49:LinearPMap.IsClosable.defectNumber_const","arm":"empty","round":1,"attempt":1,"prompt_id":"5cdb6a24e00aab4bee7005f10378423f144e630e41573744eda4d285cdf85fb7","prompt":{"docstring":"The defect number is constant on each connected component of the regularity domain.","context":[]}},{"id":"e3-LinearPMap.IsClosable.defectNumber_const-empty-a2","task_id":"p49:LinearPMap.IsClosable.defectNumber_const","arm":"empty","round":1,"attempt":2,"prompt_id":"f369f23d0ad14df14a1cc713280f1e8f66609e70442d44ddf5d1d2b9cb4551e5","prompt":{"docstring":"The defect number is constant on each connected component of the regularity domain.","context":[]}},{"id":"e3-LinearPMap.IsClosed.resolventSet_eq-empty-a1","task_id":"p49:LinearPMap.IsClosed.resolventSet_eq","arm":"empty","round":1,"attempt":1,"prompt_id":"0dd46fc18436f760d58d4e95ed6c7cc9986ac8590af8ccda5aa39fec53e40d94","prompt":{"docstring":"For a closed operator the continuity of the resolvent is redundant in the definition of the resolvent set.","context":[]}},{"id":"e3-LinearPMap.IsClosed.resolventSet_eq-empty-a2","task_id":"p49:LinearPMap.IsClosed.resolventSet_eq","arm":"empty","round":1,"attempt":2,"prompt_id":"6c6c6bad19ad16e790b3ca49844ccb19fb41a6723550725469f817f8b77377fd","prompt":{"docstring":"For a closed operator the continuity of the resolvent is redundant in the definition of the resolvent set.","context":[]}},{"id":"e3-LinearPMap.IsClosed.resolventSet_eq\'-empty-a1","task_id":"p49:LinearPMap.IsClosed.resolventSet_eq\'","arm":"empty","round":1,"attempt":1,"prompt_id":"03ae4a5defea7a5db266dd8d3adba31b0238cce784aa4d0692fbed95386b827e","prompt":{"docstring":"For a closed operator the resolvent set consists of those regular points for which the defect number is zero.","context":[]}},{"id":"e3-LinearPMap.IsClosed.resolventSet_eq\'-empty-a2","task_id":"p49:LinearPMap.IsClosed.resolventSet_eq\'","arm":"empty","round":1,"attempt":2,"prompt_id":"6ed58d89c3609fe2d5a9c385bf3f6c91b93f25bc36863c9898bbb361e266e418","prompt":{"docstring":"For a closed operator the resolvent set consists of those regular points for which the defect number is zero.","context":[]}},{"id":"e3-LinearPMap.ball_subset_regularityDomain-empty-a1","task_id":"p49:LinearPMap.ball_subset_regularityDomain","arm":"empty","round":1,"attempt":1,"prompt_id":"eba660da30293cba987bbf24e82e9f473eeab1bc568bc57cb7a5e50dc085eac2","prompt":{"docstring":"The regularity domain of `T` contains open balls with radii controlled by the lower bounds.","context":[]}},{"id":"e3-LinearPMap.ball_subset_regularityDomain-empty-a2","task_id":"p49:LinearPMap.ball_subset_regularityDomain","arm":"empty","round":1,"attempt":2,"prompt_id":"eb3f3c03d9c32656110539ab1b6dc2a766e1262329a1c91618bcfbc117715192","prompt":{"docstring":"The regularity domain of `T` contains open balls with radii controlled by the lower bounds.","context":[]}},{"id":"e3-LinearPMap.mem_regularityDomain_iff-empty-a1","task_id":"p49:LinearPMap.mem_regularityDomain_iff","arm":"empty","round":1,"attempt":1,"prompt_id":"4d899dd8a93e8d62df6368f9d65e40b223eacd67efe573060a707a6edd7eadef","prompt":{"docstring":"`z` is a regular point for `T` iff `T - z \\u2022 1` has a continuous (equivalently, bounded) inverse.","context":[]}},{"id":"e3-LinearPMap.mem_regularityDomain_iff-empty-a2","task_id":"p49:LinearPMap.mem_regularityDomain_iff","arm":"empty","round":1,"attempt":2,"prompt_id":"724d515cd34a95ed88a82626269ece875f40c246e91346c28341308a73e6acd5","prompt":{"docstring":"`z` is a regular point for `T` iff `T - z \\u2022 1` has a continuous (equivalently, bounded) inverse.","context":[]}},{"id":"e3-LinearPMap.resolventSet_eq_empty-empty-a1","task_id":"p49:LinearPMap.resolventSet_eq_empty","arm":"empty","round":1,"attempt":1,"prompt_id":"4f8fbc6385288085f0ed4812ad6f698d8d07fe6312fe0220665fbb8a4b85c12b","prompt":{"docstring":"If an operator is not closed then its resolvent set is empty.","context":[]}},{"id":"e3-LinearPMap.resolventSet_eq_empty-empty-a2","task_id":"p49:LinearPMap.resolventSet_eq_empty","arm":"empty","round":1,"attempt":2,"prompt_id":"b498822d5b8b5a2b23470b0af15b74627c6dbd00ec4d0f09f2ddbdd34f55ac07","prompt":{"docstring":"If an operator is not closed then its resolvent set is empty.","context":[]}},{"id":"e3-LinearPMap.resolventSet_isOpen-empty-a1","task_id":"p49:LinearPMap.resolventSet_isOpen","arm":"empty","round":1,"attempt":1,"prompt_id":"01659c3439b7bf411c6b61e8b87de32e7f5a037c863c59f7bf2f8d7513b6bd4f","prompt":{"docstring":"The resolvent set is an open subset of \\u2102.","context":[]}},{"id":"e3-LinearPMap.resolventSet_isOpen-empty-a2","task_id":"p49:LinearPMap.resolventSet_isOpen","arm":"empty","round":1,"attempt":2,"prompt_id":"c97bd723cdf4d2a5f5f3dd07ea6387232519ad34c3a20e38dd1b20c196eb50bf","prompt":{"docstring":"The resolvent set is an open subset of \\u2102.","context":[]}},{"id":"e3-LinearPMap.spectrum_eq_univ-empty-a1","task_id":"p49:LinearPMap.spectrum_eq_univ","arm":"empty","round":1,"attempt":1,"prompt_id":"33143ee87c01b4505c336f0e105dd3945db83a668ad91dec434ee77b0ecc6f8c","prompt":{"docstring":"If an operator is not closed then its spectrum is all of \\u2102.","context":[]}},{"id":"e3-LinearPMap.spectrum_eq_univ-empty-a2","task_id":"p49:LinearPMap.spectrum_eq_univ","arm":"empty","round":1,"attempt":2,"prompt_id":"1c733a224f84394987d8cd07f6bd69a29f14eb63cde3b6e3d33bf51ae0f6a94b","prompt":{"docstring":"If an operator is not closed then its spectrum is all of \\u2102.","context":[]}},{"id":"e3-LinearPMap.inner_state_centered_eq_zero-empty-a1","task_id":"p49:LinearPMap.inner_state_centered_eq_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"83e6e98808e3a3836090507a2ddf8d039d7d3ec1e022e66b1183a6b7edf6566e","prompt":{"docstring":"For a unit vector and symmetric `T`, the centered vector is orthogonal to the state.","context":[]}},{"id":"e3-LinearPMap.inner_state_centered_eq_zero-empty-a2","task_id":"p49:LinearPMap.inner_state_centered_eq_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"be14607d36d7ab83692c8f4999f7dc0a253cdf769b085f2d9f35a7ad69ded248","prompt":{"docstring":"For a unit vector and symmetric `T`, the centered vector is orthogonal to the state.","context":[]}},{"id":"e3-LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero-empty-a1","task_id":"p49:LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"881de5256d540e69170a4ac7b8e4f24d44b81762ba6c19c59b8a7fefe82b7ca6","prompt":{"docstring":"Zero standard deviation is the same as a zero centered vector.","context":[]}},{"id":"e3-LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero-empty-a2","task_id":"p49:LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"a5a167015d7a5c3492a27218d4c9048eda43b8ed17a47e89f3b0f1b26bd67976","prompt":{"docstring":"Zero standard deviation is the same as a zero centered vector.","context":[]}},{"id":"e3-LinearPMap.standardDeviation_eq_zero_iff_isEigenvector-empty-a1","task_id":"p49:LinearPMap.standardDeviation_eq_zero_iff_isEigenvector","arm":"empty","round":1,"attempt":1,"prompt_id":"bdc0edc09fe0c09a660c64e412e65e7ec7336c162edc0c87212b4586a3a1cb07","prompt":{"docstring":"For `\\u2016\\u03c8\\u2016 = 1`, zero standard deviation iff the eigenvector condition holds.","context":[]}},{"id":"e3-LinearPMap.standardDeviation_eq_zero_iff_isEigenvector-empty-a2","task_id":"p49:LinearPMap.standardDeviation_eq_zero_iff_isEigenvector","arm":"empty","round":1,"attempt":2,"prompt_id":"381648d4658749856d242aababa954341828edd4fb998daec48d0ff2c00a024b","prompt":{"docstring":"For `\\u2016\\u03c8\\u2016 = 1`, zero standard deviation iff the eigenvector condition holds.","context":[]}},{"id":"e3-LinearPMap.variance_eq_centered_norm_sq-empty-a1","task_id":"p49:LinearPMap.variance_eq_centered_norm_sq","arm":"empty","round":1,"attempt":1,"prompt_id":"c80d4896981df455d3da10688271c63c9cebc0b14dc19ed3c86205ac9f619517","prompt":{"docstring":"The variance is the squared norm of the centered vector.","context":[]}},{"id":"e3-LinearPMap.variance_eq_centered_norm_sq-empty-a2","task_id":"p49:LinearPMap.variance_eq_centered_norm_sq","arm":"empty","round":1,"attempt":2,"prompt_id":"95b6676ffaf68a36812b13449ee586fdbcfa3de930f885be59b4512c2c85cbfe","prompt":{"docstring":"The variance is the squared norm of the centered vector.","context":[]}},{"id":"e3-LinearPMap.variance_eq_zero_iff_centered_eq_zero-empty-a1","task_id":"p49:LinearPMap.variance_eq_zero_iff_centered_eq_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"9ec483a509a7d19a510b9976c6a5e0fc85b31a150ccedb9d34dce09f70848c28","prompt":{"docstring":"Zero variance is the same as a zero centered vector.","context":[]}},{"id":"e3-LinearPMap.variance_eq_zero_iff_centered_eq_zero-empty-a2","task_id":"p49:LinearPMap.variance_eq_zero_iff_centered_eq_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"d32ff1de41b10c8fb7f38246d42a5571aa0df4747561ac0d0dbd2cbc2cf1935f","prompt":{"docstring":"Zero variance is the same as a zero centered vector.","context":[]}},{"id":"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-empty-a1","task_id":"p49:Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations","arm":"empty","round":1,"attempt":1,"prompt_id":"1056f9a4d7fb45fc4c863e7a9ee84b07d03468c5320e853151f32102db99286a","prompt":{"docstring":"The image of a Cayley\\u2013Klein element is a rotation.","context":[]}},{"id":"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-empty-a2","task_id":"p49:Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations","arm":"empty","round":1,"attempt":2,"prompt_id":"78cc8d919c939f8afda3d8427281701c1b34156973bc4d6463c90cc491b4fe56","prompt":{"docstring":"The image of a Cayley\\u2013Klein element is a rotation.","context":[]}},{"id":"e3-Space.distCurl_distGrad_eq_zero-empty-a1","task_id":"p49:Space.distCurl_distGrad_eq_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"a495a23bd41ff42d79a766e230455a1309abd73f9b045fcb64da7746cbd96699","prompt":{"docstring":"The curl of a grad is equal to zero.","context":[]}},{"id":"e3-Space.distCurl_distGrad_eq_zero-empty-a2","task_id":"p49:Space.distCurl_distGrad_eq_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"48a39e87e2cde09fe697a3e04de2f5d58da4ff2aa2d423066e213fd30900dbd9","prompt":{"docstring":"The curl of a grad is equal to zero.","context":[]}},{"id":"e3-Space.eq_grad_integral_of_curl_zero-empty-a1","task_id":"p49:Space.eq_grad_integral_of_curl_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"07a1fe3a711dc7a6e51f35318bf73083cefe0dad89618d225b4534ee37fb83de","prompt":{"docstring":"A constructive form of the statement that if the curl of a function is zero, then it is equal to the grad of another function. In the context of e.g. electromagnetism the potential given by this lemma corresponds to that defined by the work done to move a unit charge from the origin to the point `x` along a straight line.","context":[]}},{"id":"e3-Space.eq_grad_integral_of_curl_zero-empty-a2","task_id":"p49:Space.eq_grad_integral_of_curl_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"b602f4be171922cfd2d8ec21d78eefe0852f93239172caf6ebb4a4c3b53503e2","prompt":{"docstring":"A constructive form of the statement that if the curl of a function is zero, then it is equal to the grad of another function. In the context of e.g. electromagnetism the potential given by this lemma corresponds to that defined by the work done to move a unit charge from the origin to the point `x` along a straight line.","context":[]}},{"id":"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-empty-a1","task_id":"p49:Space.oddNormIteratedLaplacianCoeff_ne_zero","arm":"empty","round":1,"attempt":1,"prompt_id":"dad042e6038615837d3e4af3dd8356420b6f3f43336af57c1ccedee39cb5df9a","prompt":{"docstring":"The scalar factor in the odd-dimensional iterated Laplacian of the norm is nonzero.","context":[]}},{"id":"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-empty-a2","task_id":"p49:Space.oddNormIteratedLaplacianCoeff_ne_zero","arm":"empty","round":1,"attempt":2,"prompt_id":"f362cd46aa929e7144fa72a6a3bcde5378641d4cbe4deacbef9ea91e036837e4","prompt":{"docstring":"The scalar factor in the odd-dimensional iterated Laplacian of the norm is nonzero.","context":[]}},{"id":"e3-Space.normRegularizedPow_pos-empty-a1","task_id":"p49:Space.normRegularizedPow_pos","arm":"empty","round":1,"attempt":1,"prompt_id":"f958baf55d264df251a6a38c038dc66be6fb4803e2ce559d8296e2eb04a1f336","prompt":{"docstring":"The regularized norm power is positive for nonzero regularization parameter.","context":[]}},{"id":"e3-Space.normRegularizedPow_pos-empty-a2","task_id":"p49:Space.normRegularizedPow_pos","arm":"empty","round":1,"attempt":2,"prompt_id":"60bf6425a61cf64c88dd148ae0200452ba1a68111c7149af676684d19ccefa57","prompt":{"docstring":"The regularized norm power is positive for nonzero regularization parameter.","context":[]}}],"meta":{"model_id":"stepfun-ai/StepFun-Formalizer-7B","model_revision":"fb0dc612761fecd64ebbc489c2a3417e9ea01968","dtype":"float16","base_seed":42,"seeds":{"e3-ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate-empty-a1":3084114838,"e3-ClassicalMechanics.VisViva.speedCircular_eq_radius_mul_angularRate-empty-a2":3084114839,"e3-ClassicalMechanics.VisViva.speedCircular_sq-empty-a1":3548445399,"e3-ClassicalMechanics.VisViva.speedCircular_sq-empty-a2":3548445400,"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-empty-a1":99327900,"e3-RigidBodyMotion.centerOfMassVelocity_of_comTrajectory_const-empty-a2":99327901,"e3-RigidBodyMotion.contDiff_velocityClosedForm_inner-empty-a1":2620693183,"e3-RigidBodyMotion.contDiff_velocityClosedForm_inner-empty-a2":2620693184,"e3-RigidBodyMotion.massDistribution_mass-empty-a1":2515749630,"e3-RigidBodyMotion.massDistribution_mass-empty-a2":2515749631,"e3-RigidBodyMotion.velocity_apply-empty-a1":2360454277,"e3-RigidBodyMotion.velocity_apply-empty-a2":2360454278,"e3-RigidBodyMotion.velocity_of_orientation_const-empty-a1":576038416,"e3-RigidBodyMotion.velocity_of_orientation_const-empty-a2":576038417,"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-empty-a1":2400582318,"e3-Physlib.CondensedMatter.Crystal.Embedding.isSpaceFilling_ofVectors_iff-empty-a2":2400582319,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-empty-a1":3845060625,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors-empty-a2":3845060626,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-empty-a1":1449962546,"e3-Physlib.CondensedMatter.Crystal.Embedding.position_ofVectors_injective-empty-a2":1449962547,"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-empty-a1":437315327,"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_firstOrderFriedmann-empty-a2":437315328,"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann-empty-a1":2041955938,"e3-Cosmology.FLRW.FriedmannEquation.deSitterScaleFactor_secondOrderFriedmann-empty-a2":2041955939,"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-empty-a1":2254811869,"e3-Cosmology.FLRW.FriedmannEquation.decelerationParameter_deSitterScaleFactor-empty-a2":2254811870,"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-empty-a1":3959425452,"e3-Cosmology.FLRW.FriedmannEquation.hubbleConstant_deSitterScaleFactor-empty-a2":3959425453,"e3-Cosmology.FLRW.friedmannSolution_deSitter-empty-a1":3368433672,"e3-Cosmology.FLRW.friedmannSolution_deSitter-empty-a2":3368433673,"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-empty-a1":18220394,"e3-FluidDynamics.FluidFlow.classicalContinuityEquation_of_smoothContinuityEquation-empty-a2":18220395,"e3-HasDerivAt.comp_hasGradientAt-empty-a1":4217814097,"e3-HasDerivAt.comp_hasGradientAt-empty-a2":4217814098,"e3-HasGradientAt.add-empty-a1":3249850901,"e3-HasGradientAt.add-empty-a2":3249850902,"e3-HasGradientAt.const_mul-empty-a1":3121851359,"e3-HasGradientAt.const_mul-empty-a2":3121851360,"e3-HasGradientAt.mul-empty-a1":1361496788,"e3-HasGradientAt.mul-empty-a2":1361496789,"e3-HasGradientAt.sub-empty-a1":1227353619,"e3-HasGradientAt.sub-empty-a2":1227353620,"e3-gradient_add-empty-a1":2239842737,"e3-gradient_add-empty-a2":2239842738,"e3-gradient_add_const-empty-a1":2614837713,"e3-gradient_add_const-empty-a2":2614837714,"e3-gradient_const_mul-empty-a1":1155082883,"e3-gradient_const_mul-empty-a2":1155082884,"e3-gradient_coord-empty-a1":2531465845,"e3-gradient_coord-empty-a2":2531465846,"e3-hasGradientAt_coord-empty-a1":4124506652,"e3-hasGradientAt_coord-empty-a2":4124506653,"e3-hasGradientAt_norm-empty-a1":1167502973,"e3-hasGradientAt_norm-empty-a2":1167502974,"e3-deriv_fderiv_apply_comm-empty-a1":2640948380,"e3-deriv_fderiv_apply_comm-empty-a2":2640948381,"e3-Module.Basis.eq_coordPairing-empty-a1":1162066035,"e3-Module.Basis.eq_coordPairing-empty-a2":1162066036,"e3-Module.Basis.isPerfPair_coordPairing-empty-a1":3401918682,"e3-Module.Basis.isPerfPair_coordPairing-empty-a2":3401918683,"e3-UnitaryOneParameterGroup.generator_isSelfAdjoint-empty-a1":1699924642,"e3-UnitaryOneParameterGroup.generator_isSelfAdjoint-empty-a2":1699924643,"e3-SULieAlgebra.commute_of_forall_commute_val-empty-a1":912225132,"e3-SULieAlgebra.commute_of_forall_commute_val-empty-a2":912225133,"e3-SULieAlgebra.finrank_complexification-empty-a1":4265721155,"e3-SULieAlgebra.finrank_complexification-empty-a2":4265721156,"e3-SULieAlgebra.finrank_eq-empty-a1":3531350108,"e3-SULieAlgebra.finrank_eq-empty-a2":3531350109,"e3-SULieAlgebra.range_toMatrix\\u2102-empty-a1":2635209480,"e3-SULieAlgebra.range_toMatrix\\u2102-empty-a2":2635209481,"e3-SULieAlgebra.submodule_eq_top_of_single\\u2102_mem_of_diagDiff\\u2102_mem-empty-a1":3283613497,"e3-SULieAlgebra.submodule_eq_top_of_single\\u2102_mem_of_diagDiff\\u2102_mem-empty-a2":3283613498,"e3-SULieAlgebra.toMatrix\\u2102_lie-empty-a1":390154076,"e3-SULieAlgebra.toMatrix\\u2102_lie-empty-a2":390154077,"e3-SULieAlgebra.trace_toMatrix\\u2102-empty-a1":1693138527,"e3-SULieAlgebra.trace_toMatrix\\u2102-empty-a2":1693138528,"e3-InnerProductSpace.gaussianExpMul_apply-empty-a1":4087872548,"e3-InnerProductSpace.gaussianExpMul_apply-empty-a2":4087872549,"e3-Tensor.Color.dual_dual-empty-a1":2378866091,"e3-Tensor.Color.dual_dual-empty-a2":2378866092,"e3-CKMMatrix.cRow_normalized-empty-a1":1524024114,"e3-CKMMatrix.cRow_normalized-empty-a2":1524024115,"e3-CKMMatrix.cRow_tRow_orthog-empty-a1":281908012,"e3-CKMMatrix.cRow_tRow_orthog-empty-a2":281908013,"e3-CKMMatrix.cRow_uRow_orthog-empty-a1":3368597652,"e3-CKMMatrix.cRow_uRow_orthog-empty-a2":3368597653,"e3-CKMMatrix.rows_linearly_independent-empty-a1":1714132817,"e3-CKMMatrix.rows_linearly_independent-empty-a2":1714132818,"e3-CKMMatrix.tRow_cRow_orthog-empty-a1":3946400075,"e3-CKMMatrix.tRow_cRow_orthog-empty-a2":3946400076,"e3-CKMMatrix.tRow_normalized-empty-a1":3850610662,"e3-CKMMatrix.tRow_normalized-empty-a2":3850610663,"e3-CKMMatrix.tRow_uRow_orthog-empty-a1":3318597750,"e3-CKMMatrix.tRow_uRow_orthog-empty-a2":3318597751,"e3-CKMMatrix.uRow_cRow_orthog-empty-a1":1454387254,"e3-CKMMatrix.uRow_cRow_orthog-empty-a2":1454387255,"e3-CKMMatrix.uRow_normalized-empty-a1":2842048426,"e3-CKMMatrix.uRow_normalized-empty-a2":2842048427,"e3-CKMMatrix.uRow_tRow_orthog-empty-a1":4068323897,"e3-CKMMatrix.uRow_tRow_orthog-empty-a2":4068323898,"e3-diagPhaseShift_coe_matrix-empty-a1":1229416222,"e3-diagPhaseShift_coe_matrix-empty-a2":1229416223,"e3-diagPhase_mul-empty-a1":142966543,"e3-diagPhase_mul-empty-a2":142966544,"e3-diagPhase_zero-empty-a1":2591871334,"e3-diagPhase_zero-empty-a2":2591871335,"e3-SM.SMNoGrav.One.accGravSatisfied-empty-a1":556911821,"e3-SM.SMNoGrav.One.accGravSatisfied-empty-a2":556911822,"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq-empty-a1":835856441,"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_of_norm_eq-empty-a2":835856442,"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits-empty-a1":3241388969,"e3-StandardModel.HiggsField.EffectivePotential.IsInvariant.eq_on_orbits-empty-a2":3241388970,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq-empty-a1":3899578650,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_five_eq-empty-a2":3899578651,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq-empty-a1":709290782,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_one_eq-empty-a2":709290783,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq-empty-a1":5059673,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_three_eq-empty-a2":5059674,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq-empty-a1":142617831,"e3-SuperSymmetry.SU5.ChargeSpectrum.ZModCharges_two_eq-empty-a2":142617832,"e3-ACCSystem.Hom.commute-empty-a1":1535871647,"e3-ACCSystem.Hom.commute-empty-a2":1535871648,"e3-ACCSystem.Sols.cubicSol-empty-a1":3098663501,"e3-ACCSystem.Sols.cubicSol-empty-a2":3098663502,"e3-ACCSystem.Sols.ext-empty-a1":3918205529,"e3-ACCSystem.Sols.ext-empty-a2":3918205530,"e3-ACCSystemLinear.LinSols.ext-empty-a1":644169841,"e3-ACCSystemLinear.LinSols.ext-empty-a2":644169842,"e3-ACCSystemLinear.LinSols.linearSol-empty-a1":1875669102,"e3-ACCSystemLinear.LinSols.linearSol-empty-a2":1875669103,"e3-ACCSystemQuad.QuadSols.quadSol-empty-a1":2704714048,"e3-ACCSystemQuad.QuadSols.quadSol-empty-a2":2704714049,"e3-LinearPMap.IsClosable.defectNumber_const-empty-a1":3172521078,"e3-LinearPMap.IsClosable.defectNumber_const-empty-a2":3172521079,"e3-LinearPMap.IsClosed.resolventSet_eq-empty-a1":3179223451,"e3-LinearPMap.IsClosed.resolventSet_eq-empty-a2":3179223452,"e3-LinearPMap.IsClosed.resolventSet_eq\'-empty-a1":3061866081,"e3-LinearPMap.IsClosed.resolventSet_eq\'-empty-a2":3061866082,"e3-LinearPMap.ball_subset_regularityDomain-empty-a1":4250628781,"e3-LinearPMap.ball_subset_regularityDomain-empty-a2":4250628782,"e3-LinearPMap.mem_regularityDomain_iff-empty-a1":1704853844,"e3-LinearPMap.mem_regularityDomain_iff-empty-a2":1704853845,"e3-LinearPMap.resolventSet_eq_empty-empty-a1":1906516499,"e3-LinearPMap.resolventSet_eq_empty-empty-a2":1906516500,"e3-LinearPMap.resolventSet_isOpen-empty-a1":3305776455,"e3-LinearPMap.resolventSet_isOpen-empty-a2":3305776456,"e3-LinearPMap.spectrum_eq_univ-empty-a1":3260587694,"e3-LinearPMap.spectrum_eq_univ-empty-a2":3260587695,"e3-LinearPMap.inner_state_centered_eq_zero-empty-a1":2374715885,"e3-LinearPMap.inner_state_centered_eq_zero-empty-a2":2374715886,"e3-LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero-empty-a1":386255403,"e3-LinearPMap.standardDeviation_eq_zero_iff_centered_eq_zero-empty-a2":386255404,"e3-LinearPMap.standardDeviation_eq_zero_iff_isEigenvector-empty-a1":183864446,"e3-LinearPMap.standardDeviation_eq_zero_iff_isEigenvector-empty-a2":183864447,"e3-LinearPMap.variance_eq_centered_norm_sq-empty-a1":3628642912,"e3-LinearPMap.variance_eq_centered_norm_sq-empty-a2":3628642913,"e3-LinearPMap.variance_eq_zero_iff_centered_eq_zero-empty-a1":1656636818,"e3-LinearPMap.variance_eq_zero_iff_centered_eq_zero-empty-a2":1656636819,"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-empty-a1":3284132744,"e3-Lorentz.SL2C.toLorentzGroup_cayleyKlein_mem_rotations-empty-a2":3284132745,"e3-Space.distCurl_distGrad_eq_zero-empty-a1":2229789642,"e3-Space.distCurl_distGrad_eq_zero-empty-a2":2229789643,"e3-Space.eq_grad_integral_of_curl_zero-empty-a1":3043049127,"e3-Space.eq_grad_integral_of_curl_zero-empty-a2":3043049128,"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-empty-a1":4093350329,"e3-Space.oddNormIteratedLaplacianCoeff_ne_zero-empty-a2":4093350330,"e3-Space.normRegularizedPow_pos-empty-a1":289354897,"e3-Space.normRegularizedPow_pos-empty-a2":289354898},"generation_params":{"do_sample":true,"temperature":0.6,"top_p":0.95,"top_k":0,"max_new_tokens":6144},"variant":"empty"}}')

if __name__ == '__main__':
    run_shard(INPUTS, batch=1)
