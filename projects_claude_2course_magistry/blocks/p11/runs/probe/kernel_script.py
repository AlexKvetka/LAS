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
    meta_file = output / "meta.json"
    meta_file.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")

    prompts = inputs["prompts"]
    total = len(prompts)
    done = 0
    batch_size = 4
    started = perf_counter()
    with (
        (output / "answers.jsonl").open("w", encoding="utf-8") as answers,
        (output / "raw_outputs.jsonl").open("w", encoding="utf-8") as raw_outputs,
        torch.inference_mode(),
    ):
        while done < total:
            batch = prompts[done:done + batch_size]
            seed = meta["seeds"][batch[0]["id"]]
            set_seed(seed)
            try:
                input_lengths, completions = generate_batch(model, tokenizer, batch, params)
            except torch.cuda.OutOfMemoryError as error:
                if len(batch) == 1:
                    raise RuntimeError(f"StepFun ran out of GPU memory for request {batch[0]['id']}") from error
                batch_size = len(batch) // 2
            else:
                for row, input_tokens, completion in zip(batch, input_lengths, completions, strict=True):
                    eos = next((i for i, token in enumerate(completion) if token in eos_ids), None)
                    if eos is not None:
                        completion = completion[:eos + 1]
                    raw = tokenizer.decode(completion, skip_special_tokens=True)
                    output_tokens = len(completion)
                    lean_type = extract_type(raw, truncated=eos is None and output_tokens >= params["max_new_tokens"])
                    ids = {"id": row["id"], "prompt_id": row["prompt_id"]}
                    write_row(raw_outputs, {**ids, "raw_output": raw})
                    write_row(answers, {**ids, "lean_type": lean_type,
                                        "input_tokens": input_tokens, "output_tokens": output_tokens})
                meta["batch_seeds"].append({"start": done, "size": len(batch), "seed": seed})
                meta_file.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
                done += len(batch)
                seconds_per_request = (perf_counter() - started) / done
                print(f"Готово {done}/{total} · {seconds_per_request:.2f} с/запрос · "
                      f"осталось ≈ {seconds_per_request * (total - done):.1f} с", flush=True)
                continue
            torch.cuda.empty_cache()


if __name__ == "__main__":
    run(json.loads('{"prompts":[{"arm":"A","attempt":1,"id":"A-d01-r1-a1","prompt":{"context":[{"docstring":"The Levi-Civita tensor vanishes on any multi-index with a repeated value: if two distinct\\nindex positions `i \\u2260 j` carry the same basis index, the component is zero. ","name":"realLorentzTensor.leviCivita_basis_repr_eq_zero_of_eq","type":"\\u2200 {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4},\\n  i \\u2260 j \\u2192\\n    b i = b j \\u2192 ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"},{"docstring":"The Levi-Civita symbol vanishes exactly on maps with a repeated index, i.e. on maps\\nwhich are not injective. ","name":"leviCivitaSymbol_eq_zero_iff","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, leviCivitaSymbol g = 0 \\u2194 \\u00acFunction.Injective g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two of its indices:\\nprecomposing with the swap of two distinct index positions negates it. ","name":"leviCivitaSymbol_comp_swap","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (g \\u2218 \\u21d1(Equiv.swap i j)) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two index values:\\npostcomposing with the swap of two distinct values exchanges those two values wherever\\nthey occur and negates it. ","name":"leviCivitaSymbol_swap_comp","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (\\u21d1(Equiv.swap i j) \\u2218 g) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol on a finite index type `\\u03b9`: `leviCivitaSymbol g` is the sign\\nof `g` when `g : \\u03b9 \\u2192 \\u03b9` is a permutation, and `0` otherwise. It is the generalized\\nKronecker delta of `g` against the identity, i.e. the determinant of the matrix of\\nKronecker deltas `\\u03b4[g i, j]`.\\n\\nFor `\\u03b9 = Fin d` this is the Levi-Civita symbol `\\u03b5_{i\\u2081 \\u22ef i_d}` in dimension `d`,\\nnormalized by `\\u03b5_{0 1 \\u22ef (d-1)} = 1`. ","name":"leviCivitaSymbol","type":"{\\u03b9 : Type} \\u2192 [DecidableEq \\u03b9] \\u2192 [Fintype \\u03b9] \\u2192 (\\u03b9 \\u2192 \\u03b9) \\u2192 \\u2124"},{"docstring":"**Triple Euclidean Levi-Civita contraction with the free index last.** This is the same\\ncontraction as `euclidLeviCivita_symbol_contract_one`, in the slot order produced by the tensor\\nnotation for `\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c4}`. ","name":"euclidLeviCivita_symbol_contract_one_last","type":"\\u2200 (a b : Fin 4), \\u2211 h, euclidLeviCivita (Fin.snoc h a) * euclidLeviCivita (Fin.snoc h b) = 6 * \\u2191\\u03b4[a,b]"},{"docstring":"The Euclidean Levi-Civita symbol in dimension 4 is the general-dimension\\nLevi-Civita symbol `leviCivitaSymbol` at `\\u03b9 = Fin 4`, carried to the reals. ","name":"euclidLeviCivita_eq_leviCivitaSymbol","type":"\\u2200 (g : Fin 4 \\u2192 Fin 4), euclidLeviCivita g = \\u2191(leviCivitaSymbol g)"},{"docstring":"The Levi-Civita symbol vanishes on maps which are not injective. ","name":"leviCivitaSymbol_eq_zero_of_not_injective","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, \\u00acFunction.Injective g \\u2192 leviCivitaSymbol g = 0"},{"docstring":"The complex Levi-Civita tensor has the Levi-Civita symbol as its real component and zero\\nimaginary component in the standard basis. ","name":"complexLorentzTensor.leviCivita_eq_ofGaussianInt","type":"complexLorentzTensor.leviCivita = complexLorentzTensor.ofGaussianInt fun b => \\u2191(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv ((TensorSpecies.basisIdxCongr \\u22ef) (b i))) id)"},{"docstring":"**Full Euclidean Levi-Civita contraction** `\\u2211_b (\\u03b54)_b \\u00b7 (\\u03b54)_b = 24` at the symbol level:\\nsumming the square of every standard-basis component of `\\u03b54` over all four `Fin 4` index slots,\\npaired naively (no metric), counts the `4! = 24` permutations. The Lorentz contraction\\n`\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c3}` lowers one factor with `\\u03b7` and equals `-24` instead. ","name":"euclidLeviCivita_symbol_contract_zero","type":"\\u2211 g, euclidLeviCivita g * euclidLeviCivita g = 24"}],"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i \\u2260 j` carry the same value, the symbol is zero.","instruction":"Translate the docstring into one Lean 4 proposition. Return only the type term, without a theorem name, proof, or Markdown."},"prompt_id":"7be556604d98e2482b417d76223c679e6795ddd2acd14bf03fae9f386b2d1de9","round":1,"task_id":"d01"},{"arm":"A","attempt":2,"id":"A-d01-r1-a2","prompt":{"context":[{"docstring":"The Levi-Civita tensor vanishes on any multi-index with a repeated value: if two distinct\\nindex positions `i \\u2260 j` carry the same basis index, the component is zero. ","name":"realLorentzTensor.leviCivita_basis_repr_eq_zero_of_eq","type":"\\u2200 {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4},\\n  i \\u2260 j \\u2192\\n    b i = b j \\u2192 ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"},{"docstring":"The Levi-Civita symbol vanishes exactly on maps with a repeated index, i.e. on maps\\nwhich are not injective. ","name":"leviCivitaSymbol_eq_zero_iff","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, leviCivitaSymbol g = 0 \\u2194 \\u00acFunction.Injective g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two of its indices:\\nprecomposing with the swap of two distinct index positions negates it. ","name":"leviCivitaSymbol_comp_swap","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (g \\u2218 \\u21d1(Equiv.swap i j)) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two index values:\\npostcomposing with the swap of two distinct values exchanges those two values wherever\\nthey occur and negates it. ","name":"leviCivitaSymbol_swap_comp","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (\\u21d1(Equiv.swap i j) \\u2218 g) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol on a finite index type `\\u03b9`: `leviCivitaSymbol g` is the sign\\nof `g` when `g : \\u03b9 \\u2192 \\u03b9` is a permutation, and `0` otherwise. It is the generalized\\nKronecker delta of `g` against the identity, i.e. the determinant of the matrix of\\nKronecker deltas `\\u03b4[g i, j]`.\\n\\nFor `\\u03b9 = Fin d` this is the Levi-Civita symbol `\\u03b5_{i\\u2081 \\u22ef i_d}` in dimension `d`,\\nnormalized by `\\u03b5_{0 1 \\u22ef (d-1)} = 1`. ","name":"leviCivitaSymbol","type":"{\\u03b9 : Type} \\u2192 [DecidableEq \\u03b9] \\u2192 [Fintype \\u03b9] \\u2192 (\\u03b9 \\u2192 \\u03b9) \\u2192 \\u2124"},{"docstring":"**Triple Euclidean Levi-Civita contraction with the free index last.** This is the same\\ncontraction as `euclidLeviCivita_symbol_contract_one`, in the slot order produced by the tensor\\nnotation for `\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c4}`. ","name":"euclidLeviCivita_symbol_contract_one_last","type":"\\u2200 (a b : Fin 4), \\u2211 h, euclidLeviCivita (Fin.snoc h a) * euclidLeviCivita (Fin.snoc h b) = 6 * \\u2191\\u03b4[a,b]"},{"docstring":"The Euclidean Levi-Civita symbol in dimension 4 is the general-dimension\\nLevi-Civita symbol `leviCivitaSymbol` at `\\u03b9 = Fin 4`, carried to the reals. ","name":"euclidLeviCivita_eq_leviCivitaSymbol","type":"\\u2200 (g : Fin 4 \\u2192 Fin 4), euclidLeviCivita g = \\u2191(leviCivitaSymbol g)"},{"docstring":"The Levi-Civita symbol vanishes on maps which are not injective. ","name":"leviCivitaSymbol_eq_zero_of_not_injective","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, \\u00acFunction.Injective g \\u2192 leviCivitaSymbol g = 0"},{"docstring":"The complex Levi-Civita tensor has the Levi-Civita symbol as its real component and zero\\nimaginary component in the standard basis. ","name":"complexLorentzTensor.leviCivita_eq_ofGaussianInt","type":"complexLorentzTensor.leviCivita = complexLorentzTensor.ofGaussianInt fun b => \\u2191(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv ((TensorSpecies.basisIdxCongr \\u22ef) (b i))) id)"},{"docstring":"**Full Euclidean Levi-Civita contraction** `\\u2211_b (\\u03b54)_b \\u00b7 (\\u03b54)_b = 24` at the symbol level:\\nsumming the square of every standard-basis component of `\\u03b54` over all four `Fin 4` index slots,\\npaired naively (no metric), counts the `4! = 24` permutations. The Lorentz contraction\\n`\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c3}` lowers one factor with `\\u03b7` and equals `-24` instead. ","name":"euclidLeviCivita_symbol_contract_zero","type":"\\u2211 g, euclidLeviCivita g * euclidLeviCivita g = 24"}],"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i \\u2260 j` carry the same value, the symbol is zero.","instruction":"Translate the docstring into one Lean 4 proposition. Return only the type term, without a theorem name, proof, or Markdown."},"prompt_id":"d1337755cacc7893ba0881a270ae9575d4e49760ae84c8601858cebc7e3b44e9","round":1,"task_id":"d01"},{"arm":"A","attempt":3,"id":"A-d01-r1-a3","prompt":{"context":[{"docstring":"The Levi-Civita tensor vanishes on any multi-index with a repeated value: if two distinct\\nindex positions `i \\u2260 j` carry the same basis index, the component is zero. ","name":"realLorentzTensor.leviCivita_basis_repr_eq_zero_of_eq","type":"\\u2200 {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4},\\n  i \\u2260 j \\u2192\\n    b i = b j \\u2192 ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"},{"docstring":"The Levi-Civita symbol vanishes exactly on maps with a repeated index, i.e. on maps\\nwhich are not injective. ","name":"leviCivitaSymbol_eq_zero_iff","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, leviCivitaSymbol g = 0 \\u2194 \\u00acFunction.Injective g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two of its indices:\\nprecomposing with the swap of two distinct index positions negates it. ","name":"leviCivitaSymbol_comp_swap","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (g \\u2218 \\u21d1(Equiv.swap i j)) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two index values:\\npostcomposing with the swap of two distinct values exchanges those two values wherever\\nthey occur and negates it. ","name":"leviCivitaSymbol_swap_comp","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (\\u21d1(Equiv.swap i j) \\u2218 g) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol on a finite index type `\\u03b9`: `leviCivitaSymbol g` is the sign\\nof `g` when `g : \\u03b9 \\u2192 \\u03b9` is a permutation, and `0` otherwise. It is the generalized\\nKronecker delta of `g` against the identity, i.e. the determinant of the matrix of\\nKronecker deltas `\\u03b4[g i, j]`.\\n\\nFor `\\u03b9 = Fin d` this is the Levi-Civita symbol `\\u03b5_{i\\u2081 \\u22ef i_d}` in dimension `d`,\\nnormalized by `\\u03b5_{0 1 \\u22ef (d-1)} = 1`. ","name":"leviCivitaSymbol","type":"{\\u03b9 : Type} \\u2192 [DecidableEq \\u03b9] \\u2192 [Fintype \\u03b9] \\u2192 (\\u03b9 \\u2192 \\u03b9) \\u2192 \\u2124"},{"docstring":"**Triple Euclidean Levi-Civita contraction with the free index last.** This is the same\\ncontraction as `euclidLeviCivita_symbol_contract_one`, in the slot order produced by the tensor\\nnotation for `\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c4}`. ","name":"euclidLeviCivita_symbol_contract_one_last","type":"\\u2200 (a b : Fin 4), \\u2211 h, euclidLeviCivita (Fin.snoc h a) * euclidLeviCivita (Fin.snoc h b) = 6 * \\u2191\\u03b4[a,b]"},{"docstring":"The Euclidean Levi-Civita symbol in dimension 4 is the general-dimension\\nLevi-Civita symbol `leviCivitaSymbol` at `\\u03b9 = Fin 4`, carried to the reals. ","name":"euclidLeviCivita_eq_leviCivitaSymbol","type":"\\u2200 (g : Fin 4 \\u2192 Fin 4), euclidLeviCivita g = \\u2191(leviCivitaSymbol g)"},{"docstring":"The Levi-Civita symbol vanishes on maps which are not injective. ","name":"leviCivitaSymbol_eq_zero_of_not_injective","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, \\u00acFunction.Injective g \\u2192 leviCivitaSymbol g = 0"},{"docstring":"The complex Levi-Civita tensor has the Levi-Civita symbol as its real component and zero\\nimaginary component in the standard basis. ","name":"complexLorentzTensor.leviCivita_eq_ofGaussianInt","type":"complexLorentzTensor.leviCivita = complexLorentzTensor.ofGaussianInt fun b => \\u2191(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv ((TensorSpecies.basisIdxCongr \\u22ef) (b i))) id)"},{"docstring":"**Full Euclidean Levi-Civita contraction** `\\u2211_b (\\u03b54)_b \\u00b7 (\\u03b54)_b = 24` at the symbol level:\\nsumming the square of every standard-basis component of `\\u03b54` over all four `Fin 4` index slots,\\npaired naively (no metric), counts the `4! = 24` permutations. The Lorentz contraction\\n`\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c3}` lowers one factor with `\\u03b7` and equals `-24` instead. ","name":"euclidLeviCivita_symbol_contract_zero","type":"\\u2211 g, euclidLeviCivita g * euclidLeviCivita g = 24"}],"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i \\u2260 j` carry the same value, the symbol is zero.","instruction":"Translate the docstring into one Lean 4 proposition. Return only the type term, without a theorem name, proof, or Markdown."},"prompt_id":"731ad227d6c37ee96294b77134c6e5b84f8439bc527d2adca34b0a78faa8cbe4","round":1,"task_id":"d01"},{"arm":"B","attempt":1,"id":"B-d01-r1-a1","prompt":{"context":[{"docstring":"The Levi-Civita tensor vanishes on any multi-index with a repeated value: if two distinct\\nindex positions `i \\u2260 j` carry the same basis index, the component is zero. ","name":"realLorentzTensor.leviCivita_basis_repr_eq_zero_of_eq","type":"\\u2200 {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4},\\n  i \\u2260 j \\u2192\\n    b i = b j \\u2192 ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"},{"docstring":"The Levi-Civita symbol vanishes exactly on maps with a repeated index, i.e. on maps\\nwhich are not injective. ","name":"leviCivitaSymbol_eq_zero_iff","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, leviCivitaSymbol g = 0 \\u2194 \\u00acFunction.Injective g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two of its indices:\\nprecomposing with the swap of two distinct index positions negates it. ","name":"leviCivitaSymbol_comp_swap","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (g \\u2218 \\u21d1(Equiv.swap i j)) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two index values:\\npostcomposing with the swap of two distinct values exchanges those two values wherever\\nthey occur and negates it. ","name":"leviCivitaSymbol_swap_comp","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (\\u21d1(Equiv.swap i j) \\u2218 g) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol on a finite index type `\\u03b9`: `leviCivitaSymbol g` is the sign\\nof `g` when `g : \\u03b9 \\u2192 \\u03b9` is a permutation, and `0` otherwise. It is the generalized\\nKronecker delta of `g` against the identity, i.e. the determinant of the matrix of\\nKronecker deltas `\\u03b4[g i, j]`.\\n\\nFor `\\u03b9 = Fin d` this is the Levi-Civita symbol `\\u03b5_{i\\u2081 \\u22ef i_d}` in dimension `d`,\\nnormalized by `\\u03b5_{0 1 \\u22ef (d-1)} = 1`. ","name":"leviCivitaSymbol","type":"{\\u03b9 : Type} \\u2192 [DecidableEq \\u03b9] \\u2192 [Fintype \\u03b9] \\u2192 (\\u03b9 \\u2192 \\u03b9) \\u2192 \\u2124"},{"docstring":"**Triple Euclidean Levi-Civita contraction with the free index last.** This is the same\\ncontraction as `euclidLeviCivita_symbol_contract_one`, in the slot order produced by the tensor\\nnotation for `\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c4}`. ","name":"euclidLeviCivita_symbol_contract_one_last","type":"\\u2200 (a b : Fin 4), \\u2211 h, euclidLeviCivita (Fin.snoc h a) * euclidLeviCivita (Fin.snoc h b) = 6 * \\u2191\\u03b4[a,b]"},{"docstring":"The Euclidean Levi-Civita symbol in dimension 4 is the general-dimension\\nLevi-Civita symbol `leviCivitaSymbol` at `\\u03b9 = Fin 4`, carried to the reals. ","name":"euclidLeviCivita_eq_leviCivitaSymbol","type":"\\u2200 (g : Fin 4 \\u2192 Fin 4), euclidLeviCivita g = \\u2191(leviCivitaSymbol g)"},{"docstring":"The Levi-Civita symbol vanishes on maps which are not injective. ","name":"leviCivitaSymbol_eq_zero_of_not_injective","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, \\u00acFunction.Injective g \\u2192 leviCivitaSymbol g = 0"},{"docstring":"The complex Levi-Civita tensor has the Levi-Civita symbol as its real component and zero\\nimaginary component in the standard basis. ","name":"complexLorentzTensor.leviCivita_eq_ofGaussianInt","type":"complexLorentzTensor.leviCivita = complexLorentzTensor.ofGaussianInt fun b => \\u2191(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv ((TensorSpecies.basisIdxCongr \\u22ef) (b i))) id)"},{"docstring":"**Full Euclidean Levi-Civita contraction** `\\u2211_b (\\u03b54)_b \\u00b7 (\\u03b54)_b = 24` at the symbol level:\\nsumming the square of every standard-basis component of `\\u03b54` over all four `Fin 4` index slots,\\npaired naively (no metric), counts the `4! = 24` permutations. The Lorentz contraction\\n`\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c3}` lowers one factor with `\\u03b7` and equals `-24` instead. ","name":"euclidLeviCivita_symbol_contract_zero","type":"\\u2211 g, euclidLeviCivita g * euclidLeviCivita g = 24"}],"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i \\u2260 j` carry the same value, the symbol is zero.","instruction":"Translate the docstring into one Lean 4 proposition. Return only the type term, without a theorem name, proof, or Markdown."},"prompt_id":"b7f2758c9697adeee4cff362563c8f4ae155414dedd3124bf6c83e32485ac826","round":1,"task_id":"d01"},{"arm":"C","attempt":1,"id":"C-d01-r1-a1","prompt":{"context":[{"docstring":"The Levi-Civita tensor vanishes on any multi-index with a repeated value: if two distinct\\nindex positions `i \\u2260 j` carry the same basis index, the component is zero. ","name":"realLorentzTensor.leviCivita_basis_repr_eq_zero_of_eq","type":"\\u2200 {b : TensorSpecies.Tensor.ComponentIdx ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]} {i j : Fin 4},\\n  i \\u2260 j \\u2192\\n    b i = b j \\u2192 ((TensorSpecies.Tensor.basis ![realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up, realLorentzTensor.Color.up]).repr realLorentzTensor.leviCivita) b = 0"},{"docstring":"The Levi-Civita symbol vanishes exactly on maps with a repeated index, i.e. on maps\\nwhich are not injective. ","name":"leviCivitaSymbol_eq_zero_iff","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, leviCivitaSymbol g = 0 \\u2194 \\u00acFunction.Injective g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two of its indices:\\nprecomposing with the swap of two distinct index positions negates it. ","name":"leviCivitaSymbol_comp_swap","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (g \\u2218 \\u21d1(Equiv.swap i j)) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol is antisymmetric under transposition of two index values:\\npostcomposing with the swap of two distinct values exchanges those two values wherever\\nthey occur and negates it. ","name":"leviCivitaSymbol_swap_comp","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] (g : \\u03b9 \\u2192 \\u03b9) {i j : \\u03b9}, i \\u2260 j \\u2192 leviCivitaSymbol (\\u21d1(Equiv.swap i j) \\u2218 g) = -leviCivitaSymbol g"},{"docstring":"The Levi-Civita symbol on a finite index type `\\u03b9`: `leviCivitaSymbol g` is the sign\\nof `g` when `g : \\u03b9 \\u2192 \\u03b9` is a permutation, and `0` otherwise. It is the generalized\\nKronecker delta of `g` against the identity, i.e. the determinant of the matrix of\\nKronecker deltas `\\u03b4[g i, j]`.\\n\\nFor `\\u03b9 = Fin d` this is the Levi-Civita symbol `\\u03b5_{i\\u2081 \\u22ef i_d}` in dimension `d`,\\nnormalized by `\\u03b5_{0 1 \\u22ef (d-1)} = 1`. ","name":"leviCivitaSymbol","type":"{\\u03b9 : Type} \\u2192 [DecidableEq \\u03b9] \\u2192 [Fintype \\u03b9] \\u2192 (\\u03b9 \\u2192 \\u03b9) \\u2192 \\u2124"},{"docstring":"**Triple Euclidean Levi-Civita contraction with the free index last.** This is the same\\ncontraction as `euclidLeviCivita_symbol_contract_one`, in the slot order produced by the tensor\\nnotation for `\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c4}`. ","name":"euclidLeviCivita_symbol_contract_one_last","type":"\\u2200 (a b : Fin 4), \\u2211 h, euclidLeviCivita (Fin.snoc h a) * euclidLeviCivita (Fin.snoc h b) = 6 * \\u2191\\u03b4[a,b]"},{"docstring":"The Euclidean Levi-Civita symbol in dimension 4 is the general-dimension\\nLevi-Civita symbol `leviCivitaSymbol` at `\\u03b9 = Fin 4`, carried to the reals. ","name":"euclidLeviCivita_eq_leviCivitaSymbol","type":"\\u2200 (g : Fin 4 \\u2192 Fin 4), euclidLeviCivita g = \\u2191(leviCivitaSymbol g)"},{"docstring":"The Levi-Civita symbol vanishes on maps which are not injective. ","name":"leviCivitaSymbol_eq_zero_of_not_injective","type":"\\u2200 {\\u03b9 : Type} [inst : DecidableEq \\u03b9] [inst_1 : Fintype \\u03b9] {g : \\u03b9 \\u2192 \\u03b9}, \\u00acFunction.Injective g \\u2192 leviCivitaSymbol g = 0"},{"docstring":"The complex Levi-Civita tensor has the Levi-Civita symbol as its real component and zero\\nimaginary component in the standard basis. ","name":"complexLorentzTensor.leviCivita_eq_ofGaussianInt","type":"complexLorentzTensor.leviCivita = complexLorentzTensor.ofGaussianInt fun b => \\u2191(KroneckerDelta.generalizedKroneckerDelta (fun i => finSumFinEquiv ((TensorSpecies.basisIdxCongr \\u22ef) (b i))) id)"},{"docstring":"**Full Euclidean Levi-Civita contraction** `\\u2211_b (\\u03b54)_b \\u00b7 (\\u03b54)_b = 24` at the symbol level:\\nsumming the square of every standard-basis component of `\\u03b54` over all four `Fin 4` index slots,\\npaired naively (no metric), counts the `4! = 24` permutations. The Lorentz contraction\\n`\\u03b5^{\\u03bc\\u03bd\\u03c1\\u03c3} \\u03b5_{\\u03bc\\u03bd\\u03c1\\u03c3}` lowers one factor with `\\u03b7` and equals `-24` instead. ","name":"euclidLeviCivita_symbol_contract_zero","type":"\\u2211 g, euclidLeviCivita g * euclidLeviCivita g = 24"}],"docstring":"The Levi-Civita symbol vanishes on a repeated index: if two distinct index positions\\n`i \\u2260 j` carry the same value, the symbol is zero.","instruction":"Translate the docstring into one Lean 4 proposition. Return only the type term, without a theorem name, proof, or Markdown."},"prompt_id":"94cd88fbab486bcef29c026da624decaf5b5da0ae677e01933eb9ae29deb9e10","round":1,"task_id":"d01"},{"arm":"A","attempt":1,"id":"A-d02-r1-a1","prompt":{"context":[{"docstring":"The matrix of the weak rotation to the neutral representative of a nonzero Higgs vector. ","name":"StandardModel.HiggsVec.toRealGroupElem_toSU2_of_ne_zero","type":"\\u2200 (v : StandardModel.HiggsVec),\\n  v \\u2260 0 \\u2192\\n    \\u2191(StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem) = !![v.ofLp 1 / \\u2191\\u2016v\\u2016, -v.ofLp 0 / \\u2191\\u2016v\\u2016; (starRingEnd ((fun x => \\u2102) 0)) (v.ofLp 0) / \\u2191\\u2016v\\u2016, (starRingEnd ((fun x => \\u2102) 1)) (v.ofLp 1) / \\u2191\\u2016v\\u2016]"},{"docstring":"The rotation to the neutral representative has trivial colour and hypercharge factors. ","name":"StandardModel.HiggsVec.toRealGroupElem_eq_toSU2","type":"\\u2200 (v : StandardModel.HiggsVec), v.toRealGroupElem = (1, StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem, 1)"},{"docstring":"Real analytic sections of the trivial Higgs bundle, equivalently real analytic maps from\\n`SpaceTime` to `HiggsVec`. The regularity `\\u22a4` here means `\\u03c9`, not ordinary `C^\\u221e`. ","name":"StandardModel.HiggsField","type":"Type"},{"docstring":"The matrix entries of the inverse rotation from the `x`-axis to the `z`-axis. ","name":"Lorentz.SL2C.rotationZToAxis_zero_inv_apply","type":"\\u2200 (j k : Fin 2), \\u2191(Lorentz.SL2C.rotationZToAxis 0)\\u207b\\u00b9 j k = ((\\u2191\\u221a2)\\u207b\\u00b9 \\u2022 !![1, 1; -1, 1]) j k"},{"docstring":"Given a Higgs vector, a rotation matrix which puts the first component of the\\nvector to zero, and the second component to a non-negative real. ","name":"StandardModel.HiggsVec.toRealGroupElem","type":"StandardModel.HiggsVec \\u2192 StandardModel.GaugeGroupI"},{"docstring":"The phase-space vector field of the simple pendulum is smooth: its components are the\\nprojection onto the angular velocity and `sin` of the angle. ","name":"ClassicalMechanics.SimplePendulum.phaseVectorField_contDiff","type":"\\u2200 (S : ClassicalMechanics.SimplePendulum) (n : WithTop \\u2115\\u221e), ContDiff \\u211d n S.phaseVectorField"},{"docstring":"For `n = 4` there are `10` possible Wick contractions including e.g.\\n\\n- `\\u2205`, corresponding to the case where no fields are contracted.\\n- `{{0, 1}, {2, 3}}`, corresponding to the case where the fields at position `0` and `1` are\\n  contracted, and the fields at position `2` and `3` are contracted.\\n- `{{0, 2}, {1, 3}}`, corresponding to the case where the fields at position `0` and `2` are\\n  contracted, and the fields at position `1` and `3` are contracted.\\n\\nThe proof of this result uses the fact that Lean is an executable programming language\\nand can calculate all Wick contractions for a given `n`.\\n","name":"WickContraction.mem_four","type":"\\u2200 (c : WickContraction 4), \\u2191c \\u2208 {\\u2205, {{0, 1}}, {{0, 2}}, {{0, 3}}, {{1, 2}}, {{1, 3}}, {{2, 3}}, {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}}"},{"docstring":"Removing two entries from the right component of `Fin.append c1 c` commutes with the\\nappend: removing the `i`-th and `j`-th entries of `c` and then appending `c1` matches\\nremoving the corresponding entries of `Fin.append c1 c`, via the identity permutation.\\nThis is used for the commutation of taking a *product* of tensors\\nwith *contraction* of indices. ","name":"TensorSpecies.Tensor.IsReindexing.append_succSuccAbove_natAdd","type":"\\u2200 {C : Type} {n n1 : \\u2115} {c : Fin (n + 1 + 1) \\u2192 C} {c1 : Fin n1 \\u2192 C} (i j : Fin (n + 1 + 1)),\\n  TensorSpecies.Tensor.IsReindexing (Fin.append c1 c \\u2218 (Fin.natAdd n1 i).succSuccAbove (Fin.natAdd n1 j)) (Fin.append c1 (c \\u2218 i.succSuccAbove j)) id"},{"docstring":"The weak factor of `toRealGroupElem` alone rotates the Higgs doublet to\\nthe neutral representative `(0, \\u2016v\\u2016)`, as used in unitary gauge. ","name":"StandardModel.HiggsVec.toRealGroupElem_toSU2_apply_self","type":"\\u2200 (v : StandardModel.HiggsVec), (StandardModel.HiggsVec.repGaugeGroupI (1, StandardModel.GaugeGroupI.toSU2 v.toRealGroupElem, 1)) v = StandardModel.HiggsVec.ofReal (\\u2016v\\u2016 ^ 2)"},{"docstring":"Specialization to a group element from a rotation and a translation. ","name":"EuclideanGroup.ofRotationTranslation","type":"{n : \\u2115} \\u2192 \\u21a5(Matrix.specialOrthogonalGroup (Fin n) \\u211d) \\u2192 EuclideanSpace \\u211d (Fin n) \\u2192 EuclideanGroup n"}],"docstring":"The matrix entries of the explicit weak rotation to the neutral representative\\nare `C^n` away from the zero vector, including for `n = \\u221e` (smooth) and `n = \\u03c9` (analytic).","instruction":"Translate the docstring into one Lean 4 proposition. Return only the type term, without a theorem name, proof, or Markdown."},"prompt_id":"4509a6d81ee953fd6cc9b9c6fa5192162c8628585127a153361a3134100858ea","round":1,"task_id":"d02"}],"meta":{"model_id":"stepfun-ai/StepFun-Formalizer-7B","model_revision":"fb0dc612761fecd64ebbc489c2a3417e9ea01968","dtype":"float16","base_seed":42,"seeds":{"A-d01-r1-a1":784965497,"A-d01-r1-a2":784965498,"A-d01-r1-a3":784965499,"B-d01-r1-a1":784965497,"C-d01-r1-a1":784965497,"A-d02-r1-a1":3220354503},"generation_params":{"do_sample":true,"temperature":0.7,"top_p":0.95,"top_k":0,"max_new_tokens":1024}}}'))
