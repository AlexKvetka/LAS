"""Локальная проверка: порционный prefill даёт тот же жадный выход, что обычная генерация (крошечная случайная Qwen2, CPU)."""
import ast, sys, torch
from transformers import Qwen2Config, Qwen2ForCausalLM, DynamicCache

source = open('runtime.py', encoding='utf-8').read()
wanted = [n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == 'generate_batch']
torch.manual_seed(0)
model = Qwen2ForCausalLM(Qwen2Config(vocab_size=97, hidden_size=64, intermediate_size=128, num_hidden_layers=2,
                                     num_attention_heads=4, num_key_value_heads=2, max_position_embeddings=4096)).eval()
ids = torch.randint(3, 97, (1, 700))

class Tok:
    pad_token_id = 0
    def __call__(self, text, **kw):
        return {'input_ids': ids.clone()}

scope = {'build_prompt': lambda tok, prompt: 'x', 'PREFILL_CHUNK': 128}
exec(compile(ast.Module(body=wanted, type_ignores=[]), 'runtime.py', 'exec'), scope)
params = {'do_sample': False, 'max_new_tokens': 40, 'eos_token_id': 2}
with torch.inference_mode():
    plain = model.generate(input_ids=ids, attention_mask=torch.ones_like(ids), pad_token_id=0, **params)[:, ids.shape[1]:].tolist()
    # logits_to_keep есть только в новых transformers; здесь 4.43
    original = model.forward
    import functools
    @functools.wraps(original)
    def forward(*a, **k):
        k.pop('logits_to_keep', None)
        return original(*a, **k)
    model.forward = forward
    seen = {}
    original_generate = model.generate
    def spy(*a, **k):
        seen.update(k)
        return original_generate(*a, **k)
    model.generate = spy
    lengths, chunked = scope['generate_batch'](model, Tok(), [{'prompt': {}}], {**params, 'cache_implementation': 'dynamic'})
    assert 'cache_implementation' not in seen and 'past_key_values' in seen, sorted(seen)
print('prompt', lengths, 'new tokens', len(chunked[0]), 'identical to plain generate:', plain == chunked)
sys.exit(0 if plain == chunked else 1)
