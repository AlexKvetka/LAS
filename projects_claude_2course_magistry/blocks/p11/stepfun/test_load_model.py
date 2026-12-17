from contextlib import ExitStack, redirect_stdout
from io import StringIO
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from stepfun import kernel_template


class OutOfMemoryError(RuntimeError):
    pass


class Model:
    def __init__(self, device_map):
        self.hf_device_map = device_map

    def named_parameters(self):
        return [("weight", SimpleNamespace(device=SimpleNamespace(type="cuda")))]

    def named_buffers(self):
        return []

    def eval(self):
        return self


class LoadModelTest(unittest.TestCase):
    def setUp(self):
        self.cuda = SimpleNamespace(
            is_available=lambda: True,
            device_count=Mock(return_value=2),
            get_device_properties=lambda index: SimpleNamespace(total_memory=16 * 2**30),
            mem_get_info=lambda index: ((15 - index) * 2**30, 16 * 2**30),
            get_device_name=lambda index: f"stub GPU {index}",
            OutOfMemoryError=OutOfMemoryError,
            empty_cache=Mock(),
        )
        self.load = Mock()
        self.quantization = Mock()
        self.tokenizer = SimpleNamespace(pad_token_id=None, eos_token="<eos>")
        self.stdout = StringIO()
        self.meta = {"model_id": "stub/model", "model_revision": "revision"}
        contexts = ExitStack()
        self.addCleanup(contexts.close)
        contexts.enter_context(redirect_stdout(self.stdout))
        contexts.enter_context(patch.object(kernel_template, "find_spec", return_value=True))
        contexts.enter_context(patch.dict(sys.modules, {
            "torch": SimpleNamespace(cuda=self.cuda, float16="float16"),
            "transformers": SimpleNamespace(
                AutoModelForCausalLM=SimpleNamespace(from_pretrained=self.load),
                AutoTokenizer=SimpleNamespace(from_pretrained=Mock(return_value=self.tokenizer)),
                BitsAndBytesConfig=self.quantization,
            ),
        }))

    def test_fp16_uses_automatic_placement_and_gpu_budgets(self):
        self.load.return_value = Model({"first": 0, "second": "cuda:1"})
        model, tokenizer = kernel_template.load_model(self.meta)
        self.assertIs(model, self.load.return_value)
        self.assertEqual(tokenizer.pad_token, "<eos>")
        self.load.assert_called_once_with(
            "stub/model", revision="revision", torch_dtype="float16", device_map="auto",
            max_memory={0: 15 * 2**30 - 512 * 2**20, 1: 14 * 2**30 - 512 * 2**20, "cpu": 0},
        )
        self.assertEqual(self.meta["dtype"], "float16")
        self.assertRegex(self.stdout.getvalue(), r"loaded float16 on 2 GPU\(s\) in \d+\.\d+ s")

    def test_rejects_cpu_and_disk_placement(self):
        for device in ("cpu", "disk"):
            with self.subTest(device=device):
                self.load.return_value = Model({"layer": device})
                with self.assertRaisesRegex(RuntimeError, rf"layer on {device}.*CPU and disk offload"):
                    kernel_template.load_model(self.meta)
        self.quantization.assert_not_called()

    def test_retries_in_int8_after_oom_or_offload(self):
        self.cuda.device_count.return_value = 1
        for first_result in (OutOfMemoryError(), Model({"layer": "disk"})):
            with self.subTest(first_result=type(first_result).__name__):
                self.load.reset_mock(side_effect=True)
                self.quantization.reset_mock()
                self.cuda.empty_cache.reset_mock()
                int8_model = Model({"": 0})
                self.load.side_effect = [first_result, int8_model]
                model, _ = kernel_template.load_model(self.meta)
                self.assertIs(model, int8_model)
                first, retry = self.load.call_args_list
                self.assertEqual(first.kwargs["device_map"], "auto")
                self.assertEqual(retry.kwargs, {
                    **first.kwargs, "quantization_config": self.quantization.return_value,
                })
                self.quantization.assert_called_once_with(
                    load_in_8bit=True, llm_int8_enable_fp32_cpu_offload=False,
                )
                self.cuda.empty_cache.assert_called_once_with()
                self.assertEqual(self.meta["dtype"], "int8")
                self.assertRegex(self.stdout.getvalue(), r"loaded int8 on 1 GPU\(s\) in \d+\.\d+ s")

    def test_rejects_offload_after_int8_retry(self):
        self.cuda.device_count.return_value = 1
        self.load.side_effect = [OutOfMemoryError(), Model({"layer": "cpu"})]
        with self.assertRaisesRegex(RuntimeError, "layer on cpu.*CPU and disk offload"):
            kernel_template.load_model(self.meta)
