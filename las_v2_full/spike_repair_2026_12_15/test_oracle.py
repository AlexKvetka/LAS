#!/usr/bin/env python3
"""Тесты oracle.py — офлайн-верификатор SPIKE-набора (синтетические фикстуры)."""
import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent))
from oracle import SpikeOracle


@pytest.fixture()
def fixture(tmp_path):
    tr = [
        {"step_id": "A01_OK", "mode": "prove", "statement": "S1", "proof": "good proof"},
        {"step_id": "A01_BAD", "mode": "prove", "statement": "S1", "proof": "bad proof"},
        {"step_id": "B01_OK", "mode": "prove", "statement": "S2", "proof": "good b"},
    ]
    results = [
        {"id": "A01_OK", "ok": True, "errors": [], "axioms": ["propext"]},
        {"id": "A01_BAD", "ok": False, "errors": ["line1 error", "line2"], "errors_full": "x"},
        {"id": "B01_OK", "ok": True, "errors": []},
    ]
    (tmp_path / "translations.json").write_text(json.dumps(tr))
    (tmp_path / "results.json").write_text(json.dumps(results))
    (tmp_path / "families.json").write_text(json.dumps({"families": {
        "quad_pos": {"split": "train", "n": 1, "ids": ["A01"]},
        "stat_point": {"split": "eval", "n": 1, "ids": ["B01"]}}}))
    return SpikeOracle(tmp_path).load_results("results.json")


def test_reference_accepted(fixture):
    v = fixture.verify("A01_BAD", "S1", "good proof")
    assert v["ok"] is True and v["error"] is None


def test_known_bad_rejected_with_real_error(fixture):
    v = fixture.verify("A01_BAD", "S1", "bad proof")
    assert v["ok"] is False and "line1 error" in v["error"]


def test_unknown_draft_flagged(fixture):
    v = fixture.verify("A01_BAD", "S1", "something else")
    assert v["ok"] is False and "unknown draft" in v["error"]


def test_ok_task_reference(fixture):
    assert fixture.verify("A01_OK", "S1", "good proof")["ok"] is True
    # эталон B01 не подходит для A01
    assert fixture.verify("A01_OK", "S1", "good b")["ok"] is False


def test_repair_targets_split(fixture):
    all_t = fixture.repair_targets()
    assert [t["task_id"] for t in all_t] == ["A01_BAD"]
    assert all_t[0]["error"]
    assert fixture.repair_targets(split="train") == all_t
    assert fixture.repair_targets(split="eval") == []
