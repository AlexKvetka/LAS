from search import addition, run, target


class Fake:
    def search(self, requests, top_k):
        self.query = requests[0][1]
        return [(["a"], None)]

    def context(self, request_id, ranking, max_chars, reason=None):
        return {"context": [] if request_id == "none" else [{"name": "a"}]}


def test_target():
    assert target("source:A.b_c/d01") == "A.b_c"


def test_no_silent_losses():
    rows = [{"step_id": "source:x/1", "text": "t"}, {"step_id": "source:x/2", "text": " "},
            {"step_id": "source:none/1", "text": "t"}, {"step_id": "source:x/3", "status": "abstain", "reason": "up"}]
    out = list(run(rows, Fake()))
    assert [r["step_id"] for r in out] == [r["step_id"] for r in rows]
    assert [r.get("reason") for r in out] == [None, "empty_text", "empty_context", "up"]


def test_only_typed_symbols_in_query():
    symbols = [{"symbol": "c", "lean_type": "ℝ"}, {"symbol": "g", "lean_type": None}]
    assert addition(symbols) == "c ℝ"
    fake = Fake()
    list(run([{"step_id": "source:x/1", "text": "t", "symbols": symbols}], fake))
    assert fake.query.endswith("c ℝ")
