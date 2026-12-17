"""Validate the JSON records shared by the step agents."""
STATUSES = {"proved", "closed_by_library", "unproven", "not_formalized",
            "abstain", "assumed_obvious", "refuted"}
OUTCOMES = {"lean": {"accepted", "rejected"}, "strict": {"эквивалентно", "не установлено"},
            "judge": {"equivalent", "different", "unknown"}}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def nonempty(value):
    return isinstance(value, str) and bool(value.strip())


def fields(row, **checks):
    require(isinstance(row, dict), "Expected a record")
    for key, check in checks.items():
        require(key in row and check(row[key]), f"Invalid {key} in {row.get('id')!r}")


def strings(value):
    return isinstance(value, list) and all(map(nonempty, value))


def link(row, parent, field):
    fields(row, id=nonempty, **{field: nonempty})
    head, _, tail = row["id"].rpartition("/")
    require((head, row[field]) == (parent, parent) and nonempty(tail),
            f"Broken {field} in {row['id']!r}")


def validate(records):
    ids, sources, attempts = set(), {}, {}

    def claim(key):
        require(key not in ids, f"Duplicate ID {key!r}")
        ids.add(key)

    for step in records:
        fields(step, source=lambda x: isinstance(x, dict), kind=nonempty,
               status=lambda x: nonempty(x) and x in STATUSES, reason=nonempty,
               attempts=lambda x: isinstance(x, list))
        if step["status"] == "refuted":
            fields(step, proof=nonempty)
        source = step["source"]
        fields(source, id=nonempty, file=nonempty, name=nonempty, evidence=nonempty)
        require(source["id"].startswith("source:") and nonempty(source["id"][7:]),
                f"Invalid source ID {source['id']!r}")
        if source["id"] not in sources:
            claim(source["id"])
            sources[source["id"]] = source
        require(sources[source["id"]] == source, f"Conflicting source {source['id']!r}")
        link(step, source["id"], "source_id")
        claim(step["id"])
        for a in step["attempts"]:
            link(a, step["id"], "step_id")
            fields(a, evidence=nonempty, context=lambda x: x is None or strings(x),
                   missing_deps=lambda x: x is None or strings(x), lean_errors=strings,
                   term=lambda x: x is None or isinstance(x, str),
                   usage=lambda x: isinstance(x, dict),
                   reused_from=lambda x: x is None or nonempty(x))
            require((a["context"] is None) == (a["missing_deps"] is None),
                    f"Missing context or dependency comparison in {a['id']}")
            require(not set(a["context"] or []).intersection(a["missing_deps"] or []),
                    f"Reported missing dependency found in {a['id']}")
            number = lambda x: x is None or (type(x) is int and x >= 0)
            fields(a["usage"], input_tokens=number, output_tokens=number)
            if "prompt_ref" in a:
                fields(a, prompt_ref=nonempty)
            claim(a["id"])
            attempts[a["id"]] = a
            for kind, outcomes in OUTCOMES.items():
                require(kind in a, f"Missing {kind} field in {a['id']}")
                v = a[kind]
                if v is None:
                    continue
                link(v, a["id"], "attempt_id")
                fields(v, evidence=nonempty, outcome=lambda x: nonempty(x) and x in outcomes,
                       details=lambda x: isinstance(x, dict))
                require(v["id"] == f"{a['id']}/{kind}", f"Invalid {kind} verdict ID")
                claim(v["id"])
    for a in attempts.values():
        if a["reused_from"] is not None:
            src = attempts.get(a["reused_from"])
            require(src is not None and src["reused_from"] is None
                    and all(src[k] == a[k] for k in ("step_id", "context", "term", "usage")),
                    f"Broken reused_from in {a['id']}")
