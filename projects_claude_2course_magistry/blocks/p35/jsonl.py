import json
import os
from collections import Counter
from pathlib import Path
from tempfile import NamedTemporaryFile

HERE = Path(__file__).resolve().parent
LABELS = {"same", "corrupt", "other_true"}
VERDICTS = {"same", "different", "unsure"}


def read_rows(path, valid):
    rows, dropped = {}, Counter()
    with path.open(encoding="utf-8") as source:
        for line in source:
            try:
                row = json.loads(line)
            except ValueError:
                dropped["invalid_json"] += 1
                continue
            key = row.get("id") if isinstance(row, dict) else None
            if type(key) not in (str, int) or key == "" or not valid(row):
                dropped["invalid_record"] += 1
            elif key in rows:
                dropped["duplicate_id"] += 1
            else:
                rows[key] = row
    return rows, dropped


def counts(accepted, dropped):
    return {"received": accepted + sum(dropped.values()), "accepted": accepted,
            "discarded": sum(dropped.values()), "reasons": dict(dropped)}


def write_path(path):
    path = path.resolve()
    if not path.is_relative_to(HERE):
        raise ValueError("Output paths must stay within P35")
    return path


def write_atomic(path, lines):
    with NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                            delete=False) as out:
        temporary = Path(out.name)
        try:
            for line in lines:
                out.write(json.dumps(line, ensure_ascii=False) + "\n")
            out.close()
            os.replace(temporary, path)
        finally:
            temporary.unlink(missing_ok=True)
