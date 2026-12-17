#!/usr/bin/env python3
"""Экспорт очищенных текстовых транскриптов сессий Claude/Codex/Kimi по проекту LAS."""
from __future__ import annotations
import glob, json, re
from datetime import datetime, timezone
from pathlib import Path

HOME = Path("/home/[user]")
OUT = Path(__file__).resolve().parents[1] / "chat_history"
TARGET_CWD = "/home/[user]/claude_2course_magistry"

REDACTIONS = [
    (re.compile(r"\b\d{8,10}:[A-Za-z0-9_-]{35}\b"), "[REDACTED_TG_TOKEN]"),
    (re.compile(r"\b(?:sk|ghp|gho|ghs|glpat)-[A-Za-z0-9_-]{16,}\b"), "[REDACTED_KEY]"),
    (re.compile(r"\beyJ[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}\b"), "[REDACTED_JWT]"),
    (re.compile(r"-----BEGIN [A-Z ]*PRIVATE KEY-----.*?-----END [A-Z ]*PRIVATE KEY-----", re.S), "[REDACTED_PRIVATE_KEY]"),
    (re.compile(r"\b712603590\b"), "[REDACTED_CHAT_ID]"),
    (re.compile(r"(?i)(bearer\s+)[A-Za-z0-9._-]{20,}"), r"\1[REDACTED]"),
    (re.compile(r"(?i)(api[_-]?key|password|passwd|secret|token)([\"'\s:=]+)[A-Za-z0-9._-]{12,}"), r"\1\2[REDACTED]"),
]
SKIP_PREFIXES = ("<system-reminder", "<cron-fire", "# AGENTS.md instructions", "<environment_context>", "<INSTRUCTIONS>", "The following AGENTS.md file(s)")


def clean_text(s: str) -> str:
    s = re.sub(r"\[user image attachment\].*?(?=\n\n|\Z)", "[вложение изображения опущено]", s, flags=re.S)
    for rx, repl in REDACTIONS:
        s = rx.sub(repl, s)
    return s.strip()


def ts_fmt(ts) -> str:
    try:
        if isinstance(ts, (int, float)):
            if ts > 1e11: ts /= 1000
            return datetime.fromtimestamp(ts, tz=timezone.utc).astimezone().strftime("%Y-%m-%d %H:%M:%S %Z")
        return datetime.fromisoformat(str(ts).replace("Z", "+00:00")).astimezone().strftime("%Y-%m-%d %H:%M:%S %Z")
    except Exception:
        return ""


def extract_kimi(path: Path):
    turns = []
    for line in path.open(encoding="utf-8", errors="replace"):
        try: d = json.loads(line)
        except Exception: continue
        if d.get("type") != "context.append_message": continue
        m = d.get("message") or {}
        role = m.get("role")
        if role not in ("user", "assistant"): continue
        parts = [c.get("text", "") for c in (m.get("content") or []) if isinstance(c, dict) and c.get("type") == "text"]
        txt = "\n".join(p for p in parts if p).strip()
        if not txt or txt.startswith(SKIP_PREFIXES): continue
        turns.append((ts_fmt(d.get("time")), role, clean_text(txt)))
    return turns


def extract_codex(path: Path):
    turns = []
    for line in path.open(encoding="utf-8", errors="replace"):
        try: d = json.loads(line)
        except Exception: continue
        if d.get("type") != "response_item": continue
        p = d.get("payload") or {}
        if p.get("type") != "message" or p.get("role") not in ("user", "assistant"): continue
        parts = [c.get("text", "") for c in (p.get("content") or []) if isinstance(c, dict) and c.get("type") in ("input_text", "output_text", "text")]
        txt = "\n".join(p for p in parts if p).strip()
        if not txt or txt.startswith(SKIP_PREFIXES): continue
        turns.append((ts_fmt(d.get("timestamp")), p["role"], clean_text(txt)))
    return turns


def extract_claude(path: Path):
    turns = []
    for line in path.open(encoding="utf-8", errors="replace"):
        try: d = json.loads(line)
        except Exception: continue
        if d.get("isMeta") or d.get("type") not in ("user", "assistant"): continue
        m = d.get("message") or {}
        content = m.get("content")
        if isinstance(content, str):
            txt = content
        elif isinstance(content, list):
            txt = "\n".join(c.get("text", "") for c in content if isinstance(c, dict) and c.get("type") == "text")
        else:
            continue
        txt = txt.strip()
        if not txt or txt.startswith(SKIP_PREFIXES) or "tool_result" in txt[:30]: continue
        turns.append((ts_fmt(d.get("timestamp")), d["type"], clean_text(txt)))
    return turns


def codex_cwd(path: Path) -> str:
    try:
        with path.open(encoding="utf-8", errors="replace") as f:
            for _ in range(8):
                line = f.readline()
                if not line: break
                d = json.loads(line)
                if d.get("type") == "session_meta":
                    return (d.get("payload") or {}).get("cwd") or ""
    except Exception:
        pass
    return ""


def main():
    sessions = []
    for prof, pattern, extractor in [
        ("K3 (Kimi F3)", str(HOME / ".kimi-code-f3/sessions/wd_claude_2course_magistry_*/*/agents/main/wire.jsonl"), extract_kimi),
        ("K8 (Kimi F8)", str(HOME / ".kimi-code-f8/sessions/wd_claude_2course_magistry_*/*/agents/main/wire.jsonl"), extract_kimi),
        ("Claude", str(HOME / ".claude/projects/-home-arapus-claude-2course-magistry/*.jsonl"), extract_claude),
    ]:
        for fp in sorted(glob.glob(pattern)):
            p = Path(fp)
            sid = p.parents[2].name.replace("session_", "") if p.stem == "wire" else p.stem
            sessions.append((prof, sid, p, extractor))
    for prof, base in [("X3 (Codex default)", HOME / ".codex/sessions"), ("X7 (Codex F7)", HOME / ".codex-f7/sessions")]:
        for fp in sorted(glob.glob(str(base / "2026/*/*/*.jsonl"))):
            p = Path(fp)
            if codex_cwd(p) == TARGET_CWD:
                sessions.append((prof, p.stem, p, extract_codex))
    # k8-сессия по тезисам LAS в claude_vibecode
    for fp in glob.glob(str(HOME / ".kimi-code-f8/sessions/wd_claude_vibecode_*/session_d8cc3837-*/agents/main/wire.jsonl")):
        p = Path(fp)
        sessions.append(("K8 (Kimi F8, тезисы LAS)", p.parents[2].name.replace("session_", ""), p, extract_kimi))

    index_rows = []
    for prof, sid, path, extractor in sessions:
        if sid.startswith("rollout-"):
            parts = sid.split("-")
            sid = "-".join(parts[-5:])
        turns = extractor(path)
        if not turns: continue
        user_turns = [t[2] for t in turns if t[1] == "user" and not t[2].startswith("<command-")]
        first_user = next((t[2].replace("\n", " ")[:140] for t in turns if t[1] == "user"), "")
        # исключаем короткий личный оффтоп, не относящийся к исследованию
        research_kw = re.compile(r"(?i)las|lean|physlib|mathlib|тезис|научн|магистр|формализац|доказател|агент|репозитор|доклад|стать|stepfun|graphwalk|bm25|claude_vibecode|2course")
        if len(user_turns) <= 2 and not research_kw.search(" ".join(user_turns)):
            continue
        agent_dir = re.sub(r"[^a-z0-9]+", "_", prof.lower()).strip("_")
        date = (turns[0][0] or "unknown")[:10]
        out_dir = OUT / agent_dir
        out_dir.mkdir(parents=True, exist_ok=True)
        out_path = out_dir / f"{date}_{sid[:12]}.md"
        redactions = 0
        lines = [f"# Сессия {prof}", "", f"- Источник: `{path.name}`", f"- Начало: {turns[0][0]}", f"- Сообщений: {len(turns)}", "", "---", ""]
        for ts, role, txt in turns:
            if "[REDACTED" in txt: redactions += txt.count("[REDACTED")
            lines.extend([f"## {'Пользователь' if role == 'user' else 'Ассистент'} — {ts}", "", txt, ""])
        out_path.write_text("\n".join(lines), encoding="utf-8")
        index_rows.append((turns[0][0], prof, sid[:12], len(turns), redactions, str(out_path.relative_to(OUT)), first_user))

    index_rows.sort()
    idx = ["# История работы с агентами по проекту LAS", "",
           "Очищенные текстовые транскрипты пользовательских и агентских сообщений (без системных промптов, бинарных вложений и служебных tool-дампов). Токены, ключи и идентификаторы чатов автоматически замаскированы как `[REDACTED_*]`.", "",
           "| Дата | Агент / профиль | Сессия | Сообщений | Масок | Файл | Первый запрос |", "|---|---|---|---:|---:|---|---|"]
    for dt, prof, sid, n, red, rel, first in index_rows:
        idx.append(f"| {dt[:16]} | {prof} | `{sid}` | {n} | {red} | [{rel}]({rel}) | {first.replace('|', '/')} |")
    (OUT / "INDEX.md").write_text("\n".join(idx) + "\n", encoding="utf-8")
    print(f"exported {len(index_rows)} sessions -> {OUT}")


if __name__ == "__main__":
    main()
