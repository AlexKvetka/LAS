"""Read published TeX while retaining the original line numbers."""

import re

# Match control words and control symbols before percent signs, so \% survives
# while the percent sign after \\ starts a comment.
COMMENT_TOKENS = re.compile(r"\\(?:[A-Za-z@]+|[^\n])|%[^\n]*")
BLOCK_TOKENS = re.compile(r"\\(?:begin|end)\s*\{comment\}|\\(?:[A-Za-z@]+|[^\n])")
EDITORIAL = re.compile(r'[\u0400-\u052f\u2de0-\u2dff\ua640-\ua69f«»]|\bThm\s*\d+\s*\(', re.I)


def published_lines(tex):
    without_comments = COMMENT_TOKENS.sub(
        lambda match: "" if match[0].startswith("%") else match[0], tex
    )
    parts = []
    hidden = None
    depth = 0
    start = 0

    def hide(text):
        return "\n" * text.count("\n")

    for match in BLOCK_TOKENS.finditer(without_comments):
        token = match[0]
        between = without_comments[start:match.start()]
        parts.append(hide(between) if hidden else between)
        start = match.end()
        if hidden == "comment":
            if re.fullmatch(r"\\end\s*\{comment\}", token):
                hidden = None
        elif hidden == "false":
            if token == r"\if" or (token.startswith(r"\if") and token[3:].isalpha()):
                depth += 1
            elif token == r"\fi":
                depth -= 1
                if depth == 0:
                    hidden = None
        elif token == r"\iffalse":
            hidden, depth = "false", 1
        elif re.fullmatch(r"\\begin\s*\{comment\}", token):
            hidden = "comment"
        else:
            parts.append(token)
            continue
        parts.append(hide(token))

    if hidden:
        raise ValueError(f"Unclosed TeX {hidden} block")
    parts.append(without_comments[start:])
    return "".join(parts).split("\n")


def article_query(lines, fragments):
    last_end = 0
    texts = []
    for fragment in fragments:
        start, end = fragment["lines"]
        text = fragment["text"]
        original = "\n".join(lines[start - 1:end])
        if not (last_end < start <= end <= len(lines) and text.strip()
                and text.count("\n") == end - start and text in original):
            raise ValueError(f"Invalid published TeX fragment at lines {start}–{end}")
        texts.append(text)
        last_end = end
    query = "\n".join(texts)
    if not query or EDITORIAL.search(query):
        raise ValueError("Empty query or editorial markup in a TeX fragment")
    labels = set(re.findall(r"\\label\{([^}]+)\}", query))
    references = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", query))
    if references - labels:
        raise ValueError(f"Missing TeX references: {sorted(references - labels)}")
    return query
