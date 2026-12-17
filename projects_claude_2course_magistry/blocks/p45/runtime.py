"""Extend only the prompt formatting in the frozen P31 runtime."""

from inspect import getsource


def header_lines(prompt):
    if "header" not in prompt:
        return []
    return [
        "Namespace and open commands in the target file:",
        *prompt["header"],
        "Use fully qualified names for definitions and theorems.",
    ]


def enrich_template(template):
    start = "def build_prompt(tokenizer, prompt):"
    header = '    if prompt["context"]:'
    fields = '                problem.append(declaration["docstring"])'
    for marker in (start, header, fields):
        if template.count(marker) != 1:
            raise ValueError(f"Unexpected P31 prompt template: {marker}")
    return (template.replace(start, getsource(header_lines) + "\n\n" + start)
            .replace(header, "    problem.extend(header_lines(prompt))\n" + header)
            .replace(fields, fields + '''
            if "body" in declaration:
                problem.append(f"Source definition:\\n{declaration['body']}")
            if "usage" in declaration:
                problem.append(f"Example theorem:\\n{declaration['usage']}")'''))
