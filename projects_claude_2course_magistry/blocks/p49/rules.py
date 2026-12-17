import re


IDENT = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
CODE = re.compile(r"(`+)([^`\n]+)\1")
WORDS = re.compile(r"[^\W\d_]+", re.UNICODE)
PLACEHOLDER = re.compile(
    r"(?:todo|tbd|sorry|fixme|n/?a|(?:an? |the )?(?:auxiliary|helper|technical|supporting) "
    r"(?:lemma|theorem)(?: (?:for|used in) .+)?|(?:a |the )?(?:lemma|theorem|proof|result))", re.I
)
EXPLICIT_REFERENCE = re.compile(
    rf"\b(?:see(?: also)?|using (?:the )?(?:lemma|theorem)|(?:from|of|by) (?:the )?(?:lemma|theorem)|"
    rf"(?:lemma|theorem|declaration) named|(?:follows|derived) from)\s+(?P<quote>[`«‘]?)(?P<name>{IDENT})", re.I
)
CLAIM = re.compile(
    r"[=≤≥<>↔→∣∈≠≈⊆⊂⊇∉≡]|\b(?:is|are|was|were|be|has|have|had|can|must|iff|"
    r"exists?|equals?|implies|imply|holds?|lies|lie|coincides?|commutes?|yields?|gives?|"
    r"preserves?|satisf(?:y|ies)|vanish(?:es)?|divides?|contains?|bounds?|acts?|maps?|"
    r"admits?|tends?|converges?|follows?|determines?|agrees?|corresponds?|reduces?|"
    r"transforms?|changes?|represents?|belongs?|depends?|at (?:most|least)|"
    r"(?:less|greater|more|smaller|larger) than|equal to|if and only if|равн\w*|являет\w*|существ\w*|"
    r"принадлеж\w*|совпада\w*|следу\w*|больше|меньше)\b", re.I
)


def uninformative(doc):
    text = doc.strip().strip("*#_ .:!?—-\t\n")
    return not WORDS.search(text) or bool(PLACEHOLDER.fullmatch(text))


def refers_to_declaration(doc, name, declarations):
    own = {name, name.rsplit(".", 1)[-1]}
    quoted = {token for match in CODE.finditer(doc) for token in re.findall(IDENT, match[2])
              if len(token) > 1}
    explicit = {match['name'] for match in EXPLICIT_REFERENCE.finditer(doc)}
    distinctive = {token for token in re.findall(IDENT, doc) if compound_token(token)}
    if any(declarations.get(token) for token in (quoted | explicit | distinctive) - own):
        return True
    return any(match['name'] not in own and (compound_token(match['name']) or
               (match['quote'] and len(match['name']) > 1)) for match in EXPLICIT_REFERENCE.finditer(doc))


def compound_token(token):
    if re.fullmatch(r"[^\W\d_](?:_[^\W\d_]|_\d+)+", token):
        return False  # Mathematical subscripts, e.g. x_i or x_0.
    return ('.' in token or '_' in token
            or bool(re.search(r"[a-z][A-Z]|[A-Z][a-z]+[A-Z]", token)))


def compound_lean_name(doc):
    return any(compound_token(token) for match in CODE.finditer(doc)
               for token in re.findall(IDENT, match[2]))


def fewer_than_eight_words(doc):
    return len(WORDS.findall(CODE.sub(' ', doc))) < 8


def no_assertion(doc):
    return not CLAIM.search(doc)


def long_type(lean_type):
    return len(lean_type) > 600


BINDER = re.compile(r"([({⦃\[])\s*((?:[^\W\d][\w']*\s+)*[^\W\d][\w']*)\s*:(?!=)")
BARE_BINDER = re.compile(r"(?:∀|∃|\bfun)\s+((?:[^\W\d][\w']*\s+)*[^\W\d][\w']*)\s*(?=[,:]|=>)")
TYPE_TOKEN = re.compile(rf"{IDENT}|\d+|[^\s]")


def type_key(lean_type):
    # Keep constants and operators. Ignore layout, universe numbers and binder names.
    universes = {}
    text = re.sub(r"\bu_\d+\b", lambda m: f"u_#{universes.setdefault(m[0], len(universes))}", lean_type)
    tokens = TYPE_TOKEN.findall(text)
    binders = [(match.start(2), match[2]) for match in BINDER.finditer(lean_type)]
    binders += [(match.start(1), match[1]) for match in BARE_BINDER.finditer(lean_type)]
    names = [name for _, group in sorted(binders) for name in group.split()]
    if len(names) != len(set(names)):
        return tuple(tokens)  # Repeated binder names may shadow each other.
    renamed = {name: f"#{index}" for index, name in enumerate(names)}
    return tuple(renamed.get(head, head) + dot + tail for token in tokens
                 for head, dot, tail in [token.partition('.')])


def near_duplicate(lean_type, seen):
    return seen.get(type_key(lean_type))
