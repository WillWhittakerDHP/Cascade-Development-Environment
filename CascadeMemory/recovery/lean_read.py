"""Text-level Lean 4 reader for the recovery map's object stage (CE-35), after CE-25 Stage I's `leanx.py`.

Not an elaborator. It reads a file as top-level commands (a command starts in column 0 and owns the indented lines
after it), follows `namespace`/`section`/`end`, `open` and `variable`, and for each declaration separates the
statement (binders and type) from the body (value, proof, fields or constructors). Everything here is a function of
the file text alone: resolving an identifier to a declaration needs a population and is done in `lean_index.py`.

What it cannot see is said in the result, never guessed: a file it could not decode or split is returned with
`error`; an anonymous instance or an `example` has no name; macros, notation and elaboration are not followed.
"""
import hashlib
import re

READER = "lean-read-4"        # enters every cache key and the stage's inputs: change it when the reading changes

KW = r"(?:theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance|opaque|axiom|example)"
MOD = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|public|meta)\s+)*"
ATTR = r"(?:@\[[^\]]*\]\s*)*"
DECL = re.compile(rf"^{ATTR}{MOD}{ATTR}{MOD}(?P<kw>{KW})(?![\w'.])\s*(?P<name>[^\s:(\[{{⦃]+)?")
NS = re.compile(r"^namespace\s+(\S+)")
SEC = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|public|private|meta)\s+)*section(?![\w'.])[ \t]*(\S*)")
END = re.compile(r"^end(?![\w'.])[ \t]*(\S*)")
OPEN = re.compile(r"^(?:open|export)(?![\w'.])\s*(.*)", re.S)
VARIABLE = re.compile(r"^variable(?![\w'.])\s*(.*)", re.S)
MUTUAL = re.compile(r"^mutual(?![\w'.])")
IMPORT = re.compile(r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)", re.M)
CONTINUES = re.compile(r"^(?:\||where(?![\w'.])|termination_by|decreasing_by|deriving(?![\w'.])|with(?![\w'.])|[)\]}⟩])")
ATTR_ONLY = re.compile(r"^(?:@\[[^\]]*\]\s*)+$")
ID_START = r"A-Za-z_Ͱ-Ͽἀ-῿℀-⅏𝒜-𝔷"
ID_REST = r"\w'.₀-₉ᵢ-ᵪ!?Ͱ-Ͽ"
TOK = re.compile(rf"(?<![\w'.?!₀-₉])[{ID_START}][{ID_REST}]*")
LEX = re.compile(rf"[{ID_START}0-9][{ID_REST}]*|\S")
BLOCK = re.compile(r"/-.*?-/", re.S)
DOCS = re.compile(r"/--(.*?)-/", re.S)
COMMENT_LINE = re.compile(r"--.*$")
OPENERS, CLOSERS = "([{⟨⦃", ")]}⟩⦄"
KEYWORDS = frozenset("""fun λ let have show from by at with do if then else match in where forall exists Type Prop
Sort this open namespace end section variable theorem lemma def abbrev structure inductive class instance example
deriving extends calc using only simp rw exact intro intros apply refine obtain rcases cases induction constructor
omega decide rfl trivial sorry admit""".split())
OBJ_KINDS = frozenset(("def", "abbrev", "structure", "inductive", "class", "opaque", "axiom", "instance"))
STATEMENT_KINDS = frozenset(("theorem",))


def sha(text, n=16):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:n]


def strip_comments(text):
    """Comments out, line numbers kept (a block comment becomes as many newlines as it held)."""
    text = BLOCK.sub(lambda m: "\n" * m.group(0).count("\n"), text)
    return "\n".join(COMMENT_LINE.sub("", line) for line in text.split("\n"))


def norm(text):
    """Normal form used for every textual comparison: lexemes joined by one space. Whitespace and line breaks do
    not enter it; every other character does."""
    return " ".join(LEX.findall(text))


def tokens(text):
    return TOK.findall(text)


def split_statement(text):
    """(statement, body): the statement runs to the first `:=`, ` where` or line-leading `|` outside brackets."""
    depth, n, line_start = 0, len(text), True
    for i, c in enumerate(text):
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth = max(0, depth - 1)
        elif depth == 0:
            if c == ":" and text.startswith(":=", i):
                return text[:i], text[i + 2:]
            if c == "w" and text.startswith("where", i) and (i == 0 or text[i - 1].isspace()) and \
                    (i + 5 == n or not (text[i + 5].isalnum() or text[i + 5] in "_'.")):
                return text[:i], text[i + 5:]
            if c == "|" and line_start and i > 0:
                return text[:i], text[i:]
        if c == "\n":
            line_start = True
        elif not c.isspace():
            line_start = False
    return text, ""


def top_groups(text):
    """Split a binder list / statement into its top-level pieces: bracketed groups and the text between them."""
    out, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in OPENERS:
            if depth == 0:
                if text[start:i].strip():
                    out.append(("text", text[start:i]))
                start = i
            depth += 1
        elif c in CLOSERS and depth:
            depth -= 1
            if depth == 0:
                out.append(("group", text[start:i + 1]))
                start = i + 1
    if text[start:].strip():
        out.append(("text", text[start:]))
    return out


def binder_names(group):
    """Names a binder group binds: `(a b : T)` → a, b; `[inst : C]` → inst; `[C α]` → none."""
    inner = group[1:-1]
    depth = 0
    for i, c in enumerate(inner):
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth = max(0, depth - 1)
        elif c == ":" and depth == 0 and not inner.startswith(":=", i):
            return [w for w in inner[:i].split() if re.fullmatch(rf"[{ID_START}][{ID_REST}]*", w)]
    return []


BINDER_HEAD = re.compile(r"(?:∀|∃!|∃|fun|λ|Σ|Π|∑|∏|⋃|⋂|⨆|⨅)\s*([^,:=()\[\]{}⟨⟩]*?)\s*(?:,|:|=>|↦|∈|⊆|<|≤|\()")


SET_BUILDER = re.compile(rf"\{{\s*([{ID_START}][\w'₀-₉]*)\s*(?:\||:|∈|⊆)")
PATTERN = re.compile(r"(?:fun|λ|∀|∃|obtain|rcases|let|have)\s*⟨([^⟩]*)⟩")
FIELD = re.compile(rf"^\s*\|?\s*([{ID_START}][\w'₀-₉]*(?:\s+[{ID_START}][\w'₀-₉]*)*)\s*(?::|\(|\{{|\[|$)", re.M)


def bound_names(text, fields=False):
    """Identifiers a piece of Lean binds itself: binder groups, quantifier heads, set-builder variables and
    anonymous-constructor patterns; with `fields`, the field and constructor names of a structure or inductive
    body. They are never resolved to declarations."""
    names = set()
    stack = []
    for i, c in enumerate(text):
        if c in OPENERS:
            stack.append(i)
        elif c in CLOSERS and stack:
            j = stack.pop()
            if text[j] in "({[⦃":
                names.update(binder_names(text[j:i + 1]))
    for m in BINDER_HEAD.finditer(text):
        names.update(w for w in m.group(1).split() if re.fullmatch(rf"[{ID_START}][\w'₀-₉]*", w))
    names.update(SET_BUILDER.findall(text))
    for m in PATTERN.finditer(text):
        names.update(re.findall(rf"[{ID_START}][\w'₀-₉]*", m.group(1)))
    if fields:
        for m in FIELD.finditer(text):
            names.update(m.group(1).split())
    return names


def split_conclusion(stmt):
    """(hypotheses, conclusion) of a statement, textually: binder groups before the type's colon and the arrows'
    left sides are hypotheses; what follows the last top-level arrow is the conclusion. None if there is no type."""
    depth, colon = 0, None
    for i, c in enumerate(stmt):
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth = max(0, depth - 1)
        elif c == ":" and depth == 0 and not stmt.startswith(":=", i):
            colon = i
            break
    if colon is None:
        return None
    hyps = [g for kind, g in top_groups(stmt[:colon]) if kind == "group"]
    typ = stmt[colon + 1:]
    parts, depth, start, quantified = [], 0, 0, False
    for i, c in enumerate(typ):
        if c in OPENERS:
            depth += 1
        elif c in CLOSERS:
            depth = max(0, depth - 1)
        elif depth == 0 and c in "∀∃λ" or (depth == 0 and typ.startswith("fun ", i)):
            quantified = True          # an arrow after a binder head belongs to its scope: stop splitting
            break
        elif depth == 0 and c == "→":
            parts.append(typ[start:i])
            start = i + 1
    parts.append(typ[start:])
    return hyps + [p for p in parts[:-1]], parts[-1]


def _commands(lines):
    """Top-level commands: (first line number, text). A line in column 0 starts one unless it continues the last."""
    cur, start = None, 0
    for ln, line in enumerate(lines):
        if line and not line[0].isspace():
            if cur is not None and CONTINUES.match(line):
                cur.append(line)
                continue
            if cur is not None:
                yield start, "\n".join(cur)
            cur, start = [line], ln
        elif cur is not None:
            cur.append(line)
    if cur is not None:
        yield start, "\n".join(cur)


def extract(raw):
    """Read one file. Returns {imports, decls, variables_seen, anonymous, examples} or {error}."""
    docs = {}
    for m in DOCS.finditer(raw):
        docs[raw.count("\n", 0, m.end())] = " ".join(m.group(1).split())[:400]
    text = strip_comments(raw)
    lines = text.split("\n")
    frames = [{"kind": "root", "name": "", "opens": [], "vars": []}]
    decls, examples, anonymous = [], [], 0

    def namespace():
        return ".".join(f["name"] for f in frames if f["kind"] == "ns" and f["name"])

    pending_attr = None
    for ln, cmd in _commands(lines):
        first = cmd.split("\n", 1)[0]
        if ATTR_ONLY.match(cmd.strip()):
            pending_attr = ln
            continue
        m = NS.match(first)
        if m:
            frames.append({"kind": "ns", "name": m.group(1), "opens": [], "vars": []})
            continue
        if MUTUAL.match(first):
            frames.append({"kind": "mutual", "name": "", "opens": [], "vars": []})
            continue
        m = SEC.match(first)
        if m:
            frames.append({"kind": "sec", "name": m.group(1), "opens": [], "vars": []})
            continue
        m = END.match(first)
        if m and (first.strip() == "end" or m.group(1)):
            name = m.group(1)
            if len(frames) > 1:
                if name:
                    for j in range(len(frames) - 1, 0, -1):
                        if frames[j]["name"] == name:
                            del frames[j:]
                            break
                    else:
                        frames.pop()
                else:
                    frames.pop()
            continue
        m = OPEN.match(cmd)
        if m and not DECL.match(first):
            spec = re.sub(r"\b(?:hiding|renaming)\b.*", "", m.group(1), flags=re.S)
            spec = re.sub(r"\([^)]*\)", " ", spec)
            trailing = re.search(r"\bin\b\s*(.*)$", spec, re.S)
            words = [w for w in re.sub(r"\bin\b.*$", "", spec, flags=re.S).split() if w != "scoped"]
            frames[-1]["opens"].extend(w for w in words if re.match(rf"[{ID_START}]", w))
            if not (trailing and trailing.group(1).strip()):
                continue
            cmd = trailing.group(1).strip()          # `open X in theorem …` on one line: read the declaration
            first = cmd.split("\n", 1)[0]
        m = VARIABLE.match(cmd)
        if m:
            frames[-1]["vars"].extend(g for kind, g in top_groups(m.group(1)) if kind == "group")
            continue
        m = DECL.match(cmd)
        if not m:
            pending_attr = None
            continue                                  # any other command (#eval, notation, set_option, …)
        kw = m.group("kw").split()[0]
        kw = "theorem" if kw == "lemma" else kw
        name = (m.group("name") or "").rstrip(".")
        rest = cmd[m.end("name") if m.group("name") else m.end():]
        if rest.startswith("{") and m.group("name") and m.group("name").endswith("."):
            rest = rest[rest.index("}") + 1:] if "}" in rest else rest      # universe list `name.{u}`
        if kw == "example" or (kw == "instance" and (not name or name.startswith(":") or name == "priority")):
            if kw == "example":
                stmt, body = split_statement(cmd[m.end():])
                examples.append({"line": ln + 1, "text": norm(stmt + " := " + body)[:600], "ns": namespace(),
                                 "opens": _opens(frames)})
            else:
                anonymous += 1
            pending_attr = None
            continue
        ns = namespace()
        full = name[7:] if name.startswith("_root_.") else ((ns + "." + name) if ns else name)
        stmt, body = split_statement(rest)
        variables = [g for f in frames for g in f["vars"]]
        doc_line = ln - 1 if pending_attr is None else pending_attr - 1
        d = {"kind": kw, "name": full, "short": name, "ns": ns, "opens": _opens(frames), "line": ln + 1,
             "end_line": ln + cmd.count("\n") + 1, "doc": docs.get(doc_line) or docs.get(ln) or docs.get(ln - 1),
             "stmt": stmt.strip(), "body": body.strip(), "variables": variables}
        pending_attr = None
        decls.append(d)
    for d in decls:
        _finish(d)
    return {"imports": IMPORT.findall(text), "decls": decls, "examples": examples, "anonymous_instances": anonymous}


def _opens(frames):
    return list(dict.fromkeys(o for f in frames for o in f["opens"]))


def _finish(d):
    """Derived fields of a declaration: which section variables enter it, normal forms, hashes, tokens."""
    stmt, body = d.pop("stmt"), d.pop("body")
    mentioned = set(tokens(stmt)) | (set(tokens(body)) if d["kind"] != "theorem" else set())
    mentioned |= {t.split(".")[0] for t in mentioned}
    included, changed = [None] * len(d["variables"]), True
    names_of = [binder_names(g) for g in d["variables"]]
    while changed:                                   # a variable enters when the statement, or one that entered,
        changed = False                              # names it; an instance binder enters with what it speaks of
        for i, g in enumerate(d["variables"]):
            if included[i]:
                continue
            named = set(names_of[i])
            if (named & mentioned) or (g[0] == "[" and not named and set(tokens(g)) & mentioned and
                                       _inst_follows(g, d["variables"], included, names_of, mentioned)):
                included[i] = True
                mentioned |= set(tokens(g))
                changed = True
    ctx = " ".join(g for i, g in enumerate(d["variables"]) if included[i])
    d["context"] = norm(ctx)
    d["stmt_norm"] = norm(stmt)
    d["body_norm_hash"] = sha(norm(body)) if body else None
    d["stmt_hash"] = sha(d["context"] + " ⊢ " + d["stmt_norm"])
    d["text_hash"] = sha(d["kind"] + "|" + d["context"] + " ⊢ " + d["stmt_norm"] + " := " + norm(body))
    d["has_body"] = bool(body)
    d["sorry"] = bool(re.search(r"(?<![\w'.])(?:sorry|admit)(?![\w'.])", body))
    d["bound"] = sorted(bound_names(ctx + " " + stmt))
    d["body_bound"] = sorted(bound_names(body, fields=d["kind"] in ("structure", "inductive", "class"))) \
        if d["kind"] != "theorem" else []
    d["stmt_toks"] = sorted(set(tokens(ctx + " " + stmt)) - KEYWORDS)
    d["body_toks"] = sorted(set(tokens(body)) - set(d["stmt_toks"]) - KEYWORDS)
    d["stmt_raw"], d["body_raw"] = (ctx + " " + stmt).strip() if ctx else stmt, body
    del d["variables"]


def _inst_follows(group, variables, included, names_of, mentioned):
    """An anonymous instance binder `[C α β]` enters when every section variable it names has entered."""
    toks = set(tokens(group))
    for i, names in enumerate(names_of):
        if set(names) & toks and not (included[i] or set(names) & mentioned):
            return False
    return True
