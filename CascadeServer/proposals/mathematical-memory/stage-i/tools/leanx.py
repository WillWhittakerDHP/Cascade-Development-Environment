"""Text-level Lean 4 declaration extractor (CE-25 Stage I).

Not an elaborator. It reads namespaces, `open`s and declaration heads, splits each declaration into a statement
(head up to the first top-level `:=`, `where` or leading `|`) and a body, and collects identifier tokens from each.
Resolution of tokens to declarations happens later, against a population, with namespace/open context.
"""
import re

KW = r"(?:theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance|opaque|axiom|example)"
MOD = r"(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|scoped|local)\s+)*"
ATTR = r"(?:@\[[^\]]*\]\s*)*"
DECL = re.compile(rf"^{ATTR}{MOD}{ATTR}{MOD}(?P<kw>{KW})\b\s*(?P<name>[^\s:(\[{{⦃]+)?")
NS = re.compile(r"^namespace\s+([^\s]+)")
SEC = re.compile(r"^(?:noncomputable\s+)?section\b\s*([^\s]*)")
END = re.compile(r"^end\b\s*([^\s]*)")
OPEN = re.compile(r"^(?:open|export)\s+(.*)")
TOK = re.compile(r"(?<![\w'.?!₀-₉])[A-Za-z_Ͱ-Ͽἀ-῿℀-⅏𝒜-𝔷][\w'.₀-₉ᵢ-ᵪ!?Ͱ-Ͽ]*")
COMMENT_LINE = re.compile(r"--.*$")
BLOCK = re.compile(r"/-.*?-/", re.S)
DOC = re.compile(r"/--(.*?)-/\s*$", re.S)


def strip_comments(t):
    # keep line count: replace block comments with same number of newlines
    def rep(m):
        return "\n" * m.group(0).count("\n")
    t = BLOCK.sub(rep, t)
    return "\n".join(COMMENT_LINE.sub("", l) for l in t.split("\n"))


def split_stmt(text):
    """statement part: up to first ':=' / ' where' / newline-'|' at bracket depth 0."""
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if text.startswith(":=", i):
                return text[:i], text[i + 2:]
            if text.startswith(" where", i) and (i + 6 == n or not (text[i + 6].isalnum() or text[i + 6] in "_'")):
                return text[:i], text[i + 6:]
            if c == "|" and i > 0 and text[i - 1] == "\n" or (c == "|" and text[max(0, i - 3):i].strip() == "" and i > 0 and "\n" in text[max(0, i - 8):i]):
                return text[:i], text[i:]
        i += 1
    return text, ""


def extract(raw):
    doc_spans = {}
    for m in re.finditer(r"/--(.*?)-/", raw, re.S):
        end_line = raw.count("\n", 0, m.end())
        doc_spans[end_line] = " ".join(m.group(1).split())[:300]
    t = strip_comments(raw)
    lines = t.split("\n")
    stack = []      # (kind, name)
    opens = []      # list of opened namespaces (flat, approximate scoping by stack depth)
    decls = []
    cur = None
    imports = re.findall(r"^import\s+(\S+)", t, re.M)

    def ns():
        return ".".join(n for k, n in stack if k == "ns" and n)

    def close():
        nonlocal cur
        if cur:
            text = "\n".join(cur["lines"])
            s, b = split_stmt(text)
            cur["stmt"] = s
            cur["body"] = b
            cur["end_line"] = cur["line"] + len(cur["lines"]) - 1
            del cur["lines"]
            decls.append(cur)
            cur = None

    for ln, line in enumerate(lines):
        if not line or line[0] in " \t":
            if cur is not None:
                cur["lines"].append(line)
            continue
        m = NS.match(line)
        if m:
            close(); stack.append(("ns", m.group(1))); continue
        m = SEC.match(line)
        if m and not line.startswith("section_"):
            close(); stack.append(("sec", m.group(1))); continue
        m = END.match(line)
        if m and (line.strip() == "end" or m.group(1)):
            close()
            nm = m.group(1)
            # pop up to matching
            if stack:
                if nm:
                    # namespace end may close dotted namespace A.B opened as one
                    for j in range(len(stack) - 1, -1, -1):
                        if stack[j][1] == nm:
                            del stack[j:]
                            break
                    else:
                        stack.pop()
                else:
                    stack.pop()
            continue
        m = OPEN.match(line)
        if m:
            close()
            for w in m.group(1).replace("in", " ").split():
                if w[0].isalpha() or w[0] == "_":
                    opens.append(w.split("(")[0])
            continue
        m = DECL.match(line)
        if m:
            close()
            kw = m.group("kw")
            name = m.group("name") or ""
            if kw == "example" or (kw == "instance" and (not name or name.startswith(":"))):
                name = ""
            full = name
            if name.startswith("_root_."):
                full = name[7:]
            elif name:
                full = (ns() + "." + name) if ns() else name
            cur = {"kind": kw.split()[0], "name": full, "short": name, "ns": ns(), "opens": list(dict.fromkeys(opens)),
                   "line": ln + 1, "lines": [line[m.end("name") if m.group("name") else m.end():]],
                   "doc": doc_spans.get(ln - 1) or doc_spans.get(ln)}
            continue
        # other top-level command (variable, attribute, #eval, set_option...)
        close()
    close()
    for d in decls:
        d["stmt_toks"] = sorted(set(TOK.findall(d["stmt"])))
        d["body_toks"] = sorted(set(TOK.findall(d["body"])) - set(d["stmt_toks"]))
        d["stmt_len"] = len(d["stmt"])
        d["sorry"] = bool(re.search(r"\bsorry\b|\badmit\b", d["body"]))
        d["stmt_norm"] = " ".join(d["stmt"].split())
        del d["body"]
    return {"imports": imports, "decls": decls}
