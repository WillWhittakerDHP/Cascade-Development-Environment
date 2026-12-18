"""Text stage (CE-35), shared reading of a record's Markdown: blocks, sections, sentences, normal forms.

Standard library only, deterministic. A block is a heading, a paragraph, one list entry, a fenced code block or a
rule; every block knows the line it starts on, the heading it sits under and whether it lies in the migration tail
(the block of register boilerplate a migrated card carries after its last horizontal rule)."""
import re

HEADING = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
LIST_ITEM = re.compile(r"^(\s*)(?:[-*+]|\d{1,3}[.)])\s+")
RULE = re.compile(r"^\s*(?:-{3,}|\*{3,}|_{3,})\s*$")
FENCE = re.compile(r"^\s*(```|~~~)")
MIGRATED_FROM = re.compile(r"^\*?_?Migrated from the earlier register", re.I)
WORD = re.compile(r"[A-Za-z0-9][A-Za-z0-9'’_-]*")
# a card key: eight letters and digits, no 0 1 i l o u, starting with a letter, at least two digits (FORMAT.md §1)
KEY = re.compile(r"(?<![\w/.-])([a-hjkmnp-tv-z][a-hjkmnp-tv-z2-9]{7})(?![\w-])")
URL = re.compile(r"https?://[^\s<>\]]+")
CODE = re.compile(r"`([^`\n]+)`")


def is_key(s):
    return bool(KEY.fullmatch(s)) and sum(c.isdigit() for c in s) >= 2


def keys_in(text):
    return [m.group(1) for m in KEY.finditer(text) if sum(c.isdigit() for c in m.group(1)) >= 2]


def words(text):
    return WORD.findall(text)


def blocks(body):
    """The record's body as blocks: {kind, text, line, level, section, under_title, tail}.

    kind is title | heading | para | item | code | rule. A paragraph's soft-wrapped lines are joined by one space;
    a list entry carries its continuation lines. `section` is the text of the nearest heading above;
    `under_title` says that heading is the record's title, which names the card and not a part of it; `tail` is
    true from the migration marker to the end of the body."""
    out, cur, section, tail, in_code = [], None, "", False, None
    seen_title, under_title = False, True

    def close():
        nonlocal cur
        if cur is not None:
            cur["text"] = " ".join(s.strip() for s in cur.pop("lines")) if cur["kind"] != "code" else \
                "\n".join(cur.pop("lines"))
            cur["under_title"] = under_title
            out.append(cur)
            cur = None

    for n, raw in enumerate((body or "").splitlines(), 1):
        line = raw.rstrip()
        if in_code:
            cur["lines"].append(line)
            if FENCE.match(line) and line.strip().startswith(in_code):
                in_code = None
                close()
            continue
        m = FENCE.match(line)
        if m:
            close()
            in_code = m.group(1)
            cur = {"kind": "code", "lines": [line], "line": n, "level": 0, "section": section, "tail": tail}
            continue
        if not line.strip():
            close()
            continue
        if RULE.match(line):
            close()
            out.append({"kind": "rule", "text": line.strip(), "line": n, "level": 0, "section": section,
                        "tail": tail, "under_title": under_title})
            continue
        m = HEADING.match(line)
        if m:
            close()
            level, text = len(m.group(1)), m.group(2).strip()
            kind = "heading"
            if level == 1 and not seen_title:
                kind, seen_title = "title", True
            out.append({"kind": kind, "text": text, "line": n, "level": level, "section": section, "tail": tail,
                        "under_title": under_title})
            section, under_title = text, kind == "title"
            continue
        m = LIST_ITEM.match(line)
        if m:
            close()
            cur = {"kind": "item", "lines": [line[m.end():]], "line": n, "level": len(m.group(1)),
                   "section": section, "tail": tail}
            continue
        if cur is None:
            if MIGRATED_FROM.match(line.strip()):
                tail = True
            cur = {"kind": "para", "lines": [line], "line": n, "level": 0, "section": section, "tail": tail}
        else:
            cur["lines"].append(line)
    close()
    return out


SENT_END = re.compile(r"(?<=[.?!])[)\]*_\"'”’]*\s+(?=[\[(*_`\"'“‘]*[A-Z0-9])")
ABBREV = re.compile(r"(?:\b(?:e\.g|i\.e|cf|vs|resp|approx|Fig|Eq|No|Sec|Thm|Def|Prop|Cor|Lem|viz|etc|al|St)\.|"
                    r"\b[A-Z]\.|\b\d+\.)$")


def sentences(text):
    """Sentences of one block with their offsets: [(start, end, text)]. Rough on purpose: an abbreviation or an
    initial does not end a sentence; anything else followed by a capital does."""
    spans, start = [], 0
    for m in SENT_END.finditer(text):
        if ABBREV.search(text[start:m.start()]):
            continue
        spans.append((start, m.start()))
        start = m.end()
    spans.append((start, len(text)))
    return [(a, b, text[a:b]) for a, b in spans if text[a:b].strip()]


def sentence_at(text, pos):
    for a, b, s in sentences(text):
        if a <= pos < b or pos < a:
            return a, b, s
    return 0, len(text), text


EMPH = re.compile(r"[*_`~]+")
LINK = re.compile(r"\[([^\]]*)\]\([^)]*\)")
NONWORD = re.compile(r"[^a-z0-9]+")


def plain(text):
    """Markdown emphasis, code ticks and link targets removed; the visible words kept."""
    return EMPH.sub("", LINK.sub(r"\1", text))


def norm_text(text):
    """Normal form for comparing paragraphs: visible words, lower case, runs of anything else as one space."""
    return NONWORD.sub(" ", plain(URL.sub(" ", text)).lower()).strip()


def norm_term(term):
    """Normal form of a term for spotting lexical variants: lower case, no spaces, hyphens or punctuation, and a
    plain plural ending removed. Two terms with the same normal form are variants in spelling, nothing more."""
    parts = [singular(w) for w in re.split(r"[^a-z0-9]+", plain(term).lower()) if w]
    return "".join(parts)


def singular(w):
    if len(w) > 4 and w.endswith("ies"):
        return w[:-3] + "y"
    if len(w) > 4 and w.endswith(("ches", "shes", "sses", "xes", "zes")):
        return w[:-2]
    if len(w) > 3 and w.endswith("s") and not w.endswith(("ss", "us", "is")):
        return w[:-1]
    return w


def excerpt(text, start=0, end=None, width=160):
    """A short piece of text around [start, end), on one line."""
    end = len(text) if end is None else end
    room = max(0, width - (end - start))
    a = max(0, start - room // 2)
    b = min(len(text), end + room - (start - a))
    s = " ".join(text[a:b].split())
    return ("…" if a > 0 else "") + s + ("…" if b < len(text) else "")
