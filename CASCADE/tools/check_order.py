#!/usr/bin/env python3
"""Check the order of discussion of the two books against their text and the compiled library.

usage:  python3 -I tools/check_order.py [--no-lean] [--book-i PATH] [--book-ii PATH]
                                      [--plant-book-i PATH] [--plant-doc MODULE=PATH]

Run from the directory that contains `LEAN/` after `cd LEAN && lake build` (without `--no-lean` the compiled inputs
are refreshed first, as `gen_docs.py` does).  The books are read in order: Book I §1…, then Book II §1….  Text before
the first numbered section (how to read, contents) is navigation and is not checked; "Scope and limits" and
"Notation" belong to the last section.

  O1  no forward section reference: a reference `§n` (or `§n.m`, or "Section n") in section `k` of a book has
      `n ≤ k`, and a reference "Part N" names the part of section `k` or an earlier one; references `Book I §n` and
      `Book I Part N` from Book II are backward and allowed;
  O2  Book I does not mention Book II (nor "the second book", nor any word of the stems of `ORG_WORDS`:
      organization…, Harel, statechart…, hierarch…, blob…, higraph…, portion…) in its body, and
      cites no declaration or module of a module that reaches an organization module (the seeds of
      `LEAN/scripts/check_books.py`);
  O3  the Lean dependency order agrees with the order of discussion: a library module is *introduced* at the first
      section that cites one of its declarations (or the module itself); for every introduced module `M`, every
      introduced module in the transitive import closure of `M` is introduced no later than `M`;
  O4  every cited name resolves (a declaration, module or namespace of the compiled library);
  O6  the Lean documentation of the modules of Book I — those the entry module `BookI` reaches and those tagged
      `book = "I"` in `LEAN/META/modules.toml` (Book I's answering layer) — speaks of no organizations, higraphs,
      blobs or partitioned structure (the stems of `ORG_WORDS`, and partition-sensitive / partitioned), and cites no
      declaration or module outside Book I (the closure of these modules) except worked cases (modules classified
      `case`) that reach no organization module;
  O5  no forward use of a result: the *home* of a library module is the section that cites the most of its
      declarations (the earliest, on a tie); a declaration cited before its module's home *and again at or after the
      home* is used before the section that states it.  (A declaration cited only before the home is a self-contained
      early statement, not a forward use.)

Adverse controls: `--plant-book-i PATH` appends the text of `PATH` to the last numbered section of Book I, and
`--plant-doc MODULE=PATH` adds the documentation of the file `PATH` to that of the library module `MODULE`; the
controls in `LEAN/controls/` (`OrderPlantedBookI.md`, `OrderPlantedDoc.lean`) must make the check fail.

Modules classified `case` in `LEAN/META/modules.toml` are worked examples.  O3 applies to them as to every module: a
worked case cited in a section may not import material introduced later (a case that needs later material belongs to
a later section, or is split).  An O2 or O5 finding about a case module is reported as a NOTE and does not fail the
check.  The check is mechanical: it cannot establish that a section's prose needs nothing it has not stated.
"""
import pathlib, re, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from docslib import Root, LIB_ROOTS

SEED_EXACT = {"Cascade.PriorArt.Harel", "Cascade.Org", "Cascade.Syntax", "Cascade.Semantics", "Cascade.Reorganization",
              "Cascade.FinHigraph"}
SEED_PREFIX = ("Cascade.FinHigraph.", "Cascade.Correspondence.Harel", "Organization.")
SEC = re.compile(r"^#{2,3} (\d+)(?:\.(\d+))?\.?\s")
END = re.compile(r"^## (Scope and limits|Notation)\b")
QUAL = re.compile(r"`((?:" + "|".join(LIB_ROOTS) + r")(?:\.[^\s`.,;:()\[\]{}]+)*)`")
SHORT = re.compile(r"`([A-Za-z][A-Za-z0-9_'₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'₀-₉]*)*)`")
SECREF = re.compile(r"(?:§\s?|\bSections?\s+)(\d+)(?:\.\d+)?")
PARTREF = re.compile(r"\bParts?\s+([IVX]+)\b")
PARTHEAD = re.compile(r"^# Part ([IVX]+)\.")
# Words of the second book, by stem: organization…, Harel, statechart…, hierarch…, blob…, higraph…, portion….
ORG_WORDS = r"organi[sz]ation\w*|harel\w*|statechart\w*|hierarch\w*|blob\w*|higraph\w*|portions?"
ORG_RE = re.compile(r"\b(?:" + ORG_WORDS + r")\b", re.I)
DOC_ORG_RE = re.compile(r"\b(" + ORG_WORDS + r"|partition-sensitive|partitioned)\b", re.I)
ROMAN = {"I": 1, "II": 2, "III": 3, "IV": 4, "V": 5, "VI": 6, "VII": 7, "VIII": 8, "IX": 9, "X": 10}

def part_of_sections(path):
    """{section number: number of the part it belongs to} (0 where the book has no parts)."""
    out, part = {}, 0
    for line in path.read_text(encoding="utf-8").splitlines():
        m = PARTHEAD.match(line)
        if m: part = ROMAN[m.group(1)]
        m = SEC.match(line)
        if m: out.setdefault(int(m.group(1)), part)
    return out


def is_seed(m): return m in SEED_EXACT or m.startswith(SEED_PREFIX)


def sections(path, plant=None):
    """[(section number, text)] in order; navigation before the first section is dropped.  `plant`, if given,
    is appended to the last section."""
    out, cur, buf = [], None, []
    for line in path.read_text(encoding="utf-8").splitlines():
        m = SEC.match(line)
        if m and (cur is None or int(m.group(1)) != cur):
            if cur is not None: out.append((cur, "\n".join(buf)))
            cur, buf = int(m.group(1)), []
        elif END.match(line) and cur is not None:
            pass  # stays in the last section
        if cur is not None and not PARTHEAD.match(line): buf.append(line)
    if cur is not None: out.append((cur, "\n".join(buf)))
    if plant is not None and out: out[-1] = (out[-1][0], out[-1][1] + "\n" + plant)
    return out


def main():
    a = sys.argv[1:]
    R = Root(pathlib.Path(__file__).resolve().parent.parent)
    if "--no-lean" not in a: R.refresh()
    bI = pathlib.Path(a[a.index("--book-i") + 1]) if "--book-i" in a else R.root / "BOOK" / "BookI.md"
    bII = pathlib.Path(a[a.index("--book-ii") + 1]) if "--book-ii" in a else R.root / "BOOK" / "BookII.md"
    plantI = pathlib.Path(a[a.index("--plant-book-i") + 1]).read_text(encoding="utf-8") if "--plant-book-i" in a else None
    plantDoc = {}
    if "--plant-doc" in a:
        mod, _, path = a[a.index("--plant-doc") + 1].partition("=")
        plantDoc[mod] = pathlib.Path(path).read_text(encoding="utf-8")
    decls, graph, mods = R.decls(), R.graph(), R.modules()
    namespaces = {n.rsplit(".", k)[0] for n in decls for k in range(1, n.count(".") + 1)}
    by_name = {}
    for n in decls:
        by_name.setdefault(n.split(".")[-1], []).append(n)
    memo = {}
    def closure(m):
        if m in memo: return memo[m]
        seen, st = set(), [m]
        while st:
            x = st.pop()
            for y in graph.get(x, []):
                if y not in seen: seen.add(y); st.append(y)
        memo[m] = seen; return seen
    reaches_seed = lambda m: is_seed(m) or any(is_seed(y) for y in closure(m))
    layer = lambda m: mods.get(m, {}).get("layer", "")
    fails, notes = [], []
    order = []   # (book, section, text)
    parts = {}
    for book, path in (("I", bI), ("II", bII)):
        parts[book] = part_of_sections(path)
        for k, text in sections(path, plantI if book == "I" else None): order.append((book, k, text))
    intro = {}   # module -> (position, book, section)
    counts = {}  # module -> {position: number of citations}
    cites = []   # (position, book, section, module, name)
    for pos, (book, k, text) in enumerate(order):
        # O1
        body = re.sub(r"Book I,?\s*(?:Parts? [IVX]+,?\s*)?(?:(?:§\s?|Sections?\s+)\d+(?:\.\d+)?)?", "", text) if book == "II" else text
        body = re.sub(r"Book I \(§[^)]*\)", "", body)
        for r in SECREF.finditer(body):
            if int(r.group(1)) > k: fails.append(f"O1 Book {book} §{k}: forward reference §{r.group(1)}")
        for r in PARTREF.finditer(body):
            if ROMAN.get(r.group(1), 0) > parts[book].get(k, 0):
                fails.append(f"O1 Book {book} §{k}: forward reference Part {r.group(1)}")
        if book == "I" and re.search(r"\bBook II\b|\bsecond book\b", text):
            fails.append(f"O2 Book I §{k}: mentions Book II")
        if book == "I":
            for w in sorted(set(x.lower() for x in ORG_RE.findall(text))):
                fails.append(f"O2 Book I §{k}: speaks of organizations ({w})")
        cited = set()
        context = set()   # namespaces named by qualified citations of this section
        for tok in QUAL.findall(text):
            if tok in graph: cited.add(tok); context.add(tok)
            elif tok in decls:
                cited.add(decls[tok]["module"])
                cites.append((pos, book, k, decls[tok]["module"], tok))
                context |= {tok.rsplit(".", k)[0] for k in range(1, tok.count(".") + 1)}
            elif tok in namespaces: context.add(tok)
            else: fails.append(f"O4 Book {book} §{k}: `{tok}` does not resolve")
        for tok in SHORT.findall(text):
            if tok in decls or tok in graph or tok.split(".")[0] in LIB_ROOTS: continue
            if not ("_" in tok or re.search(r"[a-z][A-Z]", tok)): continue   # as check_docs D8
            cands = [n for n in by_name.get(tok.split(".")[-1], ()) if n == tok or n.endswith("." + tok)]
            near = [n for n in cands if n[: -len(tok) - 1] in context]
            pick = near or cands
            mods_ = {decls[n]["module"] for n in pick}
            if len(mods_) == 1 and (near or len(cands) == 1):
                cited |= mods_
                full = pick[0] if len(pick) == 1 else tok
                cites.append((pos, book, k, next(iter(mods_)), full))
        for m in sorted(cited):
            if m not in intro: intro[m] = (pos, book, k)
            if book == "I" and reaches_seed(m):
                msg = f"Book I §{k}: cites `{m}`, which reaches an organization module"
                (notes if layer(m) == "case" else fails).append(("NOTE " if layer(m) == "case" else "O2 ") + msg)
    # O5
    for (p_, b_, k_, m_, t_) in cites:
        counts.setdefault(m_, {}).setdefault(p_, 0)
        counts[m_][p_] += 1
    home = {m: max(c.items(), key=lambda x: (x[1], -x[0]))[0] for m, c in counts.items()}
    loc = {pos: (book, k) for pos, (book, k, _) in enumerate(order)}
    later = {}
    for (p_, b_, k_, m_, t_) in cites:
        if p_ >= home[m_]: later.setdefault(m_, set()).add(t_)
    for (p_, b_, k_, m_, t_) in cites:
        if p_ < home[m_] and t_ in later.get(m_, set()):
            hb, hk = loc[home[m_]]
            msg = f"Book {b_} §{k_}: cites `{t_}` before its home Book {hb} §{hk} (`{m_}`)"
            (notes if layer(m_) == "case" else fails).append(("NOTE " if layer(m_) == "case" else "O5 ") + msg)
    # O3
    for m, (pos, book, k) in sorted(intro.items(), key=lambda x: x[1][0]):
        for y in sorted(closure(m)):
            if y in intro and intro[y][0] > pos:
                _, b2, k2 = intro[y]
                msg = f"Book {book} §{k}: `{m}` imports `{y}`, introduced later (Book {b2} §{k2})"
                fails.append("O3 " + msg)
    # O6
    tagged = {m for m, e in mods.items() if e.get("book") == "I"}
    book_i = closure("BookI") | {"BookI"} | tagged
    for m in tagged: book_i |= closure(m)
    for m in sorted(book_i):
        if m == "BookI" or not R.source(m).exists(): continue
        src = R.source(m).read_text(encoding="utf-8") + "\n" + plantDoc.get(m, "")
        docs = "\n".join(c.group(1) for c in re.finditer(r"/-[-!](.*?)-/", src, re.S))
        for w in sorted(set(x.lower() for x in DOC_ORG_RE.findall(docs))):
            fails.append(f"O6 `{m}` (Book I) documentation speaks of {w}")
        for t in sorted(set(QUAL.findall(docs))):
            tm = t if t in graph else (decls[t]["module"] if t in decls else None)
            if tm and tm not in book_i and (layer(tm) != "case" or reaches_seed(tm)):
                fails.append(f"O6 `{m}` (Book I) documentation cites `{t}`, outside Book I")
    for n in notes: print(n)
    for f in fails: print(f)
    print(f"{len(order)} sections read; {len(intro)} library modules introduced; {len(notes)} notes")
    if fails:
        print(f"ORDER CHECK FAILED: {len(fails)} problem(s)"); sys.exit(1)
    print("ORDER CHECK PASSED (O1–O6)")


if __name__ == "__main__":
    main()
