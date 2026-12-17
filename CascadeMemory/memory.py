#!/usr/bin/env python3
"""memory.py — the successor mathematical memory: check it, read it, search it, revise it.

A SUBJECT is a directory `CascadeMemory/subjects/<id>/` holding

  subject.json   title, Lean modules and their roles, namespaces
  account.md     the treatment, written by hand: prose, `{{lean NAME}}` homes, and blocks for limits,
                 interpretive premises, open questions and arguments awaiting formalization
  legacy.json    what became of each inherited card (and, where recorded, each inherited declaration)
  seed.json      the inherited cards and their cited Lean, pulled from research memory (`seed`)
  facts.json     generated from Lean: every declaration's signature, axioms and references (`facts`)
  views/         generated reading copies: mathematics, investigation, evidence, lists, index.html

Commands (SUBJECT is a subject id):

  facts SUBJECT [--lean BIN] [--foundation DIR]   elaborate the subject's Lean and rewrite facts.json
  build SUBJECT                                   check, then regenerate views/
  check SUBJECT                                   check only; exit 1 on an error
  show SUBJECT [--view V] [--section ID]          print a view or one section (V: mathematics, investigation, evidence, lists)
  find SUBJECT QUERY...                           search prose, declarations, statements, open items, inherited cards
  impact SUBJECT DECL...                          what depends on these declarations: results, passages, open items
  changes SUBJECT [--against REV]                 statements and definitions that changed since REV (default HEAD)
  seed SUBJECT [--card ID]... [--decl NAME]...    pull inherited cards from research memory (needs CASCADE_LAB_TOKEN)
  bridge SUBJECT NAME                             check a bridge file against its pinned inherited tree (needs git and Lean)

Standard library only.  Everything a view shows is computed from account.md, legacy.json, seed.json and
facts.json; edit those, never the views.
"""
import argparse, glob, hashlib, html, json, os, re, shutil, subprocess, sys, tempfile, urllib.error, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, ".."))
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ADOPTED_ROOTS = {"Cascade", "Organization", "Inquiry", "BookI", "BookII", "Form", "Prep", "Reduce", "Ops", "Combined"}
BLOCK_KINDS = {"open": "Open question", "argued": "Argued, not formalized", "limit": "Limit",
               "premise": "Interpretive premise", "note": "Note"}
VIEWS = ("mathematics", "investigation", "evidence", "lists")


def sdir(subject):
    d = os.path.join(HERE, "subjects", subject)
    if not os.path.isdir(d):
        sys.exit(f"no subject '{subject}' (looked in {os.path.relpath(d, ROOT)})")
    return d


def load_json(path, default=None):
    if not os.path.exists(path):
        return default
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def sha256_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def module_path(module):
    return module.replace(".", "/") + ".lean"


def _h(parts):
    return hashlib.sha256("\x1f".join(str(x) for x in parts).encode("utf-8")).hexdigest()


def digests(decls):
    """name -> digest, twice.  `meaning` changes when what the declaration SAYS changes: its statement, its own
    definition, or the definition of anything it is stated with (a theorem's proof does not count).  `grounding`
    also changes when anything its proof rests on changes."""
    M, G = {}, {}

    def meaning(n):
        if n not in M:
            M[n] = "cycle"
            d = decls.get(n)
            if d is None or d.get("missing"):
                M[n] = "absent"
            else:
                rs = d.get("srefs", d.get("refs", [])) if d.get("kind") == "theorem" else d.get("refs", [])
                M[n] = _h([d.get("kind"), d.get("signature"), d.get("body")] + sorted(meaning(r) for r in rs if r in decls and r != n))
        return M[n]

    def grounding(n):
        if n not in G:
            G[n] = "cycle"
            d = decls.get(n) or {}
            G[n] = _h([meaning(n)] + sorted(grounding(r) for r in d.get("refs", []) if r in decls and r != n))
        return G[n]
    for n in decls:
        meaning(n); grounding(n)
    return M, G


def subject_ids():
    d = os.path.join(HERE, "subjects")
    return sorted(x for x in os.listdir(d) if not x.startswith(("_", ".")) and os.path.exists(os.path.join(d, x, "subject.json"))) if os.path.isdir(d) else []


# ---------------------------------------------------------------- the subject

class Memory:
    """Every subject together.  A declaration belongs to the subject whose modules define it; it has at most
    one home in the whole memory; what a statement means, and what rests on it, are followed across subjects."""
    _cache = None

    def __init__(self):
        self.subjects = {sid: Subject(sid, self) for sid in subject_ids()}
        self.module_owner = {m: S.id for S in self.subjects.values() for m in S.modules}
        table = {}
        for S in self.subjects.values():                      # the owner's record is the authoritative one
            for d in S.facts["decls"]:
                if d.get("origin") == "subject" or d["name"] not in table:
                    table[d["name"]] = d
        self.table = table
        self.meaning, self.grounding = digests(table)
        self.used_by = {}
        for d in table.values():
            for r in d.get("refs", []):
                self.used_by.setdefault(r, set()).add(d["name"])
        for S in self.subjects.values():
            S._link()
        self.homes = {}                                       # decl -> (subject id, section id)
        for S in self.subjects.values():
            for n, sec in S.homes.items():
                if n in self.homes:
                    S.errors.append(f"{n} has two homes: {self.homes[n][0]} §{self.homes[n][1]} and {S.id} §{sec} "
                                    f"(keep one {{{{lean …}}}} and show it elsewhere with {{{{use …}}}})")
                self.homes.setdefault(n, (S.id, sec))
        for S in self.subjects.values():
            for n, secs in S.uses.items():
                if n not in self.homes:
                    S.errors.append(f"account §{sorted(secs)[0]}: {{{{use {n}}}}} shows a statement that has no home in "
                                    f"any subject (state it once with {{{{lean …}}}} where it belongs)")

    @classmethod
    def get(cls):
        if cls._cache is None:
            cls._cache = cls()
        return cls._cache

    def owner(self, d):
        """The subject a declaration record belongs to, or None (adopted, or outside every subject)."""
        return self.subjects.get(self.module_owner.get(d.get("module")))

    def home(self, name):
        """(subject, section id) of a declaration's one home, or None."""
        h = self.homes.get(name)
        return (self.subjects[h[0]], h[1]) if h else None

    def dependents(self, names):
        seen, todo = set(), list(names)
        while todo:
            for u in self.used_by.get(todo.pop(), ()):
                if u not in seen:
                    seen.add(u); todo.append(u)
        return seen


def load(sid):
    sdir(sid)
    return Memory.get().subjects[sid]


class Subject:
    def __init__(self, sid, memory):
        self.id, self.dir, self.memory = sid, sdir(sid), memory
        self.meta = load_json(os.path.join(self.dir, "subject.json")) or sys.exit("subject.json missing")
        self.modules = self.meta["modules"]                      # {module: role}
        self.namespaces = self.meta.get("namespaces", [])
        self.strip = self.meta.get("display_strip", [])
        self.legacy = load_json(os.path.join(self.dir, "legacy.json"), {"cards": {}, "declarations": {}})
        self.seed = load_json(os.path.join(self.dir, "seed.json"), {"cards": {}})
        self.facts = load_json(os.path.join(self.dir, "facts.json"), {"decls": [], "sources": {}, "build": None})
        self.decls = {d["name"]: d for d in self.facts["decls"]}
        with open(os.path.join(self.dir, "account.md"), encoding="utf-8") as f:
            self.text = f.read()
        self.reviews = load_json(os.path.join(self.dir, "reviews.json"), {"reviews": []})["reviews"]
        self.errors, self.warnings = [], []

    def _link(self):
        """Second phase, once every subject's facts are loaded."""
        self.meaning, self.grounding = self.memory.meaning, self.memory.grounding
        self._index()
        self._parse()

    # -- declarations

    def role(self, d):
        if d["module"] in self.modules:
            return self.modules[d["module"]]
        if d["module"].split(".")[0] in ADOPTED_ROOTS:
            return "adopted"
        return "shared" if self.memory.owner(d) else "outside" if d.get("origin") == "outside" else "corpus"

    def owner(self, d):
        """The other subject this declaration belongs to, or None when it is this subject's own or adopted."""
        T = self.memory.owner(d)
        return T if T is not None and T is not self else None

    def home_of(self, name):
        """(subject, section id) of the declaration's one home anywhere in the memory, or None."""
        if name in self.homes:
            return (self, self.homes[name])
        return self.memory.home(name)

    def _index(self):
        self.short = {}
        for n in self.decls:
            self.short.setdefault(n.split(".")[-1], []).append(n)
        self.used_by = self.memory.used_by                       # followed across subjects
        self.recovers, self.recovered_by = {}, {}                # corpus name -> (inherited, pin); inherited -> [corpus]
        for d in self.facts["decls"]:
            m = re.match(r"\s*recovers:\s*(\S+)\s*@\s*(\S+)", d.get("doc") or "")
            if m:
                self.recovers[d["name"]] = (m.group(1), m.group(2))
                self.recovered_by.setdefault(m.group(1), []).append(d["name"])

    def resolve(self, name):
        """A declaration name as written in the account -> full name, or None."""
        name = name.strip("`")
        if name in self.decls:
            return name
        for ns in self.namespaces:
            if f"{ns}.{name}" in self.decls:
                return f"{ns}.{name}"
        c = self.short.get(name.split(".")[-1], [])
        c = [x for x in c if x.endswith("." + name)]
        if len(c) == 1:
            return c[0]
        if c:
            return None
        # a statement another subject maintains: its full name, or its name within that subject's namespaces
        for T in self.memory.subjects.values():
            if T is self:
                continue
            for full in [name] + [f"{ns}.{name}" for ns in T.namespaces]:
                d = T.decls.get(full)
                if d and d.get("origin") == "subject":
                    self.decls[full] = dict(d, origin="outside")
                    self.short.setdefault(full.split(".")[-1], []).append(full)
                    return full
        return None

    def display(self, s):
        """A name or statement as shown to a reader: this subject's prefixes dropped, then the other subjects'."""
        for p in self.strip + [p for T in self.memory.subjects.values() if T is not self for p in T.strip]:
            s = s.replace(p, "")
        return s

    def record(self, name):
        """The fullest record of a declaration: the one kept by the subject that owns it."""
        return self.memory.table.get(name) or self.decls[name]

    # -- the account

    def _parse(self):
        """account.md -> sections, each a list of items: ('p', text) | ('lean', [names]) | ('block', {...})."""
        self.title, self.sections, self.homes, self.blocks = self.meta.get("title", self.id), [], {}, {}
        self.uses = {}                                          # decl -> sections that show it without being its home
        cur = {"id": "top", "title": "", "level": 1, "items": []}
        self.sections.append(cur)
        lines, i, para, fence = self.text.split("\n"), 0, [], False

        def flush():
            if para:
                cur["items"].append(("p", "\n".join(para))); para.clear()
        while i < len(lines):
            line = lines[i]
            if line.startswith("```"):
                fence = not fence; para.append(line); i += 1; continue
            if fence:
                para.append(line); i += 1; continue
            h = re.match(r"(#{1,4})\s+(.*?)(?:\s*\{#([\w-]+)\})?\s*$", line)
            if h:
                flush()
                level, title = len(h.group(1)), h.group(2)
                if level == 1:
                    self.title = title; i += 1; continue
                sid = h.group(3) or re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
                if any(s["id"] == sid for s in self.sections):
                    self.errors.append(f"account: two sections have the id '{sid}'")
                cur = {"id": sid, "title": title, "level": level, "items": []}
                self.sections.append(cur); i += 1; continue
            m = re.match(r"\s*\{\{lean\s+(.+?)\}\}\s*$", line)
            if m:
                flush()
                names = []
                for raw in m.group(1).split():
                    full = self.resolve(raw)
                    if not full:
                        self.errors.append(f"account §{cur['id']}: {{{{lean {raw}}}}} names no declaration in facts.json")
                        continue
                    if full in self.homes:
                        self.errors.append(f"account: {full} has two homes (§{self.homes[full]} and §{cur['id']})")
                    self.homes[full] = cur["id"]; names.append(full)
                cur["items"].append(("lean", names)); i += 1; continue
            m = re.match(r"\s*\{\{use\s+(.+?)\}\}\s*$", line)
            if m:
                flush()
                names = []
                for raw in m.group(1).split():
                    full = self.resolve(raw)
                    if not full:
                        self.errors.append(f"account §{cur['id']}: {{{{use {raw}}}}} names no declaration of any subject")
                        continue
                    self.uses.setdefault(full, set()).add(cur["id"]); names.append(full)
                cur["items"].append(("use", names)); i += 1; continue
            m = re.match(r">\s*\[!(\w+)\]\s*([\w-]*)\s*$", line)
            if m and m.group(1) in BLOCK_KINDS:
                flush()
                b = {"kind": m.group(1), "id": m.group(2) or f"{cur['id']}-{len(cur['items'])}", "section": cur["id"],
                     "text": [], "from": [], "grounds": [], "partial": []}
                i += 1
                while i < len(lines) and lines[i].startswith(">"):
                    t = lines[i][1:].strip()
                    f = re.match(r"(from|grounds|partial):\s*(.*)$", t)
                    if f:
                        b[f.group(1)] += f.group(2).replace(",", " ").split()
                    else:
                        b["text"].append(t)
                    i += 1
                b["text"] = "\n".join(b["text"]).strip()
                for key in ("grounds", "partial"):
                    full = []
                    for raw in b[key]:
                        r = self.resolve(raw)
                        if not r:
                            self.errors.append(f"account §{cur['id']} [{b['kind']} {b['id']}]: {key} '{raw}' names no declaration")
                        else:
                            full.append(r)
                    b[key] = full
                if b["kind"] == "limit" and not b["grounds"]:
                    self.warnings.append(f"account §{cur['id']} [limit {b['id']}]: a limit with no Lean witness (add `grounds:`)")
                if b["id"] in self.blocks:
                    self.errors.append(f"account: two blocks have the id '{b['id']}'")
                self.blocks[b["id"]] = b
                cur["items"].append(("block", b)); continue
            if line.strip() == "":
                flush()
            else:
                para.append(line)
            i += 1
        flush()
        # inline mentions: `name` that resolves to a declaration
        self.mentions = {}
        for s in self.sections:
            for kind, v in s["items"]:
                txt = v if kind == "p" else v["text"] if kind == "block" else ""
                for raw in re.findall(r"`([A-Za-z_][\w.'₁₂]*)`", txt):
                    full = self.resolve(raw)
                    if full:
                        self.mentions.setdefault(full, set()).add(s["id"])

    def section(self, sid):
        for s in self.sections:
            if s["id"] == sid:
                return s
        return None

    def section_digest(self, s, own=False):
        """Changes when the passage's words change, or the meaning of a statement it embeds, cites or mentions.
        A section is examined with its subsections, so a change in any of them changes it too."""
        parts = []
        if not own:
            for x in self.sections[self.sections.index(s) + 1:]:
                if x["level"] <= s["level"]:
                    break
                parts.append(x["id"] + "=" + self.section_digest(x, own=True))
        for kind, v in s["items"]:
            if kind == "p":
                parts.append(" ".join(v.split()))
            elif kind in ("lean", "use"):
                parts += [n + ":" + self.meaning.get(n, "absent") for n in v]
            else:
                parts.append(json.dumps([v["kind"], v["id"], " ".join(v["text"].split()), v["from"],
                                         [g + ":" + self.meaning.get(g, "absent") for g in v["grounds"] + v["partial"]]]))
        parts += sorted(n + ":" + self.meaning.get(n, "absent") for n, secs in self.mentions.items() if s["id"] in secs)
        return _h(parts)[:16]

    def review_state(self, sid=None):
        """Each recorded review with whether the passage still reads as it did when examined."""
        out = []
        for r in self.reviews:
            s = self.section(r.get("section"))
            if sid and r.get("section") != sid:
                continue
            state = "passage gone" if not s else "current" if self.section_digest(s) == r.get("digest") else "outrun"
            out.append(dict(r, state=state))
        return out

    # -- checks

    def check(self):
        E, W = self.errors, self.warnings
        if not self.facts["decls"]:
            E.append("facts.json is missing or empty: run `memory.py facts`")
        for path, digest in self.facts.get("sources", {}).items():
            p = os.path.join(ROOT, path)
            if not os.path.exists(p):
                E.append(f"facts.json names {path}, which is gone: run `memory.py facts`")
            elif sha256_file(p) != digest:
                E.append(f"{path} changed after facts.json was generated: run `memory.py facts`")
        for m in self.modules:
            if module_path(m) not in self.facts.get("sources", {}):
                E.append(f"module {m} is not in facts.json: run `memory.py facts`")
        for d in self.facts["decls"]:
            if d.get("missing"):
                E.append(f"{d['name']} is referred to and does not exist in this build")
                continue
            ax = set(d.get("axioms", []))
            if "sorryAx" in ax:
                E.append(f"{d['name']} depends on sorry")
            elif d.get("origin") == "subject" and ax - STANDARD_AXIOMS:
                W.append(f"{d['name']} uses axioms beyond the standard three: {sorted(ax - STANDARD_AXIOMS)}")
        # recovery claims carry their own statement check in the Lean source
        src = {}
        for name, (inherited, pin) in self.recovers.items():
            d = self.decls[name]
            if self.role(d) not in ("recovers", "bridge"):
                continue
            path = os.path.join(ROOT, module_path(d["module"]))
            src.setdefault(path, open(path, encoding="utf-8").read() if os.path.exists(path) else "")
            short = name.split(".")[-1]
            if not re.search(r"SameStatement\s*\(@%s\)\s*\(@%s\)" % (re.escape(short), re.escape(inherited)), src[path]):
                E.append(f"{name} claims to recover {inherited} without a SameStatement check beside it")
        # legacy coverage
        seed_cards = set(self.seed.get("cards", {}))
        for c in sorted(seed_cards - set(self.legacy.get("cards", {}))):
            E.append(f"inherited card {c} is in the seed and has no disposition in legacy.json")
        for c, v in self.legacy.get("cards", {}).items():
            if v.get("disposition") not in ("incorporated", "partly", "referenced", "outside"):
                E.append(f"legacy.json: card {c} has disposition '{v.get('disposition')}'")
            for s in v.get("sections", []):
                if not self.section(s):
                    E.append(f"legacy.json: card {c} points to section '{s}', which the account does not have")
        for c, v in sorted(self.seed.get("cards", {}).items()):
            for key, what in (("unread", "the card"), ("unread_sources", "its cited Lean")):
                if v.get(key):
                    W.append(f"seed: {c} could not be read on {v[key].get('on')} ({v[key].get('error')}); {what} here is "
                             f"from an earlier read")
        for b in self.blocks.values():
            for c in b["from"]:
                if seed_cards and c not in seed_cards and c not in self.legacy.get("cards", {}):
                    W.append(f"account [{b['kind']} {b['id']}]: from '{c}' is not a card of this subject's seed")
        for r in self.review_state():
            if r["state"] != "current":
                W.append(f"review of §{r.get('section')} by {r.get('by')} ({r.get('on')}) examined an earlier version: {r['state']}")
        return not E

    # -- derived lists

    def unplaced(self):
        out = []
        for d in self.facts["decls"]:
            if d.get("origin") == "subject" and self.role(d) == "corpus" and d["name"] not in self.homes:
                out.append(d["name"])
        return sorted(out)

    def inherited_declarations(self):
        """Every declaration the seed cards cite -> how the successor accounts for it."""
        rows = {}
        for cid, c in self.seed.get("cards", {}).items():
            for L in c.get("lean", []):
                n = L["decl"]
                r = rows.setdefault(n, {"decl": n, "cards": set(), "pin": L.get("source"), "path": L.get("path")})
                r["cards"].add(cid)
        manual = self.legacy.get("declarations", {})
        for n, r in rows.items():
            if n in self.recovered_by:
                r["status"], r["by"] = "recovered, statement checked", self.recovered_by[n]
            elif n in self.decls and self.role(self.decls[n]) == "adopted":
                r["status"], r["by"] = "adopted", [n]
            elif n.split(".")[0] in ADOPTED_ROOTS:
                r["status"], r["by"] = "adopted", [n]
            elif n in manual:
                r["status"], r["by"] = manual[n].get("how", "carried"), [self.resolve(x) or x for x in manual[n].get("by", [])]
                r["note"] = manual[n].get("note", "")
            else:
                r["status"], r["by"] = "not carried", []
        return [rows[k] for k in sorted(rows)]


# ---------------------------------------------------------------- rendering (Markdown)

def status_line(S, d):
    role = S.role(d)
    where = f"{module_path(d['module'])}" + (f":{d['line']}" if d.get("line") else "")
    ax = set(d.get("axioms", []))
    axs = "standard axioms" if ax and ax <= STANDARD_AXIOMS else "no axioms" if not ax else "axioms: " + ", ".join(sorted(ax))
    if d.get("missing"):
        return "**MISSING from this build**"
    if role == "adopted":
        return f"adopted · Cascade {S.facts.get('release') or ''} · `{d['module']}`".replace("  ", " ")
    if role == "shared":
        T = S.owner(d)
        return f"maintained in the subject *{T.title}* (`{T.id}`) · `{where}`"
    label = {"corpus": "research corpus", "example": "research corpus · worked example", "recovers": "research corpus · recovery",
             "inherited": "inherited, unchanged from its pin", "bridge": "bridge"}.get(role, role)
    return f"{label} · elaborated on `{S.facts.get('build')}` · {axs} · `{where}`"


def statement_text(S, d):
    """What a reader is shown for a declaration: a definition in full, a theorem by its statement."""
    d = S.memory.table.get(d["name"], d) if S.owner(d) else d      # another subject's statement: its own record
    if d.get("source"):
        return d["source"]
    return (d.get("kind", "") + " " + S.display(d.get("signature", d["name"]))).strip()


def short_pin(pin, n=16):
    return pin[:n] if re.match(r"(exp|archive):", pin) else pin


def home_link(S, name, view="mathematics"):
    """Markdown link to a declaration's one home, from one of this subject's views."""
    h = S.home_of(name)
    if not h:
        return None
    T, sec = h
    title = (T.section(sec) or {}).get("title") or sec
    if T is S:
        return f"[§{sec}](#{sec}) {title}"
    return f"[*{T.title}* §{sec}](../../{T.id}/views/{view}.md#{sec}) {title}"


def lean_block_md(S, names, evidence=False, use=False, view="mathematics"):
    out = []
    for n in names:
        d = S.decls[n]
        out.append(f"```lean\n{statement_text(S, d)}\n```")
        line = f"<sub>`{n}` · {status_line(S, d)}"
        rec = S.recovers.get(n)
        if rec:
            line += f" · recovers `{rec[0]}` @ `{short_pin(rec[1])}`"
        if use:
            line += " · used here; its home is " + (home_link(S, n, view) or "nowhere yet")
        out.append(line + "</sub>")
        if evidence:
            uses = [r for r in d.get("refs", []) if r in S.decls]
            deps = sorted(S.used_by.get(n, ()))
            if uses:
                out.append("<sub>rests on: " + ", ".join(f"`{S.display(u)}`" for u in uses) + "</sub>")
            if deps:
                out.append("<sub>used by: " + ", ".join(f"`{S.display(u)}`" for u in deps) + "</sub>")
    return "\n\n".join(out)


def grounds_label(b):
    """A limit or premise is shown by its witness; an open or argued item only rests on what it cites."""
    return "Rests on" if b["kind"] in ("open", "argued", "note") else "Shown by"


def block_md(S, b):
    head = f"**{BLOCK_KINDS[b['kind']]}** (`{b['id']}`)"
    body = [head, ""] + b["text"].split("\n")
    if b["grounds"]:
        body += ["", grounds_label(b) + ": " + ", ".join(f"`{S.display(g)}`" for g in b["grounds"])]
    if b["partial"]:
        body += ["", "Settled in part by: " + ", ".join(f"`{S.display(g)}`" for g in b["partial"])]
    if b["from"]:
        body += ["", "Inherited from: " + ", ".join(b["from"])]
    return "\n".join("> " + x if x else ">" for x in body)


def section_md(S, s, view):
    out = []
    if s["title"]:
        out.append(f'<a id="{s["id"]}"></a>\n\n' + "#" * s["level"] + " " + s["title"])
    for kind, v in s["items"]:
        if kind == "p":
            out.append(v)
        elif kind in ("lean", "use"):
            out.append(lean_block_md(S, v, evidence=(view == "evidence"), use=(kind == "use"),
                                     view=view if view in ("mathematics", "investigation", "evidence") else "mathematics"))
        elif kind == "block":
            if view == "mathematics" and v["kind"] in ("open", "argued"):
                continue
            out.append(block_md(S, v))
    if view == "evidence":
        cards = [(c, v) for c, v in S.legacy.get("cards", {}).items() if s["id"] in v.get("sections", [])]
        if cards:
            rows = ["| Inherited card | What became of it | Note |", "| --- | --- | --- |"]
            for c, v in sorted(cards):
                title = (S.seed.get("cards", {}).get(c, {}).get("title") or "")[:90]
                rows.append(f"| `{c}` {title} | {v['disposition']} | {v.get('note', '')} |")
            out.append("\n".join(rows))
        for r in S.review_state(s["id"]):
            out.append(review_line(r))
    return "\n\n".join(out)


def review_line(r):
    how = {"current": "examined this version", "outrun": "examined an earlier version: the passage, or the meaning of a "
           "statement in it, has changed since", "passage gone": "the passage it examined no longer exists"}[r["state"]]
    return (f"<sub>Review · {r.get('by')} · {r.get('on')} · {r.get('verdict', 'read')} · {how}"
            + (f" · {r['note']}" if r.get("note") else "") + "</sub>")


def header_md(S, view):
    names = {"mathematics": "Mathematics", "investigation": "Investigation", "evidence": "Evidence and recovery", "lists": "Lists"}
    links = " · ".join(f"[{names[v]}]({v}.md)" if v != view else f"**{names[v]}**" for v in VIEWS)
    return (f"<!-- generated by CascadeMemory/memory.py build {S.id}; edit ../account.md, not this file -->\n"
            f"# {S.title}\n\n{links} · [explorer](index.html)\n\n"
            f"<sub>Build `{S.facts.get('build')}` · {sum(1 for d in S.facts['decls'] if d.get('origin') == 'subject')} declarations "
            f"elaborated · source of this text: `subjects/{S.id}/account.md`</sub>")


def view_md(S, view):
    if view == "lists":
        return header_md(S, view) + "\n\n" + lists_md(S)
    parts = [header_md(S, view)]
    if view == "evidence":
        parts.append("Each statement is shown with what it rests on and what uses it. Each section ends with the inherited "
                     "cards it takes up. Recovered statements, bridge checks and missing material follow at the end.")
    parts += [section_md(S, s, view) for s in S.sections]
    if view == "evidence":
        parts.append(recovery_md(S))
    return "\n\n".join(p for p in parts if p.strip()) + "\n"


def recovery_md(S):
    out = ["## Recovered statements", "",
           "Each row is an inherited or adopted statement that the corpus proves again from the general development. "
           "Lean checks, in the same build, that the two statements are the same type.", "",
           "| Inherited statement | Pin | Proved here as | From |", "| --- | --- | --- | --- |"]
    for name, (inh, pin) in sorted(S.recovers.items(), key=lambda x: x[1]):
        d = S.decls[name]
        uses = [S.display(r) for r in d.get("refs", []) if r in S.decls and S.role(S.decls[r]) in ("corpus", "example")]
        out.append(f"| `{inh}` | `{short_pin(pin, 20)}` | `{S.display(name)}` | {', '.join('`%s`' % u for u in uses)} |")
    br = S.meta.get("bridges", [])
    if br:
        out += ["", "## Bridge checks", "",
                "A bridge is checked in a tree that holds the inherited files of one pin at their original paths beside the corpus.", "",
                "| Bridge | Inherited tree | What it shows | Last check |", "| --- | --- | --- | --- |"]
        for b in br:
            out.append(f"| `{b['file']}` | `{b['base'][:20]}` | {b['shows']} | {b.get('checked', 'not run')} |")
    if S.meta.get("checks"):
        out += ["", "## Checks of the whole corpus", "",
                "Where and when the Lean of this subject was last elaborated as a whole. The statuses above are computed "
                "from `facts.json`, whose build is named at the top of this page.", ""]
        out += [f"- {c}" for c in S.meta["checks"]]
    miss = list(S.meta.get("missing_material", []))
    for c, v in sorted(S.seed.get("cards", {}).items()):
        for key, what in (("unread", "the card"), ("unread_sources", "its cited Lean")):
            if v.get(key):
                miss.append(f"Inherited card `{c}`: {what} could not be read on {v[key].get('on')} "
                            f"({v[key].get('error')}); what is shown comes from an earlier read.")
    if S.seed.get("cards"):
        out += ["", "## Where the inherited cards were read", "", inherited_source(S)]
    out += ["", "## Material this treatment could not reach", ""]
    out += [f"- {m}" for m in miss] if miss else ["None recorded."]
    return "\n".join(out)


def inherited_source(S):
    """Where and when the seed cards were read, from what each card records (an older seed records one label)."""
    by = {}
    for c, v in S.seed.get("cards", {}).items():
        r = v.get("read")
        key = (r["store"], r["on"]) if r else None
        by.setdefault(key, []).append(c)
    parts = []
    for key, cs in sorted(by.items(), key=lambda kv: (kv[0] is None, kv[0] or ())):
        if key is None:
            parts.append(f"{len(cs)} card(s): {S.seed.get('memory') or 'the read is not recorded'}.")
        else:
            store = "production research memory" if key[0] == "production" else "working " + key[0].replace(":", " ")
            head = (S.seed.get("read") or {}).get("production_head") if key[0] == "production" else None
            parts.append(f"{len(cs)} card(s): {store}{' at `' + head[:12] + '`' if head else ''}, read {key[1]}.")
    return " ".join(parts) + " Each card's own revision at that read is in `seed.json`."


def lists_md(S):
    out = []
    for kind, title in (("open", "Open questions"), ("argued", "Arguments awaiting formalization")):
        out += [f"## {title}", ""]
        bs = [b for b in S.blocks.values() if b["kind"] == kind]
        if not bs:
            out.append("None.")
        for b in bs:
            first = b["text"].split("\n")[0]
            extra = (" Settled in part by " + ", ".join(f"`{S.display(g)}`" for g in b["partial"]) + ".") if b["partial"] else ""
            src = (" From " + ", ".join(b["from"]) + ".") if b["from"] else ""
            out.append(f"- `{b['id']}` (§{b['section']}) {first}{extra}{src}")
        out.append("")
    out += ["## Limits and interpretive premises", ""]
    for b in S.blocks.values():
        if b["kind"] in ("limit", "premise"):
            g = (" Shown by " + ", ".join(f"`{S.display(x)}`" for x in b["grounds"]) + ".") if b["grounds"] else ""
            out.append(f"- {BLOCK_KINDS[b['kind']]} `{b['id']}` (§{b['section']}) {b['text'].split(chr(10))[0]}{g}")
    out += ["", "## Reviews", ""]
    rs = S.review_state()
    out += [f"- §{r.get('section')} · {r.get('by')} · {r.get('on')} · {r.get('verdict', 'read')} · "
            + {"current": "current", "outrun": "**outrun by a later change**", "passage gone": "**its passage is gone**"}[r["state"]]
            + (f" · {r['note']}" if r.get("note") else "") for r in rs] or ["None recorded."]
    un = S.unplaced()
    out += ["", "## Corpus declarations without a home", "",
            "A corpus declaration belongs to the passage that embeds it with `{{lean …}}`. These have none yet "
            "(helpers and small lemmas may stay here).", ""]
    out += [f"- `{S.display(n)}`" + (f" (mentioned in §{', §'.join(sorted(S.mentions[n]))})" if n in S.mentions else "") for n in un] or ["None."]
    cards = S.legacy.get("cards", {})
    out += ["", "## Inherited cards", ""]
    for disp, label in (("incorporated", "Incorporated: the treatment carries the card's mathematics"),
                        ("partly", "Partly incorporated: a named residue stays with the card"),
                        ("referenced", "Referenced: the treatment points to the card and does not carry it"),
                        ("outside", "Outside this subject")):
        cs = sorted(c for c, v in cards.items() if v.get("disposition") == disp)
        out += [f"**{label}** ({len(cs)})", ""]
        for c in cs:
            t = (S.seed.get("cards", {}).get(c, {}).get("title") or "")[:110]
            secs = ", ".join("§" + s for s in cards[c].get("sections", []))
            out.append(f"- `{c}` {t} {('→ ' + secs) if secs else ''}{(' — ' + cards[c]['note']) if cards[c].get('note') else ''}")
        out.append("")
    inh = S.inherited_declarations()
    by = {}
    for r in inh:
        by.setdefault(r["status"], []).append(r)
    out += ["## Inherited declarations", "",
            f"The seed cards cite {len(inh)} declarations. " + "; ".join(f"{len(v)} {k}" for k, v in sorted(by.items())) + ".", ""]
    for status in sorted(by):
        if status == "not carried":
            continue
        out += [f"**{status}** ({len(by[status])})", ""]
        out += [f"- `{r['decl']}` → {', '.join('`%s`' % S.display(x) for x in r['by'])}" for r in by[status]] + [""]
    nc = by.get("not carried", [])
    if nc:
        out += [f"**not carried** ({len(nc)}): still only in the inherited files, grouped by card", ""]
        g = {}
        for r in nc:
            for c in r["cards"]:
                g.setdefault(c, []).append(r["decl"].split(".")[-1])
        out += [f"- `{c}` ({cards.get(c, {}).get('disposition', '?')}): {', '.join(sorted(set(v)))}" for c, v in sorted(g.items())]
    return "\n".join(out) + "\n"


# ---------------------------------------------------------------- rendering (HTML explorer)

def md_inline(S, t, link=True):
    """Inline Markdown: code spans, strong, emphasis, links, backslash escapes.  With `link`, a code span that
    names a declaration or a block opens it, and `§id` points to that section of the account."""
    keep = []

    def stash(h):
        keep.append(h)
        return f"\x00{len(keep) - 1}\x00"

    def text(s):
        """Escaped code text; a long dotted or underscored name may break after `.`, `_` or `/`."""
        return re.sub(r"([._/])(?=[A-Za-z])", r"\1<wbr>", html.escape(s, quote=False))

    def code(m):
        raw = m.group(2).strip() or m.group(2)
        full = S.resolve(raw) if link else None
        if full:
            return stash(f'<a class="decl" href="#" data-decl="{html.escape(full)}"><code>{text(S.display(raw))}</code></a>')
        if link and raw in S.blocks:
            return stash(f'<a class="blk" href="#b-{html.escape(raw)}"><code>{text(raw)}</code></a>')
        return stash(f"<code>{text(raw)}</code>")

    def anchor(m):
        url = html.unescape(m.group(2))
        scheme = re.match(r"([A-Za-z][\w+.-]*):", url)
        if scheme and scheme.group(1).lower() not in ("http", "https", "mailto"):
            return m.group(0)
        return stash(f'<a href="{html.escape(url)}">') + m.group(1) + stash("</a>")

    def section(m):
        sid = m.group(1).rstrip("-")
        if not S.section(sid):
            return m.group(0)
        return stash(f'<a class="sec" href="#{html.escape(sid)}">§{html.escape(sid)}</a>') + m.group(1)[len(sid):]
    # code spans and backslash escapes are read left to right together, so `\` is code and \` is a literal backtick
    t = re.sub(r"(`+)(.+?)\1(?!`)|\\([\\`*_{}\[\]()#+.!|>§-])",
               lambda m: code(m) if m.group(1) else stash(html.escape(m.group(3))), t)
    t = html.escape(t, quote=False)
    t = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", anchor, t)
    if link:
        t = re.sub(r"§([\w-]+)", section, t)
    t = re.sub(r"\*\*\*(?=\S)(.+?)(?<=\S)\*\*\*", r"<strong><em>\1</em></strong>", t)
    t = re.sub(r"\*\*(?=\S)(.+?)(?<=\S)\*\*", r"<strong>\1</strong>", t)
    t = re.sub(r"(?<![\w*])\*(?=[^\s*])(.+?)(?<=[^\s*])\*(?![\w*])", r"<em>\1</em>", t)
    return re.sub(r"\x00(\d+)\x00", lambda m: keep[int(m.group(1))], t)


def md_html(S, text):
    """The small Markdown subset the accounts use: headings, paragraphs, nested lists, tables, quotations, rules
    and fenced code.  Not handled: images, raw HTML (it is shown as text), hard line breaks, TeX."""
    ITEM = re.compile(r"(\s*)([-*+]|\d+[.)])\s+(.*)")
    HEAD = re.compile(r"(#{1,6})\s+(.*\S)\s*$")
    RULE = re.compile(r"\s*([-*_])(\s*\1){2,}\s*$")
    SEP = re.compile(r"\s*:?-+:?\s*$")
    out, lines, i = [], text.split("\n"), 0

    def cells(row):
        """Split a table row on `|`, leaving `\\|` and pipes inside code spans alone."""
        row, cs, cur, tick, k = row.strip(), [], "", False, 0
        while k < len(row):
            ch = row[k]
            if ch == "\\" and row[k + 1:k + 2] == "|":
                cur += "|"; k += 2; continue
            if ch == "`":
                tick = not tick
            if ch == "|" and not tick:
                cs.append(cur); cur = ""
            else:
                cur += ch
            k += 1
        cs.append(cur)
        if cs and not cs[0].strip():
            cs = cs[1:]
        if cs and not cs[-1].strip():
            cs = cs[:-1]
        return [c.strip() for c in cs]

    def nest(items, k):
        """items[k:] at one indentation -> one list; deeper items nest inside the item before them."""
        base, (tag, start) = items[k][0], items[k][1]
        h = [f"<{tag}" + (f' start="{start}"' if tag == "ol" and start != 1 else "") + ">"]
        while k < len(items) and items[k][0] >= base:
            ind, _, txt = items[k]
            k += 1
            sub = ""
            if k < len(items) and items[k][0] > ind:
                sub, k = nest(items, k)
            h.append(f"<li>{md_inline(S, txt)}{sub}</li>")
        return "".join(h) + f"</{tag}>", k

    def starts_block(l):
        return l.startswith(("```", "|", ">")) or ITEM.match(l) or HEAD.match(l) or RULE.match(l)
    while i < len(lines):
        l = lines[i]
        if l.strip() == "":
            i += 1; continue
        if l.startswith("```"):
            j = i + 1
            while j < len(lines) and not lines[j].startswith("```"):
                j += 1
            out.append('<pre class="code"><code>' + html.escape("\n".join(lines[i + 1:j]), quote=False) + "</code></pre>"); i = j + 1; continue
        if RULE.match(l):
            out.append("<hr>"); i += 1; continue
        m = HEAD.match(l)
        if m:
            n = min(max(len(m.group(1)), 2), 5)
            out.append(f"<h{n}>{md_inline(S, m.group(2))}</h{n}>"); i += 1; continue
        if l.startswith(">"):
            j = i
            while j < len(lines) and lines[j].startswith(">"):
                j += 1
            out.append("<blockquote>" + md_html(S, "\n".join(re.sub(r"^> ?", "", x) for x in lines[i:j])) + "</blockquote>"); i = j; continue
        if l.startswith("|"):
            j, rows = i, []
            while j < len(lines) and lines[j].startswith("|"):
                rows.append(cells(lines[j])); j += 1
            head, align = "", []
            if len(rows) > 1 and rows[1] and all(SEP.match(c) for c in rows[1]):
                align = ["c" if c.startswith(":") and c.endswith(":") else "r" if c.endswith(":") else "" for c in rows[1]]
                head, rows = rows[0], rows[2:]

            def row(r, tag):
                return "<tr>" + "".join(f"<{tag}" + (f' class="{align[k]}"' if k < len(align) and align[k] else "")
                                        + f">{md_inline(S, c)}</{tag}>" for k, c in enumerate(r)) + "</tr>"
            out.append('<div class="scroll"><table>' + (f"<thead>{row(head, 'th')}</thead>" if head else "")
                       + "<tbody>" + "".join(row(r, "td") for r in rows) + "</tbody></table></div>"); i = j; continue
        if ITEM.match(l):
            items = []
            while i < len(lines) and lines[i].strip():
                m = ITEM.match(lines[i])
                if m:
                    num = re.match(r"\d+", m.group(2))
                    items.append([len(m.group(1).expandtabs(4)), ("ol", int(num.group(0))) if num else ("ul", 1), m.group(3)])
                elif lines[i].startswith((" ", "\t")):
                    items[-1][2] += " " + lines[i].strip()
                else:
                    break
                i += 1
            k = 0
            while k < len(items):
                h, k = nest(items, k)
                out.append(h)
            continue
        j = i + 1
        while j < len(lines) and lines[j].strip() and not starts_block(lines[j]):
            j += 1
        out.append("<p>" + md_inline(S, " ".join(x.strip() for x in lines[i:j])) + "</p>"); i = j
    return "\n".join(out)


def explorer_html(S):
    """views/index.html: tools/explorer.html with the account, the lists and the declaration data filled in."""
    esc = html.escape

    def lean_lines(d):
        """A statement as one block per source line, so the page can hang wrapped lines under their indentation."""
        d = S.record(d["name"])
        short, out = S.display(d["name"]), []
        src = d.get("source")                     # a definition is shown in full, as written
        for k, ln in enumerate((src or S.display(d.get("signature") or d["name"])).split("\n")):
            body = esc(ln, quote=False)
            if k == 0 and src:
                m = re.match(r"((?:\w+\s+)*?(?:def|inductive|structure|abbrev|opaque))\s+(\S+)(.*)$", ln)
                if m:
                    body = (f'<span class="kw">{esc(m.group(1))}</span> <b>{esc(m.group(2), quote=False)}</b>'
                            + esc(m.group(3), quote=False))
            elif k == 0:
                if ln.startswith(short):
                    body = f"<b>{esc(short, quote=False)}</b>" + esc(ln[len(short):], quote=False)
                if d.get("kind"):
                    body = f'<span class="kw">{esc(d["kind"])}</span> ' + body
            out.append(f'<span class="ln" data-i="{0 if k == 0 else len(ln) - len(ln.lstrip(" "))}">{body}</span>')
        return "".join(out)

    def evidence(n, d):
        line = status_line(S, d)
        rec = S.recovers.get(n)
        if rec:
            line += f" · recovers `{rec[0]}` @ `{short_pin(rec[1])}`"
        return md_inline(S, line, link=False)

    def xlink(T, sec, label):
        return (f'<a class="xsub" href="../../{esc(T.id)}/views/index.html#{esc(sec)}" data-subject="{esc(T.id)}" '
                f'data-hash="{esc(sec)}">{label}</a>')

    def home_html(n):
        h = S.home_of(n)
        if not h:
            return "its home is nowhere yet"
        T, sec = h
        title = md_inline(T, (T.section(sec) or {}).get("title") or sec, link=False)
        return (f'its home is <a href="#{esc(sec)}" data-stmt="{esc(n)}">§ {title}</a>' if T is S
                else "its home is " + xlink(T, sec, f"{esc(T.title)} § {title}"))

    M, others = S.memory, [T for T in S.memory.subjects.values() if T is not S]

    def abroad(n):
        """Passages of other subjects that rest on this declaration."""
        hit, rows = {n} | M.dependents([n]), []
        for T in others:
            x = impact_in(T, hit)
            for sec, v in x["sections"].items():
                rows.append({"subject": T.id, "title": T.title, "hash": sec,
                             "sec": (T.section(sec) or {}).get("title") or "Opening",
                             "what": passage_line(T, sec, v).split(": ", 1)[1]})
            for b in x["blocks"]:
                rows.append({"subject": T.id, "title": T.title, "hash": "b-" + b["id"],
                             "sec": (T.section(b["section"]) or {}).get("title") or "Opening",
                             "what": f"{BLOCK_KINDS[b['kind']].lower()} {b['id']} cites it"})
        return rows

    def home_in(n):
        h = M.home(n)
        if not h or h[0] is S:
            return None
        return {"subject": h[0].id, "title": h[0].title, "hash": h[1], "sec": (h[0].section(h[1]) or {}).get("title") or h[1]}

    def doc_html(d):
        doc = re.sub(r"^\s*recovers:[^\n]*\n?", "", d.get("doc") or "").strip()
        return md_html(S, doc) if doc else ""
    secs = []
    for s in S.sections:
        parts = []
        for kind, v in s["items"]:
            if kind == "p":
                parts.append(md_html(S, v))
            elif kind in ("lean", "use"):
                for n in v:
                    d = S.decls[n]
                    role = S.role(d)
                    used = f'<span class="usedhere">shown here; {home_html(n)}</span>' if kind == "use" else ""
                    parts.append(
                        f'<div class="stmt{" use" if kind == "use" else ""}" data-decl="{esc(n)}" tabindex="0" role="button">'
                        f'<pre><code>{lean_lines(d)}</code></pre>'
                        f'<div class="status"><span class="pill {esc(role)}">{esc(role)}</span>{used}'
                        f'<span class="ev">{evidence(n, d)}</span></div></div>')
            else:
                b = v
                extra = ""
                if b["grounds"]:
                    extra += f'<p class="meta">{grounds_label(b)} ' + ", ".join(md_inline(S, f"`{g}`") for g in b["grounds"]) + "</p>"
                if b["partial"]:
                    extra += '<p class="meta">Settled in part by ' + ", ".join(md_inline(S, f"`{g}`") for g in b["partial"]) + "</p>"
                if b["from"]:
                    extra += '<p class="meta ev">Inherited from ' + ", ".join(f"<code>{esc(c)}</code>" for c in b["from"]) + "</p>"
                parts.append(f'<aside class="block {b["kind"]}" id="b-{esc(b["id"])}"><div class="label">{BLOCK_KINDS[b["kind"]]}'
                             f'<span class="ev"> · <code>{esc(b["id"])}</code></span></div>{md_html(S, b["text"])}{extra}</aside>')
        cards = [(c, v) for c, v in sorted(S.legacy.get("cards", {}).items()) if s["id"] in v.get("sections", [])]
        if cards:
            rows = "".join(f"<tr><td><code>{esc(c)}</code></td><td>{esc((S.seed.get('cards', {}).get(c, {}).get('title') or '')[:120])}</td>"
                           f"<td>{esc(str(v.get('disposition')))}</td><td>{md_inline(S, v.get('note', ''))}</td></tr>" for c, v in cards)
            parts.append('<div class="ev scroll"><table><thead><tr><th>Inherited card</th><th>Title</th><th>Became</th><th>Note</th></tr></thead>'
                         f'<tbody>{rows}</tbody></table></div>')
        tag = f"h{min(max(s['level'], 2), 4)}"
        head = f'<{tag}>{md_inline(S, s["title"], link=False)}</{tag}>' if s["title"] else ""
        secs.append(f'<section id="{esc(s["id"])}" data-sec="{esc(s["id"])}">{head}{"".join(parts)}</section>')
    data = {
        "decls": {n: {"sig": d.get("source") or S.display(d.get("signature") or n), "kind": d.get("kind"), "role": S.role(d), "module": d.get("module"),
                      "line": d.get("line"), "doc": d.get("doc"), "docHtml": doc_html(d), "status": evidence(n, d),
                      "axioms": d.get("axioms", []),
                      "refs": [r for r in d.get("refs", []) if r in S.decls],
                      "usedBy": sorted(u for u in S.used_by.get(n, ()) if u in S.decls),
                      "home": S.homes.get(n), "homeIn": home_in(n), "shown": sorted(S.uses.get(n, ())),
                      "abroad": abroad(n), "mentions": sorted(S.mentions.get(n, ())),
                      "recovers": S.recovers.get(n), "short": S.display(n)}
                  for n, d in ((n, S.record(n)) for n in S.decls)},
        "sections": [{"id": s["id"], "title": s["title"], "level": s["level"]} for s in S.sections if s["title"]],
        "blocks": [{"id": b["id"], "kind": b["kind"], "section": b["section"], "grounds": b["grounds"] + b["partial"]} for b in S.blocks.values()],
        "blockKinds": BLOCK_KINDS,
        "subject": S.id,
        "others": [{"id": T.id, "title": T.title} for T in others],
    }
    nav = "".join(f'<a href="#{esc(s["id"])}" class="l{s["level"]}">{md_inline(S, s["title"], link=False)}</a>'
                  for s in S.sections if s["title"] and s["level"] <= 3)
    lists = md_html(S, re.sub(r"(?m)^## ", "### ", lists_md(S)))
    rec = md_html(S, re.sub(r"(?m)^## ", "### ", recovery_md(S)))
    n_sub = sum(1 for d in S.facts["decls"] if d.get("origin") == "subject" and S.role(d) in ("corpus", "example"))
    n_open = sum(1 for b in S.blocks.values() if b["kind"] in ("open", "argued"))
    with open(os.path.join(HERE, "tools", "explorer.html"), encoding="utf-8") as f:
        tpl = f.read()
    rep = {"TITLE": esc(S.title), "BUILD": esc(str(S.facts.get("build"))), "NAV": nav, "BODY": "\n".join(secs),
           "LISTS": lists, "RECOVERY": rec,
           # `<` is escaped so that nothing in a docstring can end or confuse the script element that carries the data
           "DATA": json.dumps(data, ensure_ascii=False).replace("<", "\\u003c"),
           "COUNTS": f"{n_sub} corpus declarations · {len(S.recovers)} inherited statements recovered · {n_open} open items · "
                     f"{len(S.legacy.get('cards', {}))} inherited cards accounted for",
           "SUBJECT": esc(S.id),
           "OTHERS": "".join(f' · <a class="xsub" href="../../{esc(T.id)}/views/index.html" data-subject="{esc(T.id)}" data-hash="">'
                             f'{esc(T.title)}</a>' for T in others)}
    # one pass, so text that happens to contain a placeholder is not filled in a second time
    return re.sub(r"\{\{([A-Z]+)\}\}", lambda m: rep.get(m.group(1), m.group(0)), tpl)


# ---------------------------------------------------------------- commands

def cmd_check(S, quiet=False):
    ok = S.check()
    for w in S.warnings:
        print("warning:", w)
    for e in S.errors:
        print("ERROR:", e)
    if not quiet or not ok:
        un = S.unplaced()
        print(f"{'ok' if ok else 'FAILED'}: {len(S.homes)} declarations have a home, {len(un)} corpus declarations have none, "
              f"{len(S.recovers)} recovered statements, {len(S.blocks)} blocks, {len(S.legacy.get('cards', {}))} inherited cards, "
              f"{len(S.errors)} errors, {len(S.warnings)} warnings")
    return ok


def cmd_build(S):
    ok = cmd_check(S)
    vd = os.path.join(S.dir, "views")
    os.makedirs(vd, exist_ok=True)
    if not ok:
        print("views not rebuilt"); return False
    for v in VIEWS:
        with open(os.path.join(vd, v + ".md"), "w", encoding="utf-8") as f:
            f.write(view_md(S, v))
    with open(os.path.join(vd, "index.html"), "w", encoding="utf-8") as f:
        f.write(explorer_html(S))
    print("wrote", os.path.relpath(vd, ROOT) + "/{" + ",".join(VIEWS) + "}.md and index.html")
    return True


def cmd_show(S, view, section):
    if section:
        s = S.section(section) or sys.exit(f"no section '{section}'; sections: " + ", ".join(x["id"] for x in S.sections if x["title"]))
        subs, take, hidden = [], False, 0
        for x in S.sections:                                   # a section is shown with its subsections
            if x is s:
                take = True
            elif take and x["level"] <= s["level"]:
                break
            if take:
                subs.append(section_md(S, x, view))
                hidden += sum(1 for k, v in x["items"] if k == "block" and v["kind"] in ("open", "argued"))
        print("\n\n".join(subs))
        if view == "mathematics" and hidden:
            print(f"\n({hidden} open or argued item(s) here are not shown in this reading: add --view investigation)")
    else:
        print(view_md(S, view))


def cmd_find(S, words):
    q = [w.lower() for w in words]

    def hit(t):
        t = (t or "").lower()
        return all(w in t for w in q)
    n = 0
    for name, d in S.decls.items():
        if hit(name + " " + d.get("signature", "") + " " + (d.get("doc") or "")):
            h = S.home_of(name)
            where = (f"home §{h[1]}" if h[0] is S else f"home {h[0].id} §{h[1]}") if h else \
                ("mentioned §" + ", §".join(sorted(S.mentions[name])) if name in S.mentions else "no home")
            print(f"declaration  {name}  [{S.role(d)}; {where}]\n             {S.display(d.get('signature', '')).splitlines()[0][:150]}"); n += 1
    for s in S.sections:
        for kind, v in s["items"]:
            if kind == "p" and hit(v):
                print(f"passage      §{s['id']}  {v.strip().splitlines()[0][:150]}"); n += 1
            elif kind == "block" and hit(v["text"] + " " + v["id"] + " " + " ".join(v["from"])):
                print(f"{v['kind']:<12} §{s['id']}  `{v['id']}` {v['text'].splitlines()[0][:130]}"); n += 1
    for c, v in S.legacy.get("cards", {}).items():
        title = S.seed.get("cards", {}).get(c, {}).get("title", "")
        if hit(c + " " + title + " " + v.get("note", "")):
            print(f"inherited    {c}  [{v['disposition']}; §{', §'.join(v.get('sections', [])) or '-'}]  {title[:110]}"); n += 1
    for r in S.inherited_declarations():
        if hit(r["decl"]):
            print(f"inherited    {r['decl']}  [{r['status']}]" + (f" → {', '.join(r['by'])}" if r["by"] else "") + f"  cited by {', '.join(sorted(r['cards']))}"); n += 1
    print(f"{n} hits")


def impact_in(T, hit):
    """What of subject T reads differently when the declarations in `hit` change."""
    secs = {}
    slot = lambda sec: secs.setdefault(sec, {"home": [], "mention": [], "use": []})
    for n in hit:
        if n in T.homes:
            slot(T.homes[n])["home"].append(n)
        for sec in T.mentions.get(n, ()):
            slot(sec)["mention"].append(n)
        for sec in T.uses.get(n, ()):
            slot(sec)["use"].append(n)
    order = [x["id"] for x in T.sections]
    secs = {k: secs[k] for k in sorted(secs, key=order.index)}
    blocks = [b for b in T.blocks.values() if hit & set(b["grounds"] + b["partial"])]
    recovered = sorted(T.recovers[n][0] for n in hit if n in T.recovers)
    return {"sections": secs, "blocks": blocks, "recovered": recovered}


def impact(S, names):
    full = []
    for n in names:
        r = S.resolve(n) or sys.exit(f"'{n}' names no declaration of this subject")
        full.append(r)
    dep = S.memory.dependents(full)
    hit = set(full) | dep
    r = impact_in(S, hit)
    stands = sorted(n for n in S.homes if n not in hit and S.role(S.decls[n]) in ("corpus", "example"))
    elsewhere = {}
    for T in S.memory.subjects.values():
        if T is not S:
            x = impact_in(T, hit)
            if x["sections"] or x["blocks"] or x["recovered"]:
                elsewhere[T.id] = x
    return dict(r, withdrawn=full, dependents=sorted(dep), stands=stands, elsewhere=elsewhere)


def passage_line(T, sec, v):
    what = []
    for key, verb in (("home", "states"), ("use", "shows"), ("mention", "mentions")):
        if v[key]:
            what.append(verb + " " + ", ".join(T.display(n) for n in sorted(set(v[key]))))
    return f"§{sec} {(T.section(sec) or {}).get('title', '')}: " + "; ".join(what)


def cmd_impact(S, names):
    r = impact(S, names)
    M = S.memory
    print("If these change or are withdrawn: " + ", ".join(S.display(n) for n in r["withdrawn"]))
    print(f"\n{len(r['dependents'])} declarations rest on them:")
    for n in r["dependents"]:
        d = S.record(n) if n in S.decls else M.table[n]
        T = M.owner(d)
        where = f"; home §{S.homes[n]}" if n in S.homes else ""
        print(f"  {S.display(n)}  [" + (S.role(d) if T is None or T is S else f"subject {T.id}") + where + "]")
    print("\nPassages to reread:")
    for sec, v in r["sections"].items():
        print("  " + passage_line(S, sec, v))
    if r["blocks"]:
        print("\nLimits and open items that cite them:")
        for b in r["blocks"]:
            print(f"  [{b['kind']} {b['id']}] (§{b['section']})")
    if r["recovered"]:
        print("\nInherited statements whose recovery rests on them:\n  " + "\n  ".join(r["recovered"]))
    for tid, x in r["elsewhere"].items():
        T = M.subjects[tid]
        print(f"\nIn the subject {T.title} (`{tid}`):")
        for sec, v in x["sections"].items():
            print("  " + passage_line(T, sec, v))
        for b in x["blocks"]:
            print(f"  [{b['kind']} {b['id']}] (§{b['section']}) cites them")
        for n in x["recovered"]:
            print(f"  recovery of {n} rests on them")
    print(f"\n{len(r['stands'])} stated results stand without them:\n  " + ", ".join(S.display(n) for n in r["stands"]))


def cmd_changes(S, against):
    """What changed since an earlier facts.json (a Git revision, or a file): statements, definitions, and statements
    that read the same and now mean something else because a definition under them changed."""
    if os.path.isfile(against):
        oldf = load_json(against)
    else:
        rel = os.path.relpath(os.path.join(S.dir, "facts.json"), ROOT)
        p = subprocess.run(["git", "-C", ROOT, "show", f"{against}:{rel}"], capture_output=True, text=True)
        if p.returncode:
            sys.exit(f"no facts.json at {against}")
        oldf = json.loads(p.stdout)
    old = {d["name"]: d for d in oldf["decls"]}
    comparable = oldf.get("format") == S.facts.get("format")
    oldM = digests(old)[0] if comparable else {}
    changed, n = [], 0
    for name, d in sorted(S.decls.items()):
        o = old.get(name)
        if o is None:
            print("added      ", name); n += 1
        elif o.get("signature") != d.get("signature"):
            print("statement  ", name); changed.append(name)
        elif o.get("body") != d.get("body"):
            print("definition ", name, "(its statement reads the same; what it means changed)"); changed.append(name)
        elif comparable and oldM.get(name) != S.meaning.get(name):
            print("meaning    ", name, "(reads the same; a definition it is stated with changed)")
    for name in sorted(old):
        if name not in S.decls:
            print("removed    ", name); n += 1
    if not comparable:
        print("(the earlier facts.json has another format: meaning changes under unchanged statements are not compared)")
    stale = [r for r in S.review_state() if r["state"] != "current"]
    if stale:
        print("\nReviews that examined an earlier version:")
        for r in stale:
            print(f"  §{r.get('section')} by {r.get('by')} on {r.get('on')}: {r['state']}")
    if changed:
        print(); cmd_impact(S, changed)
    elif not n:
        print("no statement or definition changed")


# -- facts: run Lean

def lean_setup(args):
    lean = args.lean or shutil.which("lean")
    homes = [os.environ.get("CASCADE_RUNTIME_HOME"), os.path.expanduser("~/.cascade/runtime-home")]
    for h in homes:
        if not lean and h:
            c = sorted(glob.glob(os.path.join(h, "toolchains", "*", "bin", "lean")))
            lean = c[-1] if c else None
    cands = [args.foundation, os.environ.get("CASCADE_FOUNDATION")]
    work = os.environ.get("CASCADELAB_WORK") or os.path.expanduser("~/.cascade/lab-work")
    cands += sorted(glob.glob(os.path.join(work, "foundations", "*")))
    proj = None
    for c in cands:
        for sub in ("", "NATIVE/LEAN"):
            if c and os.path.isdir(os.path.join(c, sub, ".lake", "build", "lib", "lean")):
                proj = os.path.join(c, sub); break
        if proj:
            break
    if not lean or not proj:
        sys.exit("Lean or the compiled foundation was not found. In a Lab workspace run this through python_script; "
                 "elsewhere pass --lean BIN --foundation DIR.")
    path = [os.path.join(proj, ".lake", "build", "lib", "lean")] + sorted(glob.glob(os.path.join(proj, ".lake", "packages", "*", ".lake", "build", "lib", "lean")))
    lean_setup.foundation = proj                   # where the adopted sources are, for showing adopted definitions in full
    return lean, path


def local_imports(path):
    out = []
    for m in re.findall(r"^import\s+(\S+)", open(path, encoding="utf-8").read(), re.M):
        if os.path.exists(os.path.join(ROOT, module_path(m))):
            out.append(m)
    return out


def compile_modules(lean, lean_path, modules, root=ROOT, build=None):
    """Elaborate modules (and their local imports) in dependency order; returns the olean directory."""
    build = build or os.path.join(HERE, "build", "olean")
    os.makedirs(build, exist_ok=True)
    cache_p = os.path.join(build, "cache.json")
    cache = load_json(cache_p, {})
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        for i in re.findall(r"^import\s+(\S+)", open(os.path.join(root, module_path(m)), encoding="utf-8").read(), re.M):
            if os.path.exists(os.path.join(root, module_path(i))):
                visit(i)
        order.append(m)
    for m in modules:
        visit(m)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([build] + lean_path))
    dirty = set()
    for m in order:
        src = os.path.join(root, module_path(m))
        out = os.path.join(build, module_path(m)[:-5] + ".olean")
        digest = sha256_file(src)
        deps = [i for i in re.findall(r"^import\s+(\S+)", open(src, encoding="utf-8").read(), re.M) if i in seen]
        if cache.get(m) == digest and os.path.exists(out) and not (dirty & set(deps)):
            continue
        os.makedirs(os.path.dirname(out), exist_ok=True)
        p = subprocess.run([lean, f"--root={root}", "-o", out, src], capture_output=True, text=True, env=env, cwd=root)
        errs = [l for l in p.stdout.splitlines() if ": error" in l]
        if p.returncode or errs:
            sys.stdout.write(p.stdout[-4000:] + p.stderr[-2000:])
            sys.exit(f"{module_path(m)} does not elaborate")
        cache[m] = digest; dirty.add(m)
        print("elaborated", module_path(m))
        json.dump(cache, open(cache_p, "w"))
    return build, env, order


def make_facts(sid, args, build=None):
    """Elaborate the subject's modules and read the facts off the elaborated environment."""
    d = sdir(sid)
    meta = load_json(os.path.join(d, "subject.json"))
    lean, lean_path = lean_setup(args)
    modules = list(meta["modules"])
    build, env, order = compile_modules(lean, lean_path, modules, build=build)
    # names the account embeds that are not the subject's own (adopted statements shown beside the corpus)
    apath = os.path.join(d, "account.md")
    text = open(apath, encoding="utf-8").read() if os.path.exists(apath) else ""
    cited = {x for m in re.findall(r"\{\{lean\s+(.+?)\}\}", text) for x in m.split()}
    cited |= {x for m in re.findall(r"^>\s*(?:grounds|partial):\s*(.*)$", text, re.M) for x in m.replace(",", " ").split()}
    cited |= set(re.findall(r"`([A-Z][\w.']*\.[\w.']+)`", text))
    extra, also = set(), set()
    for x in {x for x in cited if x.split(".")[0] in ADOPTED_ROOTS} | set(meta.get("also_describe", [])):
        parts = x.split(".")
        home = next((".".join(parts[:i]) for i in range(len(parts), 0, -1)
                     if os.path.exists(os.path.join(lean_setup.foundation, *parts[:i]) + ".lean")), None)
        if home == x:
            continue                                       # the name of an adopted module, not of a statement
        extra.add(x)
        if home:
            also.add(home)                                 # so that a cited adopted statement is found even when no
    extra = sorted(extra)                                  # corpus module happens to import its module
    tpl = open(os.path.join(HERE, "tools", "Facts.lean.in"), encoding="utf-8").read()
    tpl = (tpl.replace("/-IMPORTS-/", "\n".join("import " + m for m in modules + sorted(also - set(modules))))
              .replace("/-MODULES-/", ", ".join("`" + m for m in modules))
              .replace("/-EXTRA-/", ", ".join("`" + x for x in extra)))
    fpath = os.path.join(build, "..", f"Facts_{sid}.lean")
    with open(fpath, "w", encoding="utf-8") as f:
        f.write(tpl)
    p = subprocess.run([lean, f"--root={ROOT}", fpath], capture_output=True, text=True, env=env, cwd=ROOT)
    m = re.search(r"MEMORY_FACTS_BEGIN\n(.*)\nMEMORY_FACTS_END", p.stdout, re.S)
    if not m:
        sys.stdout.write(p.stdout[-4000:] + p.stderr[-2000:]); sys.exit("the fact extractor failed")
    decls = sorted(json.loads(m.group(1)), key=lambda x: x["name"])
    texts = {}
    for x in decls:                       # a definition is read in full: keep its source text beside its signature
        if x.get("kind") in ("def", "inductive", "opaque") and x.get("line") and x.get("endLine"):
            base = ROOT if x.get("origin") == "subject" else getattr(lean_setup, "foundation", ROOT)
            path = os.path.join(base, module_path(x["module"]))
            if not os.path.exists(path):
                continue
            texts.setdefault(path, open(path, encoding="utf-8").read().split("\n"))
            src = "\n".join(texts[path][x["line"] - 1:x["endLine"]]).strip()
            src = re.sub(r"\A/--.*?-/\s*", "", src, flags=re.S)
            if len(src) < 1500 and not src.startswith("deriving"):
                x["source"] = src
    versions = load_json(os.path.join(ROOT, "VERSIONS.json"), {})
    release = (versions.get("cascade") or {}).get("active_release")
    ordinary = (((versions.get("cascade") or {}).get("releases") or {}).get(release) or {}).get("ordinary_build")
    facts = {"subject": sid,
             "build": args.build or os.environ.get("CASCADE_BUILD_ID") or (ordinary or "unknown"),
             "release": release, "format": "MEMORY-FACTS-2",
             "lean": subprocess.run([lean, "--version"], capture_output=True, text=True).stdout.strip(),
             "sources": {module_path(mo): sha256_file(os.path.join(ROOT, module_path(mo))) for mo in order},
             "decls": decls}
    facts["digest"] = _h([json.dumps(decls, ensure_ascii=False, sort_keys=True)])[:16]
    return facts


def cmd_facts(sid, args):
    facts = make_facts(sid, args)
    decls = facts["decls"]
    with open(os.path.join(sdir(sid), "facts.json"), "w", encoding="utf-8") as f:
        json.dump(facts, f, ensure_ascii=False, indent=0, sort_keys=True)
        f.write("\n")
    print(f"facts.json: {sum(1 for x in decls if x.get('origin') == 'subject')} subject declarations, "
          f"{sum(1 for x in decls if x.get('origin') == 'outside')} referred to outside it, build {facts['build']}, "
          f"digest {facts['digest']} (the same sources on the same release give the same digest anywhere)")


def affected_subjects(base):
    """Subjects whose facts could differ from Git revision `base`: one of the Lean files its facts were generated
    from changed (its own modules or any it imports, another subject's included), or its facts or module list did,
    or the extractor or the adopted release did."""
    p = subprocess.run(["git", "-C", ROOT, "diff", "--name-only", base, "--"], capture_output=True, text=True)
    if p.returncode:
        sys.exit(f"cannot compare with '{base}': {p.stderr.strip()}")
    changed = set(p.stdout.split("\n"))
    rel = os.path.relpath(HERE, ROOT)
    every = bool(changed & {f"{rel}/tools/Facts.lean.in", "VERSIONS.json"})
    out = []
    for sid in subject_ids():
        d = sdir(sid)
        facts = load_json(os.path.join(d, "facts.json"), {})
        meta = load_json(os.path.join(d, "subject.json"), {"modules": {}})
        mine = set(facts.get("sources", {})) | {module_path(m) for m in meta["modules"]}
        mine |= {os.path.relpath(os.path.join(d, f), ROOT) for f in ("facts.json", "subject.json")}
        if every or changed & mine:
            out.append(sid)
    return out


def cmd_verify(ids, args):
    """The whole verification: elaborate each subject's Lean afresh, regenerate its facts and compare them with the
    committed facts.json, then run the ordinary check.  Fails when a module does not elaborate, when the committed
    facts are not what the sources give, or when the check fails.  --changed REF limits the Lean work to subjects
    whose sources differ from that revision; --plan only says which those are."""
    if args.changed:
        aff = affected_subjects(args.changed)
        ids = [i for i in ids if i in aff]
    if args.plan:
        print(f"subjects={' '.join(ids)}\nneeds_lean={'true' if ids else 'false'}")
        return 0
    bad = []
    if not ids:
        print(f"no subject's Lean differs from {args.changed}: nothing to elaborate")
    tmp = tempfile.mkdtemp(prefix="memory-verify-")
    try:
        for sid in ids:
            old = load_json(os.path.join(sdir(sid), "facts.json"), {})
            try:
                new = make_facts(sid, args, build=os.path.join(tmp, "olean"))
            except SystemExit as e:
                print(f"FAILED {sid}: {e}"); bad.append(sid); continue
            if new["digest"] == old.get("digest") and new["sources"] == old.get("sources"):
                print(f"ok {sid}: elaborated afresh; the committed facts are what the sources give (digest {new['digest']})")
                continue
            a, b = {x["name"]: x for x in old.get("decls", [])}, {x["name"]: x for x in new["decls"]}
            diff = sorted(n for n in set(a) | set(b) if a.get(n) != b.get(n))
            files = sorted(f for f in set(old.get("sources", {})) | set(new["sources"])
                           if old.get("sources", {}).get(f) != new["sources"].get(f))
            what = (f"committed digest {old.get('digest')}, the sources give {new['digest']}; {len(diff)} declarations differ: "
                    + ", ".join(diff[:8]) + (" …" if len(diff) > 8 else "")) if diff else \
                   ("the declarations agree, but it was generated from other text of " + ", ".join(files))
            print(f"FAILED {sid}: the committed facts.json is stale ({what}). "
                  f"Run `memory.py facts {sid}`, then `build`, and commit.")
            bad.append(sid)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    Memory._cache = None
    ok = all([cmd_check(S, quiet=True) for S in Memory.get().subjects.values()])
    print("check all: " + ("ok" if ok else "FAILED"))
    return 1 if bad or not ok else 0


def cmd_bridge(S, name, args):
    b = next((x for x in S.meta.get("bridges", []) if x["name"] == name), None) or sys.exit(f"no bridge '{name}' in subject.json")
    lean, lean_path = lean_setup(args)
    sha = b["base"].split(":")[-1]
    tmp = tempfile.mkdtemp(prefix="memory-bridge-")
    try:
        for f in b["inherited"]:
            p = subprocess.run(["git", "-C", ROOT, "show", f"{sha}:{f}"], capture_output=True)
            if p.returncode:
                sys.exit(f"{f} is not readable at {sha} (fetch the commit first: git fetch origin {sha})")
            os.makedirs(os.path.dirname(os.path.join(tmp, f)), exist_ok=True)
            open(os.path.join(tmp, f), "wb").write(p.stdout)
        for m in list(S.modules) + [b["file"][:-5].replace("/", ".")]:
            src = os.path.join(ROOT, module_path(m))
            dst = os.path.join(tmp, module_path(m))
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            shutil.copy(src, dst)
        mods = [b["file"][:-5].replace("/", ".")]
        compile_modules(lean, lean_path, mods, root=tmp, build=os.path.join(tmp, ".olean"))
        print(f"bridge {name}: ok against {b['base']}")
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# -- seed: pull inherited cards from research memory

def lab_call(tool, **kw):
    url = os.environ.get("CASCADE_LAB_URL", "https://api.cascadelab.dev").rstrip("/")
    hdr = {"content-type": "application/json"}
    if os.environ.get("CASCADE_LAB_TOKEN"):
        hdr["authorization"] = "Bearer " + os.environ["CASCADE_LAB_TOKEN"]
    kw = {k: v for k, v in kw.items() if v is not None}
    try:
        with urllib.request.urlopen(urllib.request.Request(f"{url}/api/v1/{tool}", json.dumps(kw).encode(), hdr), timeout=120) as r:
            return json.load(r)
    except urllib.error.HTTPError as e:
        try:
            return json.loads(e.read())
        except ValueError:
            return {"ok": False, "error": f"HTTP {e.code}"}


def today():
    return subprocess.run(["date", "-u", "+%Y-%m-%d"], capture_output=True, text=True).stdout.strip()


def seed_source(stores, head, day):
    """One true sentence about where a seed was read from."""
    names = {"production": "production research memory" + (f" at {head[:12]}" if head else "")}
    said = [names.get(s) or ("working " + s.replace(":", " ") if s.startswith("edition:") else s) for s in sorted(stores)]
    return (" and ".join(said) or "nothing could be read") + f", read {day}"


def cmd_seed(sid, args):
    """Cards named with --card, cards citing a --decl, and (with --neighbours) cards one relation away from a --card.
    Each card records the store it was actually read from and when.  A card that cannot be read keeps what an earlier
    read gave, marked `unread`; so does its cited Lean when only the sources cannot be read.  Either case exits 1."""
    d = sdir(sid)
    path = os.path.join(d, "seed.json")
    seed = load_json(path, {"cards": {}})
    prior = seed.get("cards", {})
    bind = {"commission": args.commission, "participant_id": args.participant if args.commission else None}
    ids = set(args.card or []) | set(prior)
    day = today()
    problems = []
    for decl in args.decl or []:
        j = lab_call("research_search", decl=decl, limit=60, **bind)
        if not j.get("ok"):
            problems.append(f"search for cards citing {decl} failed: {str(j.get('error') or j)[:160]}")
        for r in (j.get("result") or {}).get("results", []):
            if r.get("match", "exact") == "exact":
                ids.add(r["id"])
    todo, done, stores = sorted(ids), {}, set()
    while todo:
        cid = todo.pop()
        if cid in done:
            continue
        j = lab_call("research_get", id=cid, **bind)
        if not j.get("ok"):
            why = str(j.get("error") or j)[:200]
            if cid in prior:                       # an earlier commitment and its cited Lean are never dropped
                done[cid] = dict(prior[cid], unread={"on": day, "error": why})
                problems.append(f"{cid} could not be read ({why}): its earlier entry is kept, marked unread")
            else:
                done[cid] = None
                problems.append(f"{cid} could not be read ({why}): not added")
            continue
        res = j["result"]
        r = res["record"]
        store = res.get("store") or "production"
        stores.add(store)
        j2 = lab_call("research_get", id=cid, section="sources", **bind)
        src = j2.get("result") or {}
        lean = []
        for key in ("lean", "indexed_lean"):
            for L in src.get(key) or []:
                pin = L.get("source") or (("exp:" + L["build"]) if re.fullmatch(r"[0-9a-f]{40}", str(L.get("build") or "")) else None)
                lean.append({"decl": L["decl"], "source": pin, "path": L.get("path")})
        rel = [x["from"] for x in r.get("inbound") or [] if re.fullmatch(r"[a-z0-9]{8}", str(x.get("from")))]
        for x in (r.get("frontmatter") or {}).get("relations") or []:
            rel += [v for k, v in x.items() if isinstance(v, str) and re.fullmatch(r"[a-z0-9]{8}", v)]
        done[cid] = {"title": r["title"], "kind": r["kind"], "grade": r.get("grade") or r.get("state"),
                     "revision": r.get("revision"), "version": r.get("version"),
                     "origin": src.get("origin_commissions") or [], "lean": lean, "related": sorted(set(rel)),
                     "read": {"store": store, "on": day}}
        if not j2.get("ok"):
            why = str(j2.get("error") or j2)[:200]
            old = prior.get(cid, {})
            done[cid].update(lean=old.get("lean", []), origin=old.get("origin", []),
                             unread_sources={"on": day, "error": why})
            problems.append(f"{cid}: its sources could not be read ({why}): "
                            + ("the cited Lean of the earlier read is kept" if old else "no cited Lean is recorded"))
        if args.neighbours and cid in (args.card or []):
            todo += [x for x in rel if x not in done]
    seed["cards"] = {k: done[k] for k in sorted(done) if done[k]}
    head = None
    if "production" in stores:
        head = ((lab_call("research_status").get("result") or {}).get("head"))
    if stores:                                    # a refresh in which nothing could be read keeps the earlier label
        seed["memory"] = seed_source(stores, head, day)
        seed["read"] = {"stores": sorted(stores), "on": day, **({"production_head": head} if head else {})}
    with open(path, "w", encoding="utf-8") as f:
        json.dump(seed, f, ensure_ascii=False, indent=1, sort_keys=True); f.write("\n")
    cards = seed["cards"]
    print(f"seed.json: {len(cards)} cards, {sum(len(c['lean']) for c in cards.values())} cited declarations; "
          + (seed_source(stores, head, day) if stores else "nothing could be read: the earlier seed is kept"))
    for p_ in problems:
        print("NOT READ:", p_)
    if problems:
        sys.exit(1)


# ---------------------------------------------------------------- contributing and revising

HEADING = re.compile(r"(#{1,4})\s+(.*?)(?:\s*\{#([\w-]+)\})?\s*$")
META = re.compile(r">\s*(from|grounds|partial):\s*(.*)$")


def section_spans(text):
    """[(section id, first line, line after its last)] of account.md, as `_parse` names the sections."""
    lines, spans, fence = text.split("\n"), [], False
    for i, line in enumerate(lines):
        if line.startswith("```"):
            fence = not fence
        h = None if fence else HEADING.match(line)
        if h and len(h.group(1)) > 1:
            if spans:
                spans[-1][2] = i
            spans.append([h.group(3) or re.sub(r"[^a-z0-9]+", "-", h.group(2).lower()).strip("-"), i, len(lines)])
    return lines, spans


def block_span(lines, block_id):
    for i, line in enumerate(lines):
        m = re.match(r">\s*\[!(\w+)\]\s*([\w-]*)\s*$", line)
        if m and m.group(2) == block_id:
            j = i + 1
            while j < len(lines) and lines[j].startswith(">"):
                j += 1
            return i, j
    return None


def norm(t):
    return " ".join(re.sub(r"[^a-z0-9 ]+", " ", t.lower()).split())


def nearest(subjects, text, limit=4):
    """Existing passages and items closest to a new contribution, by shared uncommon words."""
    words = {w for w in norm(text).split() if len(w) > 3}
    rows = []
    for S in subjects:
        for sec in S.sections:
            for kind, v in sec["items"]:
                t = v if kind == "p" else v["text"] if kind == "block" else " ".join(S.decls[n].get("signature", "") + " " + (S.decls[n].get("doc") or "") for n in v)
                have = {w for w in norm(t).split() if len(w) > 3}
                score = len(words & have) / ((len(words) * len(have)) ** 0.5 or 1)
                if score > 0.2:
                    label = f"[{v['kind']} {v['id']}]" if kind == "block" else "statement" if kind in ("lean", "use") else "passage"
                    rows.append((score, f"{S.id} §{sec['id']} {label}: {' '.join(t.split())[:200]}"))
    return [r for _, r in sorted(rows, reverse=True)[:limit]]


def write_account(S, lines):
    with open(os.path.join(S.dir, "account.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines))


def item_text(args):
    if args.text_file:
        return (sys.stdin.read() if args.text_file == "-" else open(args.text_file, encoding="utf-8").read()).strip()
    return " ".join(args.rest[1:] if args.command in ("amend",) else args.rest).strip()


def flat(v):
    """Options that name several things may be repeated or given as a,b,c."""
    return [y for x in v or [] for y in x.split(",") if y]


def cmd_amend(S, args):
    """Improve an item where it is: replace its text, change its kind, add cards or grounds, move it, rename it."""
    bid = args.rest[0] if args.rest else sys.exit("amend: name the block id")
    b = S.blocks.get(bid) or sys.exit(f"no block '{bid}'")
    lines = S.text.split("\n")
    i, j = block_span(lines, bid)
    head, body = lines[i], lines[i + 1:j]
    meta = {k: [] for k in ("from", "grounds", "partial")}
    for l in body:
        m = META.match(l)
        if m:
            meta[m.group(1)] += m.group(2).replace(",", " ").split()
    text = item_text(args)
    words = [l for l in body if not META.match(l)] if not text else ["> " + t for t in text.split("\n")]
    for key, vals in (("from", args.origin), ("grounds", args.grounds), ("partial", args.partial)):
        for v in vals or []:
            if key != "from" and not S.resolve(v) and v.split(".")[0] not in ADOPTED_ROOTS:
                sys.exit(f"--{key} {v}: no such declaration in facts.json")
            if v not in meta[key]:
                meta[key].append(v)
    kind, new_id = args.kind or b["kind"], args.id or bid
    if new_id != bid and new_id in S.blocks:
        sys.exit(f"a block with the id '{new_id}' exists")
    if kind == "limit" and not meta["grounds"]:
        sys.exit("a limit names its Lean witness: add --grounds")
    block = [f"> [!{kind}] {new_id}"] + words + [f"> {k}: " + " ".join(v) for k, v in meta.items() if v]
    if args.section or args.after:
        del lines[i:j]
        while i < len(lines) and i > 0 and lines[i].strip() == "" and lines[i - 1].strip() == "":
            del lines[i]
        if args.after:
            span = block_span(lines, args.after) or sys.exit(f"--after {args.after}: no such block")
            end = span[1]
        else:
            S.section(args.section) or sys.exit(f"no section '{args.section}'")
            _, spans = section_spans("\n".join(lines))
            end = next(e for sid, _, e in spans if sid == args.section)
        while end > 0 and lines[end - 1].strip() == "":
            end -= 1
        lines[end:end] = [""] + block
        if end + len(block) + 1 < len(lines) and lines[end + len(block) + 1].strip():
            lines.insert(end + len(block) + 1, "")
    else:
        lines[i:j] = block
    text_out = "\n".join(lines)
    if new_id != bid:                                      # references to the item follow its new name
        text_out = re.sub(r"`%s`" % re.escape(bid), f"`{new_id}`", text_out)
    write_account(S, text_out.split("\n"))
    print(f"[{kind} {new_id}] amended. Run `memory.py build {S.id}` to regenerate the views.")


def cmd_dispose(S, args):
    """Record what became of an inherited card."""
    card = args.rest[0] if args.rest else sys.exit("dispose: name the card id")
    how = args.to or sys.exit("dispose: say what became of it with --as incorporated|partly|referenced|outside")
    for sec in flat(args.sections):
        S.section(sec) or sys.exit(f"no section '{sec}'")
    if how == "partly" and not args.note:
        sys.exit("partly: name the residue that stays with the card in --note")
    path = os.path.join(S.dir, "legacy.json")
    data = load_json(path, {"cards": {}, "declarations": {}})
    old = data["cards"].get(card, {})
    data["cards"][card] = {"disposition": how, "sections": flat(args.sections) or old.get("sections", []),
                           "note": args.note if args.note is not None else old.get("note", "")}
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1); f.write("\n")
    if card not in S.seed.get("cards", {}):
        print(f"note: {card} is not in seed.json; `memory.py seed {S.id} --card {card}` pulls its title and cited Lean")
    print(f"{card}: {how}" + (f" → §{', §'.join(data['cards'][card]['sections'])}" if data["cards"][card]["sections"] else ""))


def cmd_add(S, args):
    """Leave an open question, an unformalized argument, a limit, a premise or a note at the passage it concerns."""
    text = item_text(args) or sys.exit("add: give the text of the item (as arguments, --text-file PATH, or --text-file - for stdin)")
    kind = args.kind or "open"
    everyone = [S] + [T for T in S.memory.subjects.values() if T is not S]
    for T in everyone:                                    # an item already recorded is returned, not repeated
        for b in T.blocks.values():
            if norm(b["text"]) == norm(text):
                sys.exit(f"already recorded: {T.id} §{b['section']} [{b['kind']} {b['id']}]. Nothing written.")
    near = nearest(everyone, text)
    if near:
        print("Nearest existing material (improve it there if it is the same matter):")
        for r in near:
            print("  " + r)
    if not args.section and not args.after:
        print("\nNo --section given. Sections of this subject: " + ", ".join(x["id"] for x in S.sections if x["title"]))
        sys.exit(1)
    if args.after and not args.section:
        args.section = (S.blocks.get(args.after) or sys.exit(f"--after {args.after}: no such block"))["section"]
    S.section(args.section) or sys.exit(f"no section '{args.section}'")
    bid = args.id or re.sub(r"[^a-z0-9]+", "-", " ".join(text.lower().split()[:6])).strip("-")
    if bid in S.blocks:
        sys.exit(f"a block with the id '{bid}' exists in §{S.blocks[bid]['section']}; choose another --id")
    for key in ("grounds", "partial"):
        for raw in getattr(args, key) or []:
            if not S.resolve(raw):
                if raw.split(".")[0] in ADOPTED_ROOTS:      # an adopted statement the corpus has not yet referred to
                    print(f"note: {raw} is not in facts.json yet; run `memory.py facts {S.id}` and the check will confirm it exists")
                else:
                    sys.exit(f"--{key} {raw}: no such declaration in facts.json")
    if kind == "limit" and not args.grounds:
        sys.exit("a limit is a demonstrated boundary: name its Lean witness with --grounds (or record it as open or argued)")
    block = [f"> [!{kind}] {bid}"] + ["> " + t for t in text.split("\n")]
    for key, vals in (("from", args.origin), ("grounds", args.grounds), ("partial", args.partial)):
        if vals:
            block.append(f"> {key}: " + " ".join(vals))
    if args.after and not args.section:
        args.section = S.blocks[args.after]["section"] if args.after in S.blocks else sys.exit(f"--after {args.after}: no such block")
    lines, spans = section_spans(S.text)
    if args.after:
        span = block_span(lines, args.after) or sys.exit(f"--after {args.after}: no such block")
        end = span[1]
    else:                                                 # the end of that section's own text, before any subsection
        end = next(e for sid, _, e in spans if sid == args.section)
    while end > 0 and lines[end - 1].strip() == "":
        end -= 1
    if args.dry_run:
        print(f"\nWould add to §{args.section}:\n" + "\n".join(block)); return
    lines[end:end] = [""] + block
    if end + len(block) + 1 < len(lines) and lines[end + len(block) + 1].strip():
        lines.insert(end + len(block) + 1, "")
    write_account(S, lines)
    print(f"\nadded [{kind} {bid}] to §{args.section}. Run `memory.py build {S.id}` to regenerate the views.")


def cmd_answer(S, args):
    """Record that an open item is answered.  With --residue the part still open stays, under the same id, and the
    views show what settled the rest; without it the item leaves the live lists (Git keeps what it said)."""
    bid = args.rest[0] if args.rest else sys.exit("answer: name the block id")
    b = S.blocks.get(bid) or sys.exit(f"no block '{bid}'; open items: " + ", ".join(k for k, v in S.blocks.items() if v["kind"] in ("open", "argued")))
    if b["kind"] not in ("open", "argued"):
        sys.exit(f"'{bid}' is a {b['kind']}, not an open item")
    by = args.by or sys.exit("answer: name the declaration(s) that answer it with --by")
    full = []
    for raw in by:
        n = S.resolve(raw) or sys.exit(f"--by {raw}: no such declaration in facts.json (elaborate it and run `facts` first)")
        d = S.decls[n]
        if "sorryAx" in d.get("axioms", []) or d.get("missing"):
            sys.exit(f"{n} is not established in this build")
        if not args.residue and n not in S.homes and S.role(d) != "adopted":
            sys.exit(f"{n} has no home in the account: state it with {{{{lean {raw}}}}} where it belongs first, so the answer can be found")
        full.append(n)
    lines = S.text.split("\n")
    i, j = block_span(lines, bid)
    if args.residue:
        meta = [l for l in lines[i + 1:j] if META.match(l)]
        partial = next((l for l in meta if META.match(l).group(1) == "partial"), None)
        have = META.match(partial).group(2).replace(",", " ").split() if partial else []
        names = have + [r for r in by if S.resolve(r) not in {S.resolve(h) for h in have}]
        meta = [l for l in meta if l is not partial] + ["> partial: " + " ".join(names)]
        lines[i:j] = [lines[i]] + ["> " + t for t in args.residue.split("\n")] + meta
        write_account(S, lines)
        print(f"[{b['kind']} {bid}] now states the residue; settled in part by {', '.join(S.display(n) for n in full)}.")
    else:
        del lines[i:j]
        while i < len(lines) and i > 0 and lines[i].strip() == "" and lines[i - 1].strip() == "":
            del lines[i]
        write_account(S, lines)
        print(f"[{b['kind']} {bid}] answered by {', '.join(S.display(n) + ' (§' + str(S.homes.get(n, 'adopted')) + ')' for n in full)}; it leaves the live lists.")
    print(f"Run `memory.py build {S.id}` to regenerate the views.")


def cmd_review(S, args):
    """Record that someone examined a passage as it reads now.  A later change to its words, or to the meaning of
    a statement in it, marks the review as outrun; nothing is deleted."""
    sid = args.rest[0] if args.rest else sys.exit("review: name the section id")
    sec = S.section(sid) or sys.exit(f"no section '{sid}'")
    who = ", ".join(x.strip() for x in args.by) if args.by else sys.exit("review: say who examined it with --by")
    r = {"section": sid, "by": who, "on": today(),
         "verdict": args.verdict or "read", "note": args.note or "", "digest": S.section_digest(sec)}
    path = os.path.join(S.dir, "reviews.json")
    data = load_json(path, {"reviews": []})
    data["reviews"].append(r)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=1); f.write("\n")
    print(f"review of §{sid} by {who} recorded at version {r['digest']}")


def cmd_new(sid, args):
    """Start a subject: the files a treatment needs, empty."""
    if not re.fullmatch(r"[a-z][a-z0-9-]{1,40}", sid):
        sys.exit("a subject id is lowercase letters, digits and hyphens")
    d = os.path.join(HERE, "subjects", sid)
    if os.path.exists(d):
        sys.exit(f"subject '{sid}' exists")
    os.makedirs(d)
    title = args.title or sid.replace("-", " ").capitalize()
    mods = {}
    for m in args.module or []:
        name, _, role = m.partition(":")
        mods[name] = role or "corpus"
        if not os.path.exists(os.path.join(ROOT, module_path(name))):
            print(f"note: {module_path(name)} does not exist yet")
    dump = lambda name, obj: json.dump(obj, open(os.path.join(d, name), "w", encoding="utf-8"), ensure_ascii=False, indent=2)
    dump("subject.json", {"title": title, "namespaces": [], "display_strip": [], "modules": mods, "also_describe": []})
    dump("legacy.json", {"cards": {}, "declarations": {}})
    dump("seed.json", {"cards": {}})
    with open(os.path.join(d, "account.md"), "w", encoding="utf-8") as f:
        f.write(f"# {title}\n\n## The objects {{#objects}}\n\nWhat is this subject about, and which constructions does it use?\n")
    print(f"created subjects/{sid}/. Next: write the Lean under CascadeMemory/Corpus/, list its modules in subject.json,\n"
          f"`memory.py facts {sid}`, `memory.py seed {sid} --card ID ...`, write account.md, `memory.py build {sid}`.")


def cmd_decl(S, raw):
    n = S.resolve(raw) or sys.exit(f"'{raw}' names no declaration of this subject (try `find`)")
    d = S.decls[n]
    print(statement_text(S, d) + "\n")
    print(re.sub(r"</?sub>|`", "", f"{n} · {status_line(S, d)}"))
    if d.get("doc"):
        print("\n" + d["doc"].strip())
    h = S.home_of(n)
    print("\nhome: " + ("none" if not h else f"§{h[1]}" if h[0] is S else f"{h[0].id} §{h[1]}")
          + ("; shown in §" + ", §".join(sorted(S.uses[n])) if n in S.uses else "")
          + ("; mentioned in §" + ", §".join(sorted(S.mentions[n])) if n in S.mentions else ""))
    if n in S.recovers:
        print(f"recovers: {S.recovers[n][0]} @ {S.recovers[n][1]}")
    uses = [r for r in S.record(n).get("refs", []) if r in S.decls or r in S.memory.homes]
    print("rests on: " + (", ".join(S.display(u) for u in uses) or "nothing of this subject"))
    print("used by: " + (", ".join(S.display(u) for u in sorted(S.used_by.get(n, ()))) or "nothing"))
    cited = [b for b in S.blocks.values() if n in b["grounds"] + b["partial"]]
    if cited:
        print("cited by: " + ", ".join(f"[{b['kind']} {b['id']}] §{b['section']}" for b in cited))


def cards_index(subjects):
    """Every inherited card a maintained subject has taken up -> where, as what, and what stays with the card."""
    rows = {}
    for S in subjects:
        for c, v in S.legacy.get("cards", {}).items():
            r = rows.setdefault(c, {"id": c, "title": "", "treated": []})
            r["title"] = r["title"] or S.seed.get("cards", {}).get(c, {}).get("title", "")
            r["treated"].append({"subject": S.id, "disposition": v.get("disposition"), "note": v.get("note", ""),
                                 "sections": [{"id": x, "title": re.sub(r"[`*]", "", (S.section(x) or {}).get("title") or x)}
                                              for x in v.get("sections", [])]})
    return [rows[k] for k in sorted(rows)]


def cards_md(subjects):
    out = ["<!-- generated by CascadeMemory/memory.py build all -->", "# Inherited cards and their maintained treatments", "",
           "A card listed here has been taken up by a maintained subject. *incorporated*: the subject now states what "
           "the card said. *partly*: the subject states part and the note names what stays with the card. *referenced*: "
           "the subject points to the card and the card remains the account. *outside*: read and found not to belong. "
           "A card not listed has not been taken up; it remains the record. `memory.py find all CARD` gives the same "
           "answer at a terminal.", "",
           "| Card | Title | Subject | Became | Passages | What stays with the card |", "| --- | --- | --- | --- | --- | --- |"]
    by = {S.id: S for S in subjects}
    for r in cards_index(subjects):
        for t in r["treated"]:
            secs = " ".join(f"[§{x['id']}]({t['subject']}/views/mathematics.md#{x['id']})" for x in t["sections"]) or "–"
            note = " ".join(t["note"].split()).replace("|", "\\|")
            out.append(f"| `{r['id']}` | {r['title'][:90].replace('|', '/')} | {by[t['subject']].title} | {t['disposition']} | {secs} | {note} |")
    return "\n".join(out) + "\n"


def shell_html(subjects):
    data = {"subjects": [{"id": S.id, "title": S.title, "src": f"{S.id}/views/index.html"} for S in subjects],
            "cards": cards_index(subjects)}
    with open(os.path.join(HERE, "tools", "shell.html"), encoding="utf-8") as f:
        return f.read().replace("{{DATA}}", json.dumps(data, ensure_ascii=False).replace("<", "\\u003c"))


def index_md(subjects):
    out = ["<!-- generated by CascadeMemory/memory.py build all -->", "# Maintained subjects", "",
           "Open [index.html](index.html) in a browser for every subject on one page. "
           "[cards.md](cards.md) says where each inherited card is now treated.", "",
           "| Subject | Statements with a home | Shown from another subject | Open items | Inherited cards | Read |",
           "| --- | --- | --- | --- | --- | --- |"]
    for S in subjects:
        n_open = sum(1 for b in S.blocks.values() if b["kind"] in ("open", "argued"))
        out.append(f"| {S.title} (`{S.id}`) | {len(S.homes)} | {len(S.uses)} | {n_open} | {len(S.legacy.get('cards', {}))} | "
                   f"[mathematics]({S.id}/views/mathematics.md) · [investigation]({S.id}/views/investigation.md) · "
                   f"[evidence]({S.id}/views/evidence.md) · [lists]({S.id}/views/lists.md) · [explorer]({S.id}/views/index.html) |")
    return "\n".join(out) + "\n"


def cards_json(subjects):
    """The card index for programs (the research server reads it at the deployed commit): the same dispositions as
    cards.md, keyed by card."""
    by = {S.id: S for S in subjects}
    cards = {}
    for r in cards_index(subjects):
        seen = next((by[t["subject"]].seed.get("cards", {}).get(r["id"], {}) for t in r["treated"]
                     if r["id"] in by[t["subject"]].seed.get("cards", {})), {})
        cards[r["id"]] = {"title": r["title"], "card_revision": seen.get("revision"),
                          "treated": [dict(t, title=by[t["subject"]].title) for t in r["treated"]]}
    return json.dumps({"format": "MEMORY-CARDS-1", "subjects": {S.id: S.title for S in subjects}, "cards": cards},
                      ensure_ascii=False, indent=0, sort_keys=True) + "\n"


def write_shared(subjects):
    d = os.path.join(HERE, "subjects")
    for name, text in (("README.md", index_md(subjects)), ("cards.md", cards_md(subjects)), ("cards.json", cards_json(subjects)),
                       ("index.html", shell_html(subjects))):
        with open(os.path.join(d, name), "w", encoding="utf-8") as f:
            f.write(text)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["facts", "build", "check", "verify", "show", "find", "impact", "changes", "seed",
                                        "bridge", "add", "amend", "answer", "review", "dispose", "new"])
    ap.add_argument("subject")
    ap.add_argument("rest", nargs="*")
    ap.add_argument("--view", default="mathematics", choices=VIEWS)
    ap.add_argument("--section"); ap.add_argument("--decl-name", dest="decl_name")
    ap.add_argument("--against", default="HEAD")
    ap.add_argument("--lean"); ap.add_argument("--foundation"); ap.add_argument("--build")
    ap.add_argument("--card", action="append"); ap.add_argument("--decl", action="append")
    ap.add_argument("--neighbours", action="store_true")
    ap.add_argument("--commission"); ap.add_argument("--participant", default="lead")
    ap.add_argument("--kind", choices=sorted(BLOCK_KINDS)); ap.add_argument("--id")
    ap.add_argument("--from", dest="origin", action="append"); ap.add_argument("--grounds", action="append")
    ap.add_argument("--partial", action="append"); ap.add_argument("--by", action="append")   # each may be a,b,c
    ap.add_argument("--after"); ap.add_argument("--text-file", dest="text_file")
    ap.add_argument("--as", dest="to", choices=["incorporated", "partly", "referenced", "outside"])
    ap.add_argument("--sections", action="append")
    ap.add_argument("--residue"); ap.add_argument("--note"); ap.add_argument("--verdict")
    ap.add_argument("--title"); ap.add_argument("--module", action="append")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--changed", metavar="REF"); ap.add_argument("--plan", action="store_true")
    a = ap.parse_intermixed_args()        # options may come before the text of an item (Python 3.12 needs this)
    a.origin, a.grounds, a.partial, a.by = flat(a.origin), flat(a.grounds), flat(a.partial), flat(a.by)
    if a.command == "new":
        return cmd_new(a.subject, a)
    if a.command == "verify":
        sys.exit(cmd_verify(subject_ids() if a.subject == "all" else [a.subject], a))
    if a.subject == "all":
        ids = subject_ids()
        if a.command == "facts":
            for sid in ids:
                cmd_facts(sid, a)
            return
        subjects = [load(x) for x in ids]
        if a.command == "find":
            for S in subjects:
                print(f"== {S.id}"); cmd_find(S, a.rest)
            return
        if a.command in ("check", "build"):
            ok = all([(cmd_build(S) if a.command == "build" else cmd_check(S)) for S in subjects])
            if ok and a.command == "build":
                write_shared(subjects)
            sys.exit(0 if ok else 1)
        sys.exit(f"`{a.command} all` is not a thing: name a subject ({', '.join(ids)})")
    if a.command == "facts":
        return cmd_facts(a.subject, a)
    if a.command == "seed":
        return cmd_seed(a.subject, a)
    S = load(a.subject)
    if a.command == "check":
        sys.exit(0 if cmd_check(S) else 1)
    if a.command == "build":
        sys.exit(0 if cmd_build(S) else 1)
    if a.command == "show":
        return cmd_decl(S, a.decl_name) if a.decl_name else cmd_show(S, a.view, a.section)
    if a.command == "find":
        return cmd_find(S, a.rest)
    if a.command == "impact":
        return cmd_impact(S, a.rest)
    if a.command == "changes":
        return cmd_changes(S, a.against)
    if a.command == "bridge":
        return cmd_bridge(S, a.rest[0], a)
    if a.command == "add":
        return cmd_add(S, a)
    if a.command == "amend":
        return cmd_amend(S, a)
    if a.command == "dispose":
        return cmd_dispose(S, a)
    if a.command == "answer":
        return cmd_answer(S, a)
    if a.command == "review":
        return cmd_review(S, a)


if __name__ == "__main__":
    main()
