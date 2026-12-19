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

  facts SUBJECT [--portable]   elaborate the subject's Lean and rewrite facts.json
  build SUBJECT                                   check, then regenerate views/
  check SUBJECT                                   check only; exit 1 on an error
  show SUBJECT [--view V] [--section ID]          print a view or one section (V: mathematics, investigation, evidence, lists)
  find SUBJECT QUERY...                           search prose, declarations, statements, open items, inherited cards
  impact SUBJECT DECL...                          what depends on these declarations: results, passages, open items
  changes SUBJECT [--against REV]                 statements and definitions that changed since REV (default HEAD)
  verify SUBJECT|all [--changed REV] [--plan]     elaborate afresh, regenerate the facts, compare with facts.json, check
  sources SUBJECT|all [--json]                    for every inherited card: which revision of it each subject read, from
                                                  which store and when, or NOT READ (reads no network)
  seed SUBJECT [--card ID]... [--decl NAME]...    pull inherited cards from research memory (needs CASCADE_LAB_TOKEN)
  bridge SUBJECT NAME                             stage pinned Git sources with --prepare-bridge FILE, then check in the Lab
  new SUBJECT --title T --module M                start a subject

  add SUBJECT --kind K --section S TEXT           leave an open question, argument, limit, premise or note at a passage
  amend SUBJECT BLOCK [TEXT] [--kind K] ...       improve an item where it is
  answer SUBJECT BLOCK --by DECL [--residue T]    record a full or partial answer to an open item
  dispose SUBJECT CARD --as HOW [--sections S]    what became of an inherited card
  examine SUBJECT SECTION                         the reviewer's packet: the passage at its version, with its statements,
                                                  grounds, uses, inherited cards, reviews, and what changed in a revision
  review SUBJECT SECTION --by WHO [--at VERSION] [--verdict accept|object|...] [--return ID] --note T
                                                  a review of the passage as it reads (refused if not at VERSION)
  review SUBJECT SECTION --answer REVIEW --by WHO --note T      answer an objection; it stays on the record

A REVISION is provisional work on subjects, kept apart from the settled text and recoverable without Git or a
transcript: `CascadeMemory/revisions/<NAME>/` holds why it was opened, the base it started from, who did what, what
is settled and notes of unfinished work.  While one is open, add/amend/answer/dispose take `--who NAME`.

  revision status [NAME] [--commitments] [--json] what a successor runs first: would the replacement still answer the
                                                  earlier questions, what changed, what is settled, what is unfinished
  revision begin NAME --subjects S[,S] --commission C --question T --who WHO [--base COMMIT]
  revision note NAME TEXT [--section SUBJECT:S] [--who WHO]  |  revision note NAME --done N
  revision claim NAME SUBJECT SECTION... --who WHO [--file PATH] [--note T]     sign a direct edit
  revision settle NAME SUBJECT SECTION... --by WHO [--at VERSION]  |  --card ID[,ID]  |  --all  |  --withdraw
  revision enact NAME --by WHO [--dry-run] [--accept SUBJECT:SECTION|all]       base + exactly the settled portions
  revision reopen NAME --by WHO                   bring the provisional text back after an enactment
  revision close NAME                             remove only a published revision in a Git checkout

Standard library only.  Everything a view shows is computed from account.md, legacy.json, seed.json and
facts.json; edit those, never the views.
"""
import argparse, contextlib, difflib, glob, hashlib, html, io, json, os, re, shutil, subprocess, sys, tempfile, time
import urllib.error, urllib.request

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


def copy_text(src, dst):
    """Copy a file's content and nothing else.  In a Lab workspace the files of the tree belong to another user:
    their content can be rewritten and their mode cannot, so a copy that also copies the mode (shutil.copy) fails after
    it has written, and leaves the work half done."""
    shutil.copyfile(src, dst)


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

    def __init__(self, dirs=None):
        """`dirs` ({subject id: directory}) reads the subjects from elsewhere: a revision's base, or a staged result."""
        dirs = dirs or {sid: sdir(sid) for sid in subject_ids()}
        self.subjects = {sid: Subject(sid, self, dirs[sid]) for sid in sorted(dirs)}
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
    def __init__(self, sid, memory, d=None):
        self.id, self.dir, self.memory = sid, d or sdir(sid), memory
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

    def subtree(self, s):
        """A section with its subsections.  The opening text (`top`) stands alone."""
        out = [s]
        for x in self.sections[self.sections.index(s) + 1:] if s["id"] != "top" else []:
            if x["level"] <= s["level"]:
                break
            out.append(x)
        return out

    def version(self, s):
        """The digest a review or a settlement names: the passage with its subsections, as it reads now."""
        return self.section_digest(s, own=s["id"] == "top")

    def review_state(self, sid=None):
        """Each recorded review with whether the passage still reads as it did when examined, and whether it is an
        objection nobody has answered."""
        out = []
        for r in self.reviews:
            s = self.section(r.get("section"))
            if sid and r.get("section") != sid:
                continue
            state = "passage gone" if not s else "current" if self.version(s) == r.get("digest") else "outrun"
            out.append(dict(r, state=state, id=review_id(r), objection=is_objection(r) and not r.get("answered")))
        return out

    def stale(self):
        """[(Lean file, what happened to it)] for sources that are gone or changed since facts.json was generated."""
        out = []
        for path, digest in self.facts.get("sources", {}).items():
            p = os.path.join(ROOT, path)
            if not os.path.exists(p):
                out.append((path, "gone"))
            elif sha256_file(p) != digest:
                out.append((path, "changed"))
        return out

    # -- checks

    def check(self):
        E, W = self.errors, self.warnings
        if not self.facts["decls"]:
            E.append("facts.json is missing or empty: run `memory.py facts`")
        for path, what in self.stale():
            E.append(f"facts.json names {path}, which is gone: run `memory.py facts`" if what == "gone" else
                     f"{path} changed after facts.json was generated: run `memory.py facts`")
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
                E.append(f"{d['name']} depends on axioms outside propext, Classical.choice and Quot.sound: "
                         f"{sorted(ax - STANDARD_AXIOMS)} (`memory.py check corpus` names a path to each)")
        # recovery claims carry their own statement check in the Lean source
        src = {}
        for name, (inherited, pin) in self.recovers.items():
            d = self.decls[name]
            if self.role(d) in ("recovers", "bridge"):
                paths = [os.path.join(ROOT, module_path(d["module"]))]
            elif d.get("origin") == "subject":
                # the inherited result is a theorem of the corpus itself: the claim sits on that theorem and
                # the check is in one of the subject's `recovers` modules
                paths = [os.path.join(ROOT, module_path(m)) for m, r in self.modules.items() if r == "recovers"]
            else:
                continue
            for path in paths:
                src.setdefault(path, open(path, encoding="utf-8").read() if os.path.exists(path) else "")
            short = name.split(".")[-1]
            if not any(re.search(r"SameStatement\s*\(@%s\)\s*\(@%s\)" % (re.escape(short), re.escape(inherited)), src[path])
                       for path in paths):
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
            if r["objection"]:
                W.append(f"objection to §{r.get('section')} by {r.get('by')} ({r.get('on')}, review {r['id']}) is unanswered: "
                         + " ".join((r.get("note") or "").split())[:160])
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


def review_id(r):
    """A short name for a recorded review, stable while the record is kept."""
    return r.get("id") or _h([r.get("section"), r.get("by"), r.get("on"), r.get("digest"), r.get("note")])[:8]


def is_objection(r):
    return str(r.get("verdict") or "").lower().startswith("object")


def review_extra(r):
    """What a review carries beyond who, when and what: shown only when recorded, so older records read as before."""
    out = ""
    if r.get("independent") is False:
        out += " · not independent: the reviewer contributed to this passage or its Lean"
    if r.get("return"):
        out += f" · return `{r['return']}`"
    if r.get("answered"):
        x = r["answered"]
        out += f" · answered by {x.get('by')} on {x.get('on')}: {x.get('note', '')}"
    elif is_objection(r):
        out += f" · **unanswered objection** (`{review_id(r)}`)"
    return out


def review_line(r):
    how = {"current": "examined this version", "outrun": "examined an earlier version: the passage, or the meaning of a "
           "statement in it, has changed since", "passage gone": "the passage it examined no longer exists"}[r["state"]]
    return (f"<sub>Review · {r.get('by')} · {r.get('on')} · {r.get('verdict', 'read')} · {how}"
            + (f" · {r['note']}" if r.get("note") else "") + review_extra(r) + "</sub>")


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
            + (f" · {r['note']}" if r.get("note") else "") + review_extra(r) for r in rs] or ["None recorded."]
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


def cmd_check_corpus(a):
    """DESIGN §6's integrity checks over the whole research corpus (consolidation/integrity.py): transitive sorry,
    axioms outside the standard three, duplicate homes, final-name disjointness and commission labels."""
    sys.path.insert(0, os.path.join(HERE, "consolidation"))
    import integrity
    argv = ["check"] + (["--json"] if a.json else []) + (["--dump", a.dump] if a.dump else [])
    return integrity.main(argv)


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


def merged_table(facts_by_subject):
    """One table over every subject, as `Memory` makes it: the owning subject's record is the authoritative one."""
    table = {}
    for sid in sorted(facts_by_subject):
        for d in (facts_by_subject[sid] or {}).get("decls", []):
            if d.get("origin") == "subject" or d["name"] not in table:
                table[d["name"]] = d
    return table


def earlier_facts(S, against):
    """(the subject's earlier facts, {subject: facts} of the other subjects beside it, where those were read).

    A statement's meaning is followed through the declarations it is stated with, and those may belong to another
    subject: this subject's file holds only a copy of them, without what they in turn refer to.  So the earlier table
    needs the other subjects as well (#453).  They are taken from the same place as the earlier file when `against`
    names a place that has them: a Git revision, or a facts.json inside a tree of subjects (a revision's base).  A
    facts.json on its own has nothing beside it: the other subjects are then read as they are now, with the earlier
    file's copy of a declaration deciding its statement and definition."""
    if os.path.isfile(against):
        oldf = load_json(against)
        here = os.path.dirname(os.path.abspath(against))
        if os.path.exists(os.path.join(here, "subject.json")):
            up = os.path.dirname(here)
            others = {x: load_json(os.path.join(up, x, "facts.json")) for x in sorted(os.listdir(up))
                      if x != os.path.basename(here) and os.path.exists(os.path.join(up, x, "subject.json"))
                      and os.path.exists(os.path.join(up, x, "facts.json"))}
            return oldf, others, "tree"
        mine = {d["name"]: d for d in oldf.get("decls", []) if d.get("origin") != "subject"}
        others = {}
        for T in S.memory.subjects.values():
            if T is not S:
                others[T.id] = {"decls": [
                    dict(d, kind=mine[d["name"]].get("kind"), signature=mine[d["name"]].get("signature"),
                         body=mine[d["name"]].get("body")) if d["name"] in mine and d.get("origin") == "subject" else d
                    for d in T.facts["decls"]]}
        return oldf, others, "present"

    def at(sid):
        rel = os.path.relpath(os.path.join(HERE, "subjects", sid, "facts.json"), ROOT)
        p = subprocess.run(["git", "-C", ROOT, "show", f"{against}:{rel}"], capture_output=True, text=True)
        return None if p.returncode else json.loads(p.stdout)
    oldf = at(S.id)
    if oldf is None:
        sys.exit(f"no facts.json at {against}")
    rel = os.path.relpath(os.path.join(HERE, "subjects"), ROOT)
    p = subprocess.run(["git", "-C", ROOT, "ls-tree", "-d", "--name-only", f"{against}:{rel}"], capture_output=True, text=True)
    others = {x: at(x) for x in p.stdout.split() if x != S.id}
    return oldf, {x: f for x, f in others.items() if f}, "revision"


def cmd_changes(S, against):
    """What changed since an earlier facts.json (a Git revision, or a file): statements, definitions, and statements
    that read the same and now mean something else because a definition under them changed."""
    oldf, others, where = earlier_facts(S, against)
    old = {d["name"]: d for d in oldf["decls"]}
    comparable = oldf.get("format") == S.facts.get("format")
    # the earlier meanings over every subject, as the present ones are: the file alone holds only copies of the
    # declarations another subject owns, and a copy digests differently from the owner's record
    oldM = digests(merged_table({**others, S.id: oldf}))[0] if comparable else {}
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
    elif where == "present" and others:
        print("(the earlier file stands alone, so the other subjects are read as they are now: a change inside another "
              "subject, below\n the declarations this file copies, is not compared.  Name a Git revision, or a facts.json "
              "inside a tree of subjects, to compare those too)")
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

def registered_build(build):
    """Server build IDs add a digest to the registry name."""
    return re.sub(r"-[0-9a-f]{16}$", "", build or "")


def portable_lean(args, registry):
    """Only CI or a deliberate verification run may consult a portable installation."""
    source = registry["releases"][registry["active_release"]]["source"]
    ctx = json.loads(subprocess.check_output([sys.executable, "-I", "-B", os.path.join(ROOT, "scripts/foundation.py"),
                                              "show", "--foundation", source, "--json"]))
    proj = os.path.realpath(args.foundation or ctx["project"])
    if os.path.isdir(os.path.join(proj, "NATIVE", "LEAN")):
        proj = os.path.join(proj, "NATIVE", "LEAN")
    manifest = os.path.join(proj, "..", "..", "NATIVE_MANIFEST.sha256")
    if not os.path.isfile(manifest) or sha256_file(manifest) != ctx["native_manifest_sha256"]:
        sys.exit("Portable project does not match the adopted source manifest.")
    if sha256_file(ctx["lock_path"]) != ctx["lock_sha256"]:
        sys.exit("Portable runtime lock differs from the registered lock.")
    rt = os.path.join(ROOT, "CascadeRuntime/bin/cascade-runtime")
    status = json.loads(subprocess.check_output([rt, "--lock", ctx["lock_path"], "status", "--project", proj]))
    if (status["lean"]["githash"] != ctx["lean_commit"] or status.get("n_cache_key_expected") != ctx["build_key"]
            or (status.get("n_cache_stamp") or {}).get("key") != ctx["build_key"]
            or not all(v == "ok" for v in status["packages"].values())):
        sys.exit("Portable Lean, dependency pins or compiled foundation differ from the registered build.")
    return os.path.join(status["lean"]["bin"], "lean"), proj, ctx["build_key"]


def lean_setup(args):
    registry = load_json(os.path.join(ROOT, "VERSIONS.json"), {})["cascade"]
    release = registry["active_release"]
    ordinary = registry["releases"][release]["ordinary_build"]
    ident = os.environ.get("CASCADE_BUILD_ID")
    if ident:
        proj, lean = os.environ.get("CASCADE_FOUNDATION"), shutil.which("lean")
        if not proj or not lean or os.environ.get("CASCADE_WS_KIND") == "release":
            sys.exit("Use a research workspace with its mounted foundation for maintained subjects.")
        if registered_build(ident) != ordinary:
            sys.exit(f"Workspace build {ident} differs from this checkout's ordinary build {ordinary}. "
                     "Keep this pin for historical work and use a matching workspace for maintained facts.")
        fingerprint = ident
    elif args.portable or os.environ.get("GITHUB_ACTIONS") == "true":
        lean, proj, fingerprint = portable_lean(args, registry)
        ident = ordinary
    else:
        sys.exit("Run Lean work through python_script in a Lab workspace. For independent verification use --portable.")
    if args.build and args.build not in (ordinary, ident):
        sys.exit(f"Requested build {args.build} differs from {ident}.")
    if args.lean and os.path.realpath(args.lean) != os.path.realpath(lean):
        sys.exit("Requested Lean differs from the selected toolchain.")
    if args.foundation and os.path.realpath(proj) not in (os.path.realpath(args.foundation),
                                                          os.path.realpath(os.path.join(args.foundation, "NATIVE/LEAN"))):
        sys.exit("Requested project differs from the mounted foundation.")
    lib = os.path.join(proj, ".lake/build/lib/lean")
    if not os.path.isdir(lib):
        sys.exit("The selected foundation lacks its compiled library.")
    path = [lib] + sorted(glob.glob(os.path.join(proj, ".lake/packages/*/.lake/build/lib/lean")))
    return lean, path, proj, ident, fingerprint


def local_imports(path):
    out = []
    for m in re.findall(r"^import\s+(\S+)", open(path, encoding="utf-8").read(), re.M):
        if os.path.exists(os.path.join(ROOT, module_path(m))):
            out.append(m)
    return out


def compile_modules(lean, lean_path, modules, *, fingerprint, root=ROOT, build=None):
    """Elaborate modules (and their local imports) in dependency order; returns the olean directory."""
    build = build or os.path.join(HERE, "build", "olean")
    os.makedirs(build, exist_ok=True)
    cache_p = os.path.join(build, "cache.json")
    cache = load_json(cache_p, {})
    order, imports = [], {}

    def visit(m):
        if m in imports:
            return
        with open(os.path.join(root, module_path(m)), encoding="utf-8") as f:
            found = re.findall(r"^[ \t]*(?:public\s+)?(?:meta\s+)?import\s+(\S+)", f.read(), re.M)
        imports[m] = [i for i in found if os.path.exists(os.path.join(root, module_path(i)))]
        for i in imports[m]:
            visit(i)
        order.append(m)
    for m in modules:
        visit(m)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([build] + lean_path))
    for m in order:
        src = os.path.join(root, module_path(m))
        out = os.path.join(build, module_path(m)[:-5] + ".olean")
        deps = imports[m]
        # An importer may be built in another run, after a dependency has already been rebuilt.
        digest = _h([fingerprint, sha256_file(src), *(cache.get(i, "") for i in deps)])
        if cache.get(m) == digest and os.path.exists(out):
            continue
        os.makedirs(os.path.dirname(out), exist_ok=True)
        p = subprocess.run([lean, f"--root={root}", "-o", out, src], capture_output=True, text=True, env=env, cwd=root)
        errs = [l for l in p.stdout.splitlines() if ": error" in l]
        if p.returncode or errs:
            sys.stdout.write(p.stdout[-4000:] + p.stderr[-2000:])
            sys.exit(f"{module_path(m)} does not elaborate")
        cache[m] = digest
        print("elaborated", module_path(m))
        with open(cache_p, "w") as f:
            json.dump(cache, f)
    return build, env, order


def make_facts(sid, args, build=None):
    """Elaborate the subject's modules and read the facts off the elaborated environment."""
    d = sdir(sid)
    meta = load_json(os.path.join(d, "subject.json"))
    lean, lean_path, foundation, ident, fingerprint = lean_setup(args)
    modules = list(meta["modules"])
    build, env, order = compile_modules(lean, lean_path, modules, fingerprint=fingerprint, build=build)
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
                     if os.path.exists(os.path.join(foundation, *parts[:i]) + ".lean")), None)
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
            base = ROOT if x.get("origin") == "subject" else foundation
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
    facts = {"subject": sid,
             "build": ident,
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
            if new["release"] != old.get("release") or registered_build(new["build"]) != registered_build(old.get("build")):
                print(f"FAILED {sid}: facts name {old.get('release')} / {old.get('build')}, checked {new['release']} / {new['build']}")
                bad.append(sid)
                continue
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
    sha = b["base"].split(":")[-1]
    if not re.fullmatch(r"[0-9a-f]{40}", sha):
        sys.exit("Bridge requires a full Git commit.")
    for path in b["inherited"] + [b["file"]] + [module_path(m) for m in S.modules]:
        if os.path.isabs(path) or ".." in path.split("/") or not path.endswith(".lean"):
            sys.exit("Invalid bridge source path.")
    if args.prepare_bridge or not args.bridge_input:
        if not args.prepare_bridge and not args.portable:
            sys.exit("Stage the sources with --prepare-bridge FILE in Git, then supply --bridge-input FILE --bridge-sha256 HASH.")
        files = {}
        for f in b["inherited"]:
            p = subprocess.run(["git", "-C", ROOT, "show", f"{sha}:{f}"], capture_output=True)
            if p.returncode:
                sys.exit(f"{f} is not readable at {sha} (fetch the commit first: git fetch origin {sha})")
            files[f] = p.stdout.decode("utf-8")
        if args.prepare_bridge:
            packet = json.dumps({"base": b["base"], "files": files}, sort_keys=True, ensure_ascii=False).encode()
            with open(args.prepare_bridge, "xb") as out:
                out.write(packet)
            print(f"{b['base']} sha256={hashlib.sha256(packet).hexdigest()}")
            return
    else:
        with open(args.bridge_input, "rb") as f:
            packet = f.read()
        if hashlib.sha256(packet).hexdigest() != args.bridge_sha256:
            sys.exit("Bridge input differs from the Git export digest.")
        data = json.loads(packet)
        files = data["files"]
        if data["base"] != b["base"] or set(files) != set(b["inherited"]):
            sys.exit("Bridge input does not match the subject pin and file list.")
    lean, lean_path, _, ident, fingerprint = lean_setup(args)
    tmp = tempfile.mkdtemp(prefix="memory-bridge-")
    try:
        for f in b["inherited"]:
            os.makedirs(os.path.dirname(os.path.join(tmp, f)), exist_ok=True)
            with open(os.path.join(tmp, f), "wb") as out:
                out.write(files[f].encode("utf-8"))
        for m in list(S.modules) + [b["file"][:-5].replace("/", ".")]:
            src = os.path.join(ROOT, module_path(m))
            dst = os.path.join(tmp, module_path(m))
            os.makedirs(os.path.dirname(dst), exist_ok=True)
            copy_text(src, dst)
        mods = [b["file"][:-5].replace("/", ".")]
        compile_modules(lean, lean_path, mods, fingerprint=fingerprint, root=tmp, build=os.path.join(tmp, ".olean"))
        print(f"bridge {name}: ok against {b['base']} on {ident}")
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
    bind = {"commission": args.commission, "participant_id": (args.participant or "lead") if args.commission else None}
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
        if b["from"]:                                      # the item's `from:` line goes with it; the cards' own record stays
            print(f"The item came from {', '.join(b['from'])}, and that line leaves with it. If what became of "
                  f"{'that card' if len(b['from']) == 1 else 'those cards'} should name the statement, say so in the note: "
                  f"`memory.py dispose {S.id} CARD --as HOW --sections … --note \"…\"`.")
    print(f"Run `memory.py build {S.id}` to regenerate the views.")


def cmd_review(S, args):
    """Record that someone examined a passage as it reads now.  A later change to its words, or to the meaning of
    a statement in it, marks the review as outrun; nothing is deleted.  With --at the review is refused unless the
    passage still reads as it did at that version.  An objection (--verdict object) stays in the lists and the check
    until someone answers it (--answer REVIEW), and stays on the record after that."""
    sid = args.rest[0] if args.rest else sys.exit("review: name the section id")
    sec = S.section(sid) or sys.exit(f"no section '{sid}'")
    who = ", ".join(x.strip() for x in args.by) if args.by else sys.exit("review: say who examined it with --by")
    path = os.path.join(S.dir, "reviews.json")
    data = load_json(path, {"reviews": []})

    def write():
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1); f.write("\n")
    if args.answer:
        r = next((x for x in data["reviews"] if review_id(x) == args.answer and x.get("section") == sid), None) or sys.exit(
            f"no review '{args.answer}' of §{sid}; objections: "
            + (", ".join(f"{x['id']} (§{x.get('section')})" for x in S.review_state() if is_objection(x)) or "none"))
        if not is_objection(r):
            sys.exit(f"review {args.answer} is not an objection (its verdict is '{r.get('verdict')}')")
        if r.get("answered"):
            sys.exit(f"review {args.answer} was answered by {r['answered'].get('by')} on {r['answered'].get('on')}")
        r["answered"] = {"by": who, "on": today(), "note": args.note or sys.exit("say how it was answered with --note"),
                         "digest": S.version(sec)}
        write()
        print(f"objection {args.answer} to §{sid} answered by {who}; it stays on the record with its answer")
        return
    at = S.version(sec)
    if args.at and args.at != at:
        sys.exit(f"§{sid} does not read as it did at version {args.at}: it is now at {at}. Nothing recorded. Examine it "
                 f"again (`memory.py examine {S.id} {sid}`) and review the version you judged.")
    r = {"section": sid, "by": who, "on": today(), "verdict": args.verdict or "read", "note": args.note or "", "digest": at}
    if is_objection(r) and not r["note"]:
        sys.exit("an objection says what is wrong: add --note")
    if args.ret:
        r["return"] = args.ret
    R = current_revision()
    tree = S.subtree(sec)
    cited = {n for x in tree for k, v in x["items"] for n in (v if k in ("lean", "use") else v["grounds"] + v["partial"] if k == "block" else [])}
    lean = {module_path(S.record(n)["module"]) for n in cited if S.record(n).get("module")}
    mine = R.contributions(S.id, [x["id"] for x in tree], who, lean) if R else []
    if mine:                                              # recorded, not refused: the log decides, nobody has to remember
        r["independent"] = False
        r["contributed"] = sorted({f"{e['command']} {e['on']}" for e in mine})
    data["reviews"].append(r)
    write()
    print(f"review of §{sid} by {who} recorded at version {at}" + (f" · {r['verdict']}" if args.verdict else "")
          + (f" · return {args.ret}" if args.ret else ""))
    if mine:
        print(f"recorded as NOT independent: {who} contributed to this passage, or to Lean it states, in revision '{R.name}' "
              f"({', '.join(r['contributed'])})")
    if is_objection(r):
        print(f"the objection stays in the lists and the check until it is answered: "
              f"memory.py review {S.id} {sid} --answer {review_id(r)} --by WHO --note \"…\"")


# ---------------------------------------------------------------- revisions: provisional work, kept apart and recoverable

REVISIONS = os.path.join(HERE, "revisions")
SNAPSHOT = ("subject.json", "account.md", "legacy.json", "reviews.json", "facts.json", "seed.json")
MERGED = ("account.md", "legacy.json", "reviews.json")       # enacted part by part; the other files travel with the Lean
CONTRIBUTIONS = ("add", "amend", "answer", "claim")


def now():
    return time.strftime("%Y-%m-%dT%H:%MZ", time.gmtime())


def revision_names():
    if not os.path.isdir(REVISIONS):
        return []
    return sorted(x for x in os.listdir(REVISIONS) if os.path.exists(os.path.join(REVISIONS, x, "revision.json")))


def lean_files():
    """{path from the repository root: sha256} of every Lean file of the memory."""
    out = {}
    for dp, dn, fn in os.walk(HERE):
        dn[:] = sorted(d for d in dn if not (dp == HERE and d in ("build", "revisions", "subjects", "tools")))
        for f in sorted(fn):
            if f.endswith(".lean"):
                out[os.path.relpath(os.path.join(dp, f), ROOT)] = sha256_file(os.path.join(dp, f))
    return out


class Revision:
    """`revisions/<name>/`: revision.json (why, base, settled, notes), base/ (every subject and the Lean as they were
    at `begin`), log.jsonl (who did what), and after an enactment provisional/ (the text that was not enacted)."""

    def __init__(self, name):
        self.name, self.dir = name, os.path.join(REVISIONS, name)
        self.man = load_json(os.path.join(self.dir, "revision.json")) or sys.exit(
            f"no revision '{name}' in this tree" + (f" (there is: {', '.join(revision_names())})" if revision_names() else ""))
        self._base = None

    def save(self):
        with open(os.path.join(self.dir, "revision.json"), "w", encoding="utf-8") as f:
            json.dump(self.man, f, ensure_ascii=False, indent=1); f.write("\n")

    def base(self):
        """The memory as it was when the revision began."""
        if self._base is None:
            d = os.path.join(self.dir, "base", "subjects")
            self._base = Memory({sid: os.path.join(d, sid) for sid in os.listdir(d)})
        return self._base

    def entries(self):
        p = os.path.join(self.dir, "log.jsonl")
        return [json.loads(l) for l in open(p, encoding="utf-8") if l.strip()] if os.path.exists(p) else []

    def log(self, **entry):
        with open(os.path.join(self.dir, "log.jsonl"), "a", encoding="utf-8") as f:
            f.write(json.dumps(dict({"on": now()}, **entry), ensure_ascii=False) + "\n")

    def contributions(self, subject, unit_ids, who=None, files=()):
        """Logged contributions to these passages of a subject (or to these Lean files), by anyone or by the people
        named in `who`."""
        names = {x.strip().lower() for x in who.split(",")} if who else None
        return [e for e in self.entries() if e.get("command") in CONTRIBUTIONS and (names is None or str(e.get("by") or "").lower() in names)
                and ((e.get("subject") == subject and set(e.get("passages", {})) & set(unit_ids)) or set(e.get("files", [])) & set(files))]


def current_revision():
    """The revision open in this tree, or None."""
    for n in revision_names():
        R = Revision(n)
        if R.man.get("state") == "open":
            return R
    return None


def actor(args):
    """Who is acting: --who NAME, or --by where the command takes a person there."""
    return args.participant or ", ".join(x.strip() for x in args.by) or None


def tracked(S, a, fn):
    """Run an editing command.  While a revision is open, append to its log who did what to which passages."""
    R = current_revision()
    if not R:
        return fn(S, a)
    before, blocks, cards = {s["id"]: S.section_digest(s, own=True) for s in S.sections}, dict(S.blocks), dict(S.legacy.get("cards", {}))
    fn(S, a)
    Memory._cache = None
    T = load(S.id)
    after = {s["id"]: T.section_digest(s, own=True) for s in T.sections}
    e = {"by": (", ".join(x.strip() for x in a.by) if a.command == "review" else a.participant) or None,
         "command": a.command, "subject": S.id, "args": " ".join(sys.argv[3:])[:300]}
    moved = {i: [before.get(i), after.get(i)] for i in list(after) + [i for i in before if i not in after] if before.get(i) != after.get(i)}
    if a.command == "review":
        if a.answer:
            e["answers"] = a.answer
        e["section"], e["version"] = a.rest[0], T.version(T.section(a.rest[0]))
    elif a.command == "dispose":
        if cards.get(a.rest[0]) == T.legacy.get("cards", {}).get(a.rest[0]):
            return
        e["card"] = a.rest[0]
    elif not moved:
        return                                            # nothing was written (a dry run)
    else:
        e["passages"] = moved
        e["blocks"] = sorted(b for b in set(blocks) | set(T.blocks) if blocks.get(b) != T.blocks.get(b))
    R.log(**e)
    if not e["by"]:
        print(f"note: no --who given: recorded in revision '{R.name}' without a contributor")


def units(text):
    """account.md as passages of own text: [(section id, lines)].  `top` is the title and what precedes the first section."""
    lines, spans = section_spans(text)
    return [("top", lines[:spans[0][1] if spans else len(lines)])] + [(sid, lines[a:b]) for sid, a, b in spans]


def passage_table(S):
    """section id -> what that passage is now: its own digest (words, and the meaning of statements in it), heading,
    the version a review names, and a hash of its text as written."""
    chunks = dict(units(S.text))
    return {s["id"]: {"own": S.section_digest(s, own=True), "head": [s["level"], S.title if s["id"] == "top" else s["title"]],
                      "version": S.version(s), "text": _h(["\n".join(chunks.get(s["id"], [])).strip()])} for s in S.sections}


def covered_text(S, ids):
    chunks = dict(units(S.text))
    return _h([i + "\n" + "\n".join(chunks.get(i, [])).strip() for i in ids])[:16]


def card_digest(entry):
    return None if entry is None else _h([json.dumps(entry, sort_keys=True, ensure_ascii=False)])[:16]


def own_record(d):
    return None if d is None or d.get("missing") else (d.get("kind"), d.get("signature"), d.get("body"))


def stated_with(table, n):
    """The declarations whose change alters what `n` says, as `digests` follows them."""
    seen, todo = set(), [n]
    while todo:
        d = table.get(todo.pop()) or {}
        for r in (d.get("srefs", d.get("refs", [])) if d.get("kind") == "theorem" else d.get("refs", [])):
            if r in table and r not in seen:
                seen.add(r); todo.append(r)
    return seen


def commitments(M):
    """Everything the memory M commits to, under a key that survives rewording.  `parts` is what the commitment itself
    says; `under` is what it is stated with or rests on, by name -> digest."""
    out = {}
    for S in M.subjects.values():
        for n, sec in S.homes.items():
            d = S.record(n)
            out["statement " + n] = {"kind": "statement", "subject": S.id, "where": [sec], "id": S.display(n), "name": n,
                                     "text": " ".join(S.display(d.get("signature") or n).split()),
                                     "parts": {"statement": d.get("signature"), "definition": d.get("body")},
                                     "under": {n: M.meaning.get(n, "absent")}}
        for b in S.blocks.values():
            out[f"item {S.id}/{b['id']}"] = {
                "kind": b["kind"], "subject": S.id, "where": [b["section"]], "id": b["id"], "text": " ".join(b["text"].split()),
                "parts": {"kind": b["kind"], "wording": " ".join(b["text"].split()), "cards cited": " ".join(sorted(b["from"])),
                          "grounds": " ".join(sorted(b["grounds"])), "partial answers": " ".join(sorted(b["partial"]))},
                "under": {g: M.meaning.get(g, "absent") for g in b["grounds"] + b["partial"]}}
        for name, (inh, pin) in sorted(S.recovers.items()):
            r = out.setdefault("recovered " + inh, {"kind": "recovered", "subject": S.id, "where": [], "id": inh, "text": "",
                                                    "parts": {"pin": pin, "proved as": ""}, "under": {}})
            r["parts"]["proved as"] = (r["parts"]["proved as"] + " " + name).strip()
            r["text"] = "proved again as " + S.display(r["parts"]["proved as"])
            r["under"][name] = M.meaning.get(name, "absent")
            r["where"] += [S.homes[name]] if name in S.homes else []
        for c, v in S.legacy.get("cards", {}).items():
            carries = v.get("disposition") in ("incorporated", "partly")
            title = S.seed.get("cards", {}).get(c, {}).get("title") or ""
            out[f"card {S.id}/{c}"] = {
                "kind": "card", "subject": S.id, "where": list(v.get("sections", [])), "id": c,
                "text": f"{v.get('disposition')}: {title}",
                "parts": {"disposition": v.get("disposition"), "note": " ".join((v.get("note") or "").split())},
                "under": {"§" + x: S.version(S.section(x)) for x in v.get("sections", []) if carries and S.section(x)}}
        for n, secs in S.uses.items():
            h = M.homes.get(n)
            out[f"use {S.id}/{n}"] = {"kind": "use", "subject": S.id, "where": sorted(secs), "id": S.display(n), "name": n,
                                      "text": "shown from " + (f"{h[0]} §{h[1]}" if h else "nowhere"), "parts": {},
                                      "under": {n: M.meaning.get(n, "absent")}}
    return out


def compare_commitments(B, C, log=()):
    """Would the replacement still answer our earlier questions?  Every commitment of the base B against the memory C:
    kept, reworded (what it says itself changed), moved (it sits in another passage), meaning changed (it reads the
    same; something it is stated with or rests on changed), or gone.  Then what is new."""
    b, c = commitments(B), commitments(C)
    changed = {n for n in set(B.table) | set(C.table) if own_record(B.table.get(n)) != own_record(C.table.get(n))}
    rows, taken = [], set()
    for key, x in b.items():
        y, status, why = c.get(key), [], []
        if y is None and x["kind"] in BLOCK_KINDS:           # the same words under another name are the same item
            alias = next((k for k, z in c.items() if k not in b and k not in taken and z["kind"] in BLOCK_KINDS
                          and z["subject"] == x["subject"] and norm(z["text"]) == norm(x["text"])), None)
            if alias:
                y = c[alias]; taken.add(alias); why.append(f"now named `{y['id']}`")
        if y is None:
            status = ["gone"]
            if x["kind"] == "statement":
                why.append("its declaration is no longer in the Lean" if own_record(C.table.get(x["name"])) is None
                           else "its declaration stands; no passage states it")
            for e in log:
                if x["kind"] in BLOCK_KINDS and e.get("subject") == x["subject"] and x["id"] in e.get("blocks", []):
                    why.append(f"`{e['command']} {e.get('args', '')}` by {e.get('by') or 'an unnamed contributor'} on {e['on']}")
        else:
            diff = [k for k in x["parts"] if x["parts"][k] != y["parts"].get(k)]
            if diff:
                status.append("reworded")
                why.append("; ".join(f"{k}: {x['parts'][k]} → {y['parts'][k]}" if k in ("kind", "disposition") else f"{k} changed"
                                     for k in diff))
            if (x["subject"], x["where"]) != (y["subject"], y["where"]):
                status.append("moved")
                why.append(f"{x['subject']} {', '.join('§' + s for s in x['where']) or '-'} → "
                           f"{y['subject']} {', '.join('§' + s for s in y['where']) or '-'}")
            under = sorted(k for k in x["under"] if k in y["under"] and x["under"][k] != y["under"][k])
            if under and not diff:
                status.append("meaning changed")
                secs = [k for k in under if k.startswith("§")]
                if secs:
                    why.append("the passage that carries it reads differently now: " + ", ".join(secs))
                for k in [k for k in under if not k.startswith("§")]:
                    defs = sorted(B.subjects[x["subject"]].display(n) for n in stated_with(C.table, k) & changed)
                    why.append((f"`{B.subjects[x['subject']].display(k)}` reads" if x["kind"] != "statement" else "it reads")
                               + " the same and means something else" + (": changed under it: " + ", ".join(defs) if defs else ""))
        rows.append({"key": key, "kind": x["kind"], "subject": x["subject"], "where": (y or x)["where"], "id": x["id"],
                     "text": (y or x)["text"], "status": status or ["kept"], "why": why})
    rows += [{"key": k, "kind": y["kind"], "subject": y["subject"], "where": y["where"], "id": y["id"], "text": y["text"],
              "status": ["new"], "why": []} for k, y in c.items() if k not in b and k not in taken]
    return rows, changed


def settlement(r, S):
    """None while a settled record still describes the tree; otherwise what happened after it was settled."""
    if "card" in r:
        cur = S.legacy.get("cards", {}).get(r["card"]) if S else None
        return None if card_digest(cur) == r["entry"] else f"the disposition of card {r['card']} changed after it was settled"
    if r.get("removed"):
        back = [i for i in r["covers"] if S and S.section(i)]
        return f"§{', §'.join(back)} was settled as removed and is in the account again" if back else None
    s = S.section(r["section"]) if S else None
    if not s:
        return f"§{r['section']} was settled at version {r['version']} and is no longer in the account"
    if S.version(s) != r["version"]:
        return (f"§{r['section']} was settled at version {r['version']} and is now at {S.version(s)}: its words, or the "
                f"meaning of a statement in it, changed after it was settled")
    if covered_text(S, r["covers"]) != r["text"]:
        return f"§{r['section']} was edited after it was settled (the same words to the check: a heading, spacing or layout)"
    return None


def revision_report(R):
    """Everything `revision status` shows, as data."""
    B, C, log, man = R.base(), Memory.get(), R.entries(), R.man
    rows, changed = compare_commitments(B, C, log)
    count = {k: 0 for k in ("kept", "reworded", "moved", "meaning changed", "gone", "new")}
    for r in rows:
        count[next(k for k in ("gone", "meaning changed", "reworded", "moved", "kept", "new") if k in r["status"])] += 1
    subjects, objections = {}, []
    for sid, S in C.subjects.items():
        T = B.subjects.get(sid)
        new, old = passage_table(S), passage_table(T) if T else {}
        recs = [r for r in man["settled"] if r["subject"] == sid]

        def settled(match):
            r = next((r for r in recs if match(r)), None)
            return r and {"by": r["by"], "on": r["on"], "as": r.get("section") or r.get("card"), "version": r.get("version"),
                          "conflict": settlement(r, S)}
        passages = []
        for i in list(new) + [i for i in old if i not in new]:
            change = "added" if i not in old else "removed" if i not in new else \
                "changed" if (new[i]["own"], new[i]["head"]) != (old[i]["own"], old[i]["head"]) else None
            st = settled(lambda r: "section" in r and i in r["covers"] and bool(r.get("removed")) == (change == "removed"))
            if not change and not st:
                continue
            es = [e for e in log if e.get("subject") == sid and i in e.get("passages", {}) and e.get("command") in CONTRIBUTIONS]
            last = es[-1]["passages"][i][1] if es else (old.get(i) or {}).get("own")
            passages.append({"section": i, "title": (new.get(i) or old.get(i))["head"][1], "change": change or "unchanged",
                             "base": (old.get(i) or {}).get("version"), "now": (new.get(i) or {}).get("version"),
                             "contributors": sorted({str(e.get("by") or "unnamed") for e in es}),
                             "unrecorded": bool(change) and (new.get(i) or {}).get("own") != last, "settled": st,
                             "same_text": (new.get(i) or {}).get("text") == (old.get(i) or {}).get("text")})
        bl, cl = (T.legacy.get("cards", {}) if T else {}), S.legacy.get("cards", {})
        cards = [{"card": c, "change": "added" if c not in bl else "removed" if c not in cl else "changed",
                  "base": (bl.get(c) or {}).get("disposition"), "now": (cl.get(c) or {}).get("disposition"),
                  "contributors": sorted({str(e.get("by") or "unnamed") for e in log if e.get("subject") == sid and e.get("card") == c}),
                  "settled": settled(lambda r: r.get("card") == c)}
                 for c in sorted(set(bl) | set(cl)) if bl.get(c) != cl.get(c)]
        ok = S.check()
        states = S.review_state()
        was = {r["id"]: r["state"] for r in T.review_state()} if T else {}
        objections += [dict(r, subject=sid) for r in states if r["objection"]]
        common = [i for i in old if i in new]
        differs = lambda f: T is not None and (open(os.path.join(S.dir, f), "rb").read() if os.path.exists(os.path.join(S.dir, f)) else None) != \
            (open(os.path.join(T.dir, f), "rb").read() if os.path.exists(os.path.join(T.dir, f)) else None)
        subjects[sid] = {
            "in_remit": sid in man["subjects"], "new_subject": T is None, "passages": passages, "cards": cards,
            "carried": [f for f in ("subject.json", "seed.json", "facts.json") if differs(f)]
                       + (["legacy.json (inherited declarations)"] if T and S.legacy.get("declarations") != T.legacy.get("declarations") else []),
            "reordered": [i for i in new if i in old] != common,
            "stale_facts": [f"{p} ({what})" for p, what in S.stale()], "errors": list(S.errors), "warnings": len(S.warnings), "ok": ok,
            "reviews": {"current": sum(r["state"] == "current" for r in states),
                        "outrun": sum(r["state"] != "current" for r in states),
                        "outrun_here": [{"section": r["section"], "by": r["by"], "id": r["id"]} for r in states
                                        if was.get(r["id"]) == "current" and r["state"] != "current"],
                        "recorded_here": [{k: r.get(k) for k in ("id", "section", "by", "on", "verdict", "state", "independent",
                                                                  "return", "objection", "note")}
                                          for r in states if r["id"] not in was]}}
    base_lean, cur_lean = man.get("lean", {}), lean_files()
    signed = {}
    for e in log:
        for f in e.get("files", []):
            signed.setdefault(f, set()).add(str(e.get("by") or "unnamed"))
    known = {module_path(m) for S in C.subjects.values() for m in S.modules} | {p for S in C.subjects.values() for p in S.facts.get("sources", {})}
    lean = [{"path": p, "change": "new" if p not in base_lean else "removed" if p not in cur_lean else "changed",
             "contributors": sorted(signed.get(p, ())), "in_a_subject": p in known}
            for p in sorted(set(base_lean) | set(cur_lean)) if base_lean.get(p) != cur_lean.get(p)]
    reach = []                                             # passages of one subject reached by another subject's changed Lean
    for T in C.subjects.values():
        owner = lambda n: (C.owner(C.table[n]) if n in C.table else None) or (B.owner(B.table[n]) if n in B.table else None)
        foreign = {n for n in changed if getattr(owner(n), "id", T.id) != T.id}
        x = impact_in(T, foreign | C.dependents(foreign)) if foreign else {"sections": {}, "blocks": []}
        reach += [{"subject": T.id, "section": sec, "what": passage_line(T, sec, v)} for sec, v in x["sections"].items()]
        reach += [{"subject": T.id, "section": b["section"], "what": f"§{b['section']} [{b['kind']} {b['id']}] cites them"} for b in x["blocks"]]
    return {"revision": dict({k: man.get(k) for k in ("name", "state", "commission", "question", "opened", "base", "subjects", "enacted")},
                             interrupted_enactment=man.get("state") == "open" and os.path.isdir(os.path.join(REVISIONS, man["name"], "provisional"))),
            "summary": count, "commitments": rows, "subjects": subjects, "lean": lean, "changed_declarations": sorted(changed),
            "reach": reach, "objections": [{k: r.get(k) for k in ("subject", "section", "id", "by", "on", "state", "note")} for r in objections],
            "settled": [dict(r, conflict=settlement(r, C.subjects.get(r["subject"]))) for r in man["settled"]],
            "notes": man.get("notes", []), "log_entries": len(log)}


def row_text(r, full=True):
    """One commitment: where it is and what it is; under it what it says (with `full`, or when nothing else explains
    the row) and why it has this status."""
    kind = {"statement": "statement", "recovered": "inherited statement", "card": "card", "use": "shown here"}.get(r["kind"], r["kind"])
    where = f"{r['subject']} " + (", ".join("§" + s for s in r["where"]) or "(no passage)")
    text = r["text"] if len(r["text"]) <= 110 else r["text"][:109] + "…"
    return (f"  {', '.join(r['status']):<16} {where} · {kind} `{r['id']}`"
            + "".join(f"\n{'':19}{w}" for w in ([text] if full or not r["why"] else []) + r["why"]))


def print_rows(rows, full=False):
    """Commitments that are not simply kept, the gravest first.  Unless `full`, the cards whose only change is that a
    passage carrying them reads differently are named on one line per subject."""
    grave = lambda r: next(k for k in ("gone", "meaning changed", "reworded", "moved", "kept", "new") if k in r["status"])
    carried = lambda r: r["kind"] == "card" and r["status"] == ["meaning changed"] and not full
    for status in ("gone", "meaning changed", "reworded", "moved", "new"):
        for r in rows:
            if grave(r) == status and not carried(r):
                print(row_text(r, full))
    for sid in sorted({r["subject"] for r in rows if carried(r)}):
        ids = [r["id"] for r in rows if carried(r) and r["subject"] == sid]
        print(f"  meaning changed  {sid} · {len(ids)} card(s) incorporated in a passage that reads differently now: {', '.join(ids)}")


def print_report(rep, only_commitments=False):
    v, n = rep["revision"], rep["summary"]
    opened, base = v.get("opened") or {}, v.get("base") or {}
    print(f"Revision '{v['name']}' · {str(v['state']).upper()} · commission {v.get('commission') or '-'} · opened {opened.get('on')} by "
          f"{opened.get('by')} · base {str(base.get('commit'))[:12] if base.get('commit') else 'commit not recorded'}"
          + (" (with uncommitted changes)" if base.get("dirty") else ""))
    print(f"Question: {v.get('question')}")
    others = [s for s in rep["subjects"] if s not in v["subjects"]]
    print(f"Subjects under revision: {', '.join(v['subjects'])}" + (f"   (the base also holds: {', '.join(others)})" if others else ""))
    if v["state"] == "enacted":
        e = v.get("enacted") or {}
        print(f"\nENACTED {e.get('on')} by {e.get('by')}: the tree is the base with the settled portions. What was not enacted "
              f"is in revisions/{v['name']}/provisional/.\nNext: publish the complete tree, then run `revision close {v['name']}` in a Git checkout of that commit, or "
              f"`revision reopen {v['name']} --by WHO` to bring the provisional text back.")
    if v.get("interrupted_enactment"):
        print(f"\nENACTMENT INTERRUPTED: an enactment of this revision stopped part-way. The tree holds part of the enacted "
              f"state, and everything below describes that mixture, not the revision: a passage that was not settled may "
              f"already read as at the base and is then not listed. The text from before the enactment is in "
              f"revisions/{v['name']}/provisional/.\nNext: `memory.py revision reopen {v['name']} --by WHO` brings it back; "
              f"then read this status again and enact.")
    print(f"\nEARLIER COMMITMENTS, base → now:  {n['kept']} kept · {n['reworded']} reworded · {n['moved']} moved · "
          f"{n['meaning changed']} meaning changed · {n['gone']} gone   |   {n['new']} new")
    print_rows(rep["commitments"], only_commitments)
    if only_commitments:
        kept = {}
        for r in rep["commitments"]:
            if r["status"] == ["kept"]:
                kept.setdefault(r["subject"], {}).setdefault(r["kind"], []).append(r["id"])
        print("\nKept as they were:" + ("" if kept else " none"))
        for s, kinds in sorted(kept.items()):
            print(f"  {s}: " + ", ".join(f"{len(v)} {k}" for k, v in sorted(kinds.items())))
        print("(reworded: what it says itself changed · moved: it sits in another passage · meaning changed: it reads the "
              "same and something it is stated with or rests on changed · every row with its key: --json)")
        return
    print("\nPASSAGES")
    quiet = True
    for sid, s in rep["subjects"].items():
        if not (s["passages"] or s["cards"] or s["reordered"] or s["new_subject"]):
            continue
        quiet = False
        print(f"  {sid}" + ("" if s["in_remit"] else "   ** outside the subjects this revision was opened for **")
              + ("   (new in this revision)" if s["new_subject"] else ""))
        for p in s["passages"]:
            who = ", ".join(p["contributors"]) + (" + a change outside the log" if p["unrecorded"] and p["contributors"] else "") \
                if p["contributors"] else "no recorded contributor" if p["unrecorded"] else "-"
            st = p["settled"]
            mark = "not settled" if not st else f"CONFLICT ({st['conflict']})" if st["conflict"] else f"settled by {st['by']} {st['on']}"
            ver = f"{p['base'] or '-'} → {p['now'] or '-'}"
            if v["state"] == "enacted":
                mark = (f"enacted as settled by {st['by']}" if st and not st["conflict"] else "CHANGED AFTER THE ENACTMENT" if st or not p["same_text"]
                        else "its base text; a statement in it means something else now")
                print(f"    {p['change']:<9} §{p['section']}  [{ver}]  {mark}")
                continue
            print(f"    {p['change']:<9} §{p['section']}  [{ver}]  who: {who}  ·  {mark}")
        for c in s["cards"]:
            st = c["settled"]
            mark = "not settled" if not st else f"CONFLICT ({st['conflict']})" if st["conflict"] else f"settled by {st['by']} {st['on']}"
            print(f"    card      {c['card']}  [{c['base'] or '-'} → {c['now'] or '-'}]  who: {', '.join(c['contributors']) or 'no recorded contributor'}  ·  {mark}")
        if s["reordered"]:
            print("    the order of its sections changed (a settled passage is enacted where the revision has it)")
    if quiet:
        print("  nothing changed")
    print("\nLEAN AND FACTS")
    for f in rep["lean"]:
        print(f"  {f['change']:<8} {f['path']}  who: {', '.join(f['contributors']) or 'no recorded contributor'}"
              + ("" if f["in_a_subject"] or f["change"] == "removed" else "  (not a module of any subject, nor imported by one, in facts.json)"))
    if not rep["lean"]:
        print("  no Lean file changed")
    for sid, s in rep["subjects"].items():
        if s["carried"]:
            print(f"  {sid}: {', '.join(s['carried'])} differ(s) from the base (carried whole by an enactment, with the Lean)")
        for x in s["stale_facts"]:
            print(f"  STALE facts for {sid}: {x} since facts.json was generated; run `memory.py facts {sid}` before trusting the "
                  f"statement comparisons above")
    print("\nCHECK")
    for sid, s in rep["subjects"].items():
        print(f"  {sid}: {'ok' if s['ok'] else 'FAILED'}, {len(s['errors'])} errors, {s['warnings']} warnings")
        for e in s["errors"]:
            print(f"    ERROR: {e}")
    print("\nREVIEWS")
    for sid, s in rep["subjects"].items():
        r = s["reviews"]
        print(f"  {sid}: {r['current']} current, {r['outrun']} examined an earlier version"
              + (" (current at the base and outrun in this revision: §" + ", §".join(x["section"] for x in r["outrun_here"]) + ")"
                 if r["outrun_here"] else ""))
        for x in r["recorded_here"]:
            print(f"    §{x['section']} · {x['by']} · {x['on']} · {x['verdict']} · {x['state']}"
                  + (" · NOT independent" if x["independent"] is False else "") + (f" · return {x['return']}" if x["return"] else ""))
    for o in rep["objections"]:
        print(f"  UNANSWERED OBJECTION {o['id']} · {o['subject']} §{o['section']} · {o['by']} · {o['on']} · its passage is {o['state']}\n"
              f"    {' '.join((o['note'] or '').split())[:300]}")
    if rep["reach"]:
        print("\nREACH INTO OTHER SUBJECTS (passages that state, show or mention what another subject's changed Lean touches)")
        for x in rep["reach"]:
            print(f"  {x['subject']} {x['what']}")
    bad = [r for r in rep["settled"] if r["conflict"]]
    left = [f"{sid} §{p['section']}" for sid, s in rep["subjects"].items() for p in s["passages"] if p["change"] != "unchanged" and not p["settled"]]
    left += [f"{sid} card {c['card']}" for sid, s in rep["subjects"].items() for c in s["cards"] if not c["settled"]]
    print(f"\nSETTLED: {len(rep['settled'])} record(s)" + (f", {len(bad)} in conflict" if bad else ""))
    for r in rep["settled"]:
        what = f"card {r['card']}" if "card" in r else f"§{r['section']}" + (" (removed)" if r.get("removed") else f" at {r['version']}")
        print(f"  {r['subject']} {what} · {r['by']} · {r['on']}" + (f"\n    CONFLICT: {r['conflict']}" if r["conflict"] else ""))
    if left and v["state"] == "open":
        print(f"NOT SETTLED (an enactment would return these to the base): {', '.join(left)}")
    live = [(k, x) for k, x in enumerate(rep["notes"], 1) if not x.get("done")]
    print(f"\nNOTES OF UNFINISHED WORK: {len(live)}" + (f" ({len(rep['notes']) - len(live)} done)" if len(live) != len(rep["notes"]) else ""))
    for k, x in live:
        where = f" · {x['subject']} §{x['section']}" if x.get("section") else ""
        print(f"  {k}. {x['text']}   [{x.get('by') or 'unnamed'} · {x['on']}{where}]")
    print(f"\n{rep['log_entries']} logged action(s) in revisions/{v['name']}/log.jsonl.  A passage in full, at its version: "
          f"`memory.py examine SUBJECT SECTION`.")


def revision_begin(name, a):
    re.fullmatch(r"[a-z0-9][a-z0-9._-]{0,60}", name or "") or sys.exit("begin: a revision name is lowercase letters, digits, '.', '_' and '-'")
    if revision_names():
        sys.exit(f"this tree already carries the revision '{revision_names()[0]}': one at a time (`memory.py revision status`)")
    ids = subject_ids()
    remit = flat(a.subjects) or sys.exit("begin: name the subjects under revision with --subjects a,b")
    for s in remit:
        s in ids or sys.exit(f"no subject '{s}' (there are: {', '.join(ids)})")
    a.question or sys.exit("begin: say what is being asked with --question")
    who = actor(a) or sys.exit("begin: say who opens it with --who")
    commit, dirty = a.base, None
    if not commit:                                         # a Lab workspace has no Git: pass --base there
        try:
            p = subprocess.run(["git", "-C", ROOT, "rev-parse", "HEAD"], capture_output=True, text=True)
            if p.returncode == 0:
                commit = p.stdout.strip()
                dirty = bool(subprocess.run(["git", "-C", ROOT, "status", "--porcelain", "--", HERE], capture_output=True, text=True).stdout.strip())
        except OSError:
            pass
    d = os.path.join(REVISIONS, name)
    for sid in ids:
        os.makedirs(os.path.join(d, "base", "subjects", sid))
        for f in SNAPSHOT:
            if os.path.exists(os.path.join(sdir(sid), f)):
                copy_text(os.path.join(sdir(sid), f), os.path.join(d, "base", "subjects", sid, f))
    lean = lean_files()
    for p in lean:
        os.makedirs(os.path.dirname(os.path.join(d, "base", "lean", p)), exist_ok=True)
        copy_text(os.path.join(ROOT, p), os.path.join(d, "base", "lean", p))
    release = (load_json(os.path.join(ROOT, "VERSIONS.json"), {}).get("cascade") or {}).get("active_release")
    man = {"format": "MEMORY-REVISION-1", "name": name, "state": "open", "commission": a.commission, "question": a.question,
           "opened": {"by": who, "on": now()}, "base": {"commit": commit, "dirty": dirty, "release": release},
           "subjects": remit, "lean": lean, "settled": [], "notes": []}
    with open(os.path.join(d, "revision.json"), "w", encoding="utf-8") as f:
        json.dump(man, f, ensure_ascii=False, indent=1); f.write("\n")
    Revision(name).log(by=who, command="begin")
    print(f"revision '{name}' opened on {', '.join(remit)}: the base ({len(ids)} subjects, {len(lean)} Lean files"
          + (f", commit {commit[:12]}" if commit else ", commit not recorded: pass --base COMMIT if you know it")
          + f") is kept in {os.path.relpath(d, ROOT)}/base/." + ("\nwarning: the base includes uncommitted changes under CascadeMemory." if dirty else ""))
    print(f"Edit the account, the Lean and the dispositions as usual. `memory.py revision status {name}` says where the work stands.")


def revision_note(R, a):
    notes = R.man.setdefault("notes", [])
    if a.done:
        0 < a.done <= len(notes) or sys.exit(f"there are {len(notes)} notes")
        notes[a.done - 1]["done"] = {"by": actor(a), "on": now()}
        R.save()
        return print(f"note {a.done} marked done; it stays in the record")
    text = " ".join(a.rest[1:]).strip() or sys.exit("note: give the text")
    x = {"text": text, "by": actor(a), "on": now()}
    if a.section:
        sub, _, sec = a.section.rpartition(":")
        cands = [s for s in ([sub] if sub else R.man["subjects"]) if s in subject_ids() and load(s).section(sec)]
        len(cands) == 1 or sys.exit(f"--section {a.section}: " + ("no such section in the revision's subjects" if not cands else
                                                               "say which subject, as SUBJECT:SECTION (" + ", ".join(cands) + ")"))
        x["subject"], x["section"] = cands[0], sec
    notes.append(x)
    R.save()
    print(f"note {len(notes)} recorded; `revision status` shows it until `revision note {R.name} --done {len(notes)}`")


def revision_claim(R, a):
    """Sign a direct edit: say who changed these passages (or Lean files) by hand, so the log knows."""
    who = actor(a) or sys.exit("claim: say who made the edit with --who")
    files = flat(a.file)
    for f in files:
        os.path.exists(os.path.join(ROOT, f)) or f in R.man.get("lean", {}) or sys.exit(f"--file {f}: no such file (give the path from the repository root)")
    e = {"by": who, "command": "claim", "note": a.note or ""}
    if len(a.rest) > 1:
        S, T = load(a.rest[1]), R.base().subjects.get(a.rest[1])
        new, old, e["subject"], e["passages"] = passage_table(S), passage_table(T) if T else {}, S.id, {}
        for sec in a.rest[2:] or sys.exit("claim: name the sections"):
            sec in new or sec in old or sys.exit(f"no section '{sec}' in {S.id}, now or at the base")
            for i in ([x["id"] for x in S.subtree(S.section(sec))] if sec in new else [sec]):
                prev = [x["passages"][i][1] for x in R.contributions(S.id, [i])]
                was, cur = prev[-1] if prev else (old.get(i) or {}).get("own"), (new.get(i) or {}).get("own")
                if was != cur:
                    e["passages"][i] = [was, cur]
        if not e["passages"] and not files:
            sys.exit("nothing in those passages differs from what the log already accounts for")
    elif not files:
        sys.exit("claim: name SUBJECT SECTION..., or --file PATH")
    if files:
        e["files"] = files
    R.log(**e)
    print(f"recorded: {who} edited " + ", ".join(["§" + i for i in e.get("passages", {})] + files))


def revision_settle(R, a):
    """Record which passages (at which version), removals and card dispositions the lead holds settled."""
    R.man["state"] == "open" or sys.exit(f"revision '{R.name}' is {R.man['state']}")
    who = actor(a) or sys.exit("settle: say who settles it with --by")
    S = load(a.rest[1] if len(a.rest) > 1 else sys.exit("settle: name the subject"))
    T = R.base().subjects.get(S.id)
    secs, cards, recs = list(a.rest[2:]), flat(a.card), R.man["settled"]
    if a.all:                                              # everything that differs from the base, as it stands
        rep = revision_report(R)["subjects"][S.id]
        secs += [p["section"] for p in rep["passages"] if p["change"] != "unchanged"]
        cards += [c["card"] for c in rep["cards"]]
        S = load(S.id)
    secs or cards or sys.exit("settle: name sections, --card IDs, or --all")
    if a.at and len(secs) != 1:
        sys.exit("--at names the version of one section")
    for sec in secs:
        recs[:] = [r for r in recs if not (r["subject"] == S.id and r.get("section") == sec)]
        s, t = S.section(sec), T and T.section(sec)
        if a.withdraw:
            print(f"§{sec}: no longer settled"); continue
        if s:
            if a.at and a.at != S.version(s):
                sys.exit(f"§{sec} is at version {S.version(s)}, not {a.at}: settle the version that was judged")
            covers = [x["id"] for x in S.subtree(s)]
            recs.append({"subject": S.id, "section": sec, "version": S.version(s), "covers": covers, "text": covered_text(S, covers),
                         "by": who, "on": now()})
            print(f"§{sec} settled at version {S.version(s)}" + (f" with §{', §'.join(covers[1:])}" if covers[1:] else ""))
        elif t:
            covers = [x["id"] for x in T.subtree(t) if not S.section(x["id"])]
            recs.append({"subject": S.id, "section": sec, "removed": True, "covers": covers, "by": who, "on": now()})
            print(f"the removal of §{', §'.join(covers)} is settled")
        else:
            sys.exit(f"no section '{sec}' in {S.id}, now or at the base")
    for c in cards:
        recs[:] = [r for r in recs if not (r["subject"] == S.id and r.get("card") == c)]
        cur, was = S.legacy.get("cards", {}).get(c), (T.legacy.get("cards", {}) if T else {}).get(c)
        if a.withdraw:
            print(f"card {c}: no longer settled"); continue
        cur or was or sys.exit(f"no card '{c}' in {S.id}'s legacy.json, now or at the base")
        recs.append({"subject": S.id, "card": c, "entry": card_digest(cur), "by": who, "on": now()})
        print(f"card {c} settled as " + (f"{cur.get('disposition')} → §{', §'.join(cur.get('sections', [])) or '-'}" if cur else "removed"))
    R.save()
    R.log(by=who, command="settle", subject=S.id, args=" ".join(sys.argv[3:])[:300])


def merge_account(base, cur, settled, removed):
    """Base + exactly the settled passages.  A settled passage reads and sits as in the revision; every other passage
    reads and sits as in the base; a passage new in the revision and not settled is left out."""
    bu, cu = units(base), units(cur)
    b, c = dict(bu), dict(cu)
    same = lambda i: "\n".join(b[i]).strip() == "\n".join(c[i]).strip()
    keep, info = {}, {"applied": [], "returned": [], "dropped": [], "restored": [], "base_text": []}
    for i, lines in cu:
        if i in settled:
            keep[i] = lines
            if i not in b or not same(i):
                info["applied"].append(i)
        elif i in b:
            keep[i] = b[i]
            info["base_text"].append(i)
            if not same(i):
                info["returned"].append(i)
        else:
            info["dropped"].append(i)
    for i, lines in bu:
        if i not in c and i in removed:
            info["applied"].append(i + " (removed)")
        elif i not in c:
            keep[i] = lines
            info["restored"].append(i); info["base_text"].append(i)
    order = [i for i, _ in bu if i in keep and i not in settled]
    here = [i for i, _ in cu if i in keep]
    for k, i in enumerate(here):
        if i in settled:
            order.insert(order.index(here[k - 1]) + 1 if k else 0, i)
    if order == [i for i, _ in cu] and all(keep[i] is c[i] for i in order):
        return cur, info
    if order == [i for i, _ in bu] and all(keep[i] is b[i] for i in order):
        return base, info
    out = []
    for i in order:
        chunk = list(keep[i])
        while chunk and not chunk[-1].strip():
            chunk.pop()
        out += chunk + [""]
    return "\n".join(out), info


def stage(R, accept):
    """Write the state base + exactly the settled portions under the revision directory, and say what stands in the
    way of making it the tree: a settled part that changed since, a statement whose meaning changed under a passage
    that was not settled, or a failing check."""
    live, B = Memory.get(), R.base()
    sd = os.path.join(R.dir, "staged")
    shutil.rmtree(sd, ignore_errors=True)
    plan = {"conflicts": [], "meaning": [], "applied": [], "returned": [], "left": [], "errors": [], "objections": [], "notes": []}
    dirs, base_text, settled_units = {}, {}, {}
    for sid, S in live.subjects.items():
        d = dirs[sid] = os.path.join(sd, "subjects", sid)
        os.makedirs(d)
        for f in SNAPSHOT:
            if os.path.exists(os.path.join(S.dir, f)):
                copy_text(os.path.join(S.dir, f), os.path.join(d, f))
        T = B.subjects.get(sid)
        if T is None:
            plan["notes"].append(f"{sid} is new in this revision and has no base to return to: carried whole")
            continue
        recs = [r for r in R.man["settled"] if r["subject"] == sid]
        plan["conflicts"] += [f"{sid}: {x}" for x in (settlement(r, S) for r in recs) if x]
        settled = {i for r in recs if "section" in r and not r.get("removed") for i in r["covers"]}
        removed = {i for r in recs if r.get("removed") for i in r["covers"]}
        text, info = merge_account(T.text, S.text, settled, removed)
        with open(os.path.join(d, "account.md"), "w", encoding="utf-8") as f:
            f.write(text)
        base_text[sid], settled_units[sid] = info["base_text"], settled
        plan["applied"] += [f"{sid} §{i}" for i in info["applied"]]
        plan["returned"] += [f"{sid} §{i}" for i in info["returned"]] + [f"{sid} §{i} (new, left out)" for i in info["dropped"]] \
            + [f"{sid} §{i} (removed in the revision, restored)" for i in info["restored"]]
        bl, cl = T.legacy.get("cards", {}), S.legacy.get("cards", {})
        cards = dict(bl)
        for r in recs:
            if "card" in r:
                if r["card"] in cl:
                    cards[r["card"]] = cl[r["card"]]
                else:
                    cards.pop(r["card"], None)
                if bl.get(r["card"]) != cl.get(r["card"]):
                    plan["applied"].append(f"{sid} card {r['card']}")
        plan["returned"] += [f"{sid} card {c}" for c in sorted(set(bl) | set(cl)) if bl.get(c) != cl.get(c) and cards.get(c) != cl.get(c)]
        out = dict(S.legacy, cards=cards)                  # the record of inherited declarations travels with the Lean
        if out == T.legacy:
            copy_text(os.path.join(T.dir, "legacy.json"), os.path.join(d, "legacy.json"))
        elif out != S.legacy:
            with open(os.path.join(d, "legacy.json"), "w", encoding="utf-8") as f:
                json.dump(out, f, ensure_ascii=False, indent=1); f.write("\n")
    M = Memory(dirs)
    for sid, S in M.subjects.items():
        T = B.subjects.get(sid)
        if T is None:
            continue
        # a review recorded in the revision goes with the passage it examined: kept when that passage is enacted, or
        # when the enacted passage reads exactly as the review saw it
        had = {review_id(r) for r in T.reviews}
        keep = [r for r in S.reviews if review_id(r) in had or r.get("section") in settled_units[sid]
                or (S.section(r.get("section")) and S.version(S.section(r["section"])) == r.get("digest"))]
        plan["left"] += [f"{sid} §{r.get('section')} by {r.get('by')}" + (" (an objection)" if is_objection(r) else "")
                         for r in S.reviews if r not in keep]
        if keep == T.reviews and os.path.exists(os.path.join(T.dir, "reviews.json")):
            copy_text(os.path.join(T.dir, "reviews.json"), os.path.join(S.dir, "reviews.json"))
        elif keep != S.reviews:
            with open(os.path.join(S.dir, "reviews.json"), "w", encoding="utf-8") as f:
                json.dump({"reviews": keep}, f, ensure_ascii=False, indent=1); f.write("\n")
        S.reviews = keep
        for i in base_text[sid]:                           # base words over the revision's Lean: do they still say the same?
            s, t = S.section(i), T.section(i)
            if s and t and S.section_digest(s, own=True) != T.section_digest(t, own=True):
                names = {n for k, v in s["items"] if k in ("lean", "use") for n in v}
                names |= {g for k, v in s["items"] if k == "block" for g in v["grounds"] + v["partial"]}
                names |= {n for n, secs in S.mentions.items() if i in secs}
                moved = sorted(S.display(n) for n in names if M.meaning.get(n, "absent") != B.meaning.get(n, "absent"))
                plan["meaning"].append({
                    "subject": sid, "section": i,
                    "what": f"{sid} §{i} was not settled and returns to its base text, but " + (", ".join(moved) or "a name in it")
                            + " no longer means what it meant at the base (the Lean is carried whole)",
                    "advice": "Settle the passage as revised, restore the Lean, or accept the base text under the new meaning"})
        S.check()
        plan["errors"] += [f"{sid}: {e}" for e in S.errors]
        plan["objections"] += [f"{sid} §{r['section']} · {r['by']} · {r['on']} · review {r['id']}: {' '.join((r.get('note') or '').split())[:200]}"
                               for r in S.review_state() if r["objection"] and r["section"] in settled_units[sid]]
    plan["commitments"] = [r for r in compare_commitments(B, M)[0] if r["status"] != ["kept"]]
    here = {r["key"]: r["status"] for r in compare_commitments(B, live)[0]}
    for r in plan["commitments"]:                          # in the revision, and in neither place once only part is enacted
        if r["status"] == ["gone"] and here.get(r["key"]) != ["gone"]:
            plan["meaning"].append({
                "subject": r["subject"], "section": (r["where"] or ["-"])[0],
                "what": f"{r['subject']} `{r['id']}` ({r['kind']}) is in the revision and would be lost by this enactment: it left "
                        f"§{(r['where'] or ['-'])[0]}, which is settled, for a passage that is not",
                "advice": "Settle the passage it moved to as well, or accept losing it"})
    for x in plan["meaning"]:
        x["accepted"] = "all" in accept or f"{x['subject']}:{x['section']}" in accept
    plan["blocked"] = bool(plan["conflicts"] or plan["errors"] or any(not x["accepted"] for x in plan["meaning"]))
    return plan


def interrupted(R):
    """An enactment that stopped part-way: the revision is still open and the text from before it is in provisional/."""
    return R.man.get("state") == "open" and os.path.isdir(os.path.join(R.dir, "provisional"))


def revision_enact(R, a):
    R.man["state"] == "open" or sys.exit(f"revision '{R.name}' is {R.man['state']}")
    who = actor(a) or sys.exit("enact: say who enacts it with --by")
    if interrupted(R):                                     # enacting again would take the half-enacted tree for the revision
        sys.exit(f"an earlier enactment of '{R.name}' stopped part-way: the tree holds part of the enacted state, and the text "
                 f"from before it is in {os.path.relpath(R.dir, ROOT)}/provisional/. Nothing was changed now. Bring that text "
                 f"back with `memory.py revision reopen {R.name} --by WHO`, then enact.")
    plan = stage(R, set(flat(a.accept)))
    print(f"Enacting revision '{R.name}': the base with exactly the settled portions" + (" (dry run)" if a.dry_run else ""))
    if plan["objections"]:
        print("\nUNANSWERED OBJECTIONS ON SETTLED PASSAGES (they stay on the record; enacting over them is the lead's decision):")
        for o in plan["objections"]:
            print("  " + o)
    for title, key in (("Applied", "applied"), ("Returned to the base (the provisional text stays in the revision)", "returned"),
                       ("Reviews of text that is not enacted, left with the provisional copy", "left")):
        print(f"\n{title}: " + (", ".join(plan[key]) or "nothing"))
    for x in plan["notes"]:
        print("note:", x)
    print("\nWhat the enacted state does to the earlier commitments:" + ("" if plan["commitments"] else " every one is kept, nothing is new"))
    print_rows(plan["commitments"])
    for x in plan["conflicts"]:
        print("\nCONFLICT (changed after it was settled; settle the version you mean again):", x)
    for x in plan["meaning"]:
        print("\n" + ("accepted: " if x["accepted"] else "CONFLICT FOR JUDGMENT: ") + x["what"]
              + ("" if x["accepted"] else f".\n  {x['advice']} with --accept {x['subject']}:{x['section']}"))
    for e in plan["errors"]:
        print("\nCHECK FAILS on the enacted state:", e)
    staged = os.path.relpath(os.path.join(R.dir, "staged"), ROOT)
    unfinished = sum(1 for x in R.man.get("notes", []) if not x.get("done"))
    if unfinished:
        print(f"\n{unfinished} note(s) of unfinished work remain in the revision (`memory.py revision status {R.name}`).")
    if plan["blocked"]:
        print(f"\nNot enacted: the tree is unchanged. The state that was tried is in {staged}/.")
        sys.exit(1)
    if a.dry_run:
        return print(f"\nDry run: nothing stands in the way. The enacted state is in {staged}/; the tree is unchanged.")
    # The text from before the enactment is kept whole before the tree is touched, and appears under its name only
    # when it is complete. If writing the tree then stops part-way, the revision is still open with provisional/
    # beside it: status says so, a second enactment is refused, and `reopen` brings the text back.
    subjects = Memory.get().subjects
    tmp = os.path.join(R.dir, "provisional.tmp")
    shutil.rmtree(tmp, ignore_errors=True)
    for sid, S in subjects.items():
        os.makedirs(os.path.join(tmp, "subjects", sid))
        for f in MERGED:
            if os.path.exists(os.path.join(S.dir, f)):
                copy_text(os.path.join(S.dir, f), os.path.join(tmp, "subjects", sid, f))
    os.rename(tmp, os.path.join(R.dir, "provisional"))
    for sid, S in subjects.items():
        for f in MERGED:
            if os.path.exists(os.path.join(R.dir, "staged", "subjects", sid, f)):
                copy_text(os.path.join(R.dir, "staged", "subjects", sid, f), os.path.join(S.dir, f))
    shutil.rmtree(os.path.join(R.dir, "staged"))
    R.man["state"] = "enacted"
    R.man["enacted"] = {"by": who, "on": now(), "applied": plan["applied"], "returned": plan["returned"], "reviews_left": plan["left"],
                        "accepted": [x["what"] for x in plan["meaning"]], "objections": plan["objections"],
                        "files": {f"{S.id}/{f}": sha256_file(os.path.join(S.dir, f)) for S in Memory.get().subjects.values()
                                  for f in MERGED[:2] if os.path.exists(os.path.join(S.dir, f))}}
    R.save()
    R.log(by=who, command="enact")
    Memory._cache = None
    subjects = list(Memory.get().subjects.values())
    with contextlib.redirect_stdout(io.StringIO()):
        ok = all([cmd_build(S) for S in subjects])
        if ok:
            write_shared(subjects)
    print(f"\nEnacted. check: {'ok' if ok else 'FAILED (run `memory.py check all`)'}; the views are rebuilt. What was not enacted is in "
          f"{os.path.relpath(R.dir, ROOT)}/provisional/.\nNext: where Lean changed, `memory.py verify all`; publish the workspace so the "
          f"provisional text stays in its history; then in a Git checkout of the published commit run `memory.py revision close {R.name}` before this tree goes to main.")
    sys.exit(0 if ok else 1)


def revision_reopen(R, a):
    """Bring the provisional text back: after an enactment, or after one that stopped part-way."""
    broken = interrupted(R)
    broken or R.man["state"] == "enacted" or sys.exit(f"revision '{R.name}' is {R.man['state']}: there is nothing to bring back")
    who = actor(a) or sys.exit("reopen: say who reopens it with --by")
    prov = os.path.join(R.dir, "provisional", "subjects")
    if broken:
        # No record says what the stopped enactment wrote. A file it reached reads as the staged state; one it did
        # not reach reads as the provisional copy. Anything else was edited since, and would be overwritten.
        def same(x, y):
            return os.path.exists(x) and os.path.exists(y) and sha256_file(x) == sha256_file(y)
        staged = os.path.join(R.dir, "staged", "subjects")
        late = [f"{sid}/{f}" for sid in sorted(os.listdir(prov)) for f in MERGED[:2]
                if os.path.exists(os.path.join(prov, sid, f)) and os.path.isdir(staged)
                and not same(os.path.join(sdir(sid), f), os.path.join(prov, sid, f))
                and not same(os.path.join(sdir(sid), f), os.path.join(staged, sid, f))]
    else:
        late = [k for k, h in R.man["enacted"].get("files", {}).items() if sha256_file(os.path.join(HERE, "subjects", k)) != h]
    if late:                                               # the provisional copy would overwrite it
        sys.exit(f"edited after the enactment: {', '.join(late)}. Reopening would replace it with the provisional text; "
                 f"move the edit aside (or into {os.path.relpath(prov, ROOT)}/) first.")
    for sid in sorted(os.listdir(prov)):
        for f in MERGED[:2]:
            if os.path.exists(os.path.join(prov, sid, f)):
                copy_text(os.path.join(prov, sid, f), os.path.join(sdir(sid), f))
        # reviews are a record: what was recorded or answered after the enactment is kept
        live = load_json(os.path.join(sdir(sid), "reviews.json"), {"reviews": []})["reviews"]
        back = load_json(os.path.join(prov, sid, "reviews.json"), {"reviews": []})["reviews"]
        by_id = {review_id(r): r for r in live}
        merged = [by_id.get(review_id(r), r) for r in back] + [r for r in live if review_id(r) not in {review_id(x) for x in back}]
        if merged:
            with open(os.path.join(sdir(sid), "reviews.json"), "w", encoding="utf-8") as f:
                json.dump({"reviews": merged}, f, ensure_ascii=False, indent=1); f.write("\n")
    shutil.rmtree(os.path.join(R.dir, "provisional"))
    if broken:
        shutil.rmtree(os.path.join(R.dir, "staged"), ignore_errors=True)
        R.man.setdefault("enactments", []).append({"interrupted": True, "reopened_by": who, "on": now()})
        R.save()
        R.log(by=who, command="reopen", interrupted_enactment=True)
        Memory._cache = None
        return print(f"revision '{R.name}': the enactment that stopped part-way is undone and the text from before it is back in "
                     f"the tree. Run `memory.py build all` for the views, read `memory.py revision status {R.name}`, then enact.")
    R.man.setdefault("enactments", []).append(R.man.pop("enacted"))
    R.man["state"] = "open"
    R.save()
    R.log(by=who, command="reopen")
    print(f"revision '{R.name}' is open again: the provisional text is back in the tree. Run `memory.py build all` for the views.")


def published_revision(R):
    """Require a recoverable copy of every file, including ignored and untracked material."""
    def refuse(reason):
        sys.exit(f"Cannot close {R.name}: {reason}. Revision retained. Publish the complete workspace, "
                 "then fetch and check out that published commit in Git and run close there.")

    def git(*args):
        result = subprocess.run(["git", "-C", ROOT, *args], capture_output=True)
        if result.returncode:
            refuse("cannot verify the published Git snapshot")
        return result.stdout

    try:
        if not os.path.exists(os.path.join(ROOT, ".git")):
            refuse("this workspace has no Git metadata")
        commit = git("rev-parse", "--verify", "HEAD").strip().decode("ascii")
        refs = git("for-each-ref", "--contains", commit, "--format=%(refname)", "refs/remotes/")
        if not refs.strip():
            refuse("HEAD is absent from the fetched remote branches")
        rel = os.path.relpath(R.dir, ROOT)
        snapshot = {}
        for row in git("ls-tree", "-r", "-z", commit, "--", rel).split(b"\0"):
            if row:
                meta, path = row.split(b"\t", 1)
                mode, kind, oid = meta.split()
                if kind != b"blob" or mode not in (b"100644", b"100755"):
                    refuse("unsupported entry in revision")
                snapshot[os.fsdecode(path)] = oid.decode("ascii")
        if not snapshot:
            refuse("HEAD has no revision snapshot")
        def fail_read(err):
            raise err
        if os.path.islink(R.dir) or os.path.islink(REVISIONS):
            refuse("revision path is a symlink")
        for parent, dirs, files in os.walk(R.dir, onerror=fail_read):
            if any(os.path.islink(os.path.join(parent, d)) for d in dirs):
                refuse("revision contains a linked directory")
            for name in files:
                path = os.path.join(parent, name)
                key = os.path.relpath(path, ROOT)
                oid = snapshot.pop(key, None)
                if not oid or os.path.islink(path) or not os.path.isfile(path):
                    refuse(f"unpublished or unsupported file {key}")
                with open(path, "rb") as f:
                    if f.read() != git("cat-file", "blob", oid):
                        refuse(f"unpublished edit in {key}")
        if snapshot:
            refuse("revision files differ from HEAD")
        return commit
    except OSError as err:
        refuse(str(err))


def revision_close(R, a):
    if R.man["state"] != "enacted":
        sys.exit(f"revision '{R.name}' is open: closing it now would pass provisional text off as settled. Settle what is "
                 f"settled and run `memory.py revision enact {R.name} --by WHO` first (with nothing settled, the tree returns to its base).")
    e = R.man.get("enacted") or {}
    saved = published_revision(R)
    print(f"closing revision '{R.name}' (commission {R.man.get('commission') or '-'}), enacted {e.get('on')} by {e.get('by')}:")
    print("  applied: " + (", ".join(e.get("applied", [])) or "nothing"))
    print("  not enacted: " + (", ".join(e.get("returned", [])) or "nothing"))
    shutil.rmtree(R.dir)
    if os.path.isdir(REVISIONS) and not os.listdir(REVISIONS):
        os.rmdir(REVISIONS)
    print(f"Revision removed. Recover the record and provisional text from Git commit {saved}.")


def cmd_revision(a):
    verb, name = a.subject, a.rest[0] if a.rest else None
    if verb == "status":
        names = revision_names()
        if a.require_none:
            if os.path.isdir(REVISIONS) and os.listdir(REVISIONS):
                sys.exit(f"this tree carries a revision in progress (CascadeMemory/revisions/{sorted(os.listdir(REVISIONS))[0]}): enact and "
                         f"close it before it goes to main. A lab/* branch may carry one freely.")
            return print("no revision in this tree")
        if not names:
            return print("no revision in this tree")
        rep = revision_report(Revision(name or names[0]))
        return print(json.dumps(rep, ensure_ascii=False, indent=1)) if a.json else print_report(rep, a.commitments)
    if verb == "begin":
        return revision_begin(name, a)
    fn = {"note": revision_note, "claim": revision_claim, "settle": revision_settle, "enact": revision_enact,
          "reopen": revision_reopen, "close": revision_close}.get(verb) or sys.exit(
        f"revision {verb}: not a thing; there are begin, status, note, claim, settle, enact, reopen, close")
    return fn(Revision(name or sys.exit(f"revision {verb}: name the revision")), a)


def cmd_examine(S, a):
    """The reviewer's packet: one passage at a known version, with what a judgment of it needs."""
    sid = a.rest[0] if a.rest else sys.exit("examine: name the section id; sections: " + ", ".join(x["id"] for x in S.sections if x["title"]))
    s = S.section(sid) or sys.exit(f"no section '{sid}'; sections: " + ", ".join(x["id"] for x in S.sections if x["title"]))
    tree, at, R = S.subtree(s), S.version(s), current_revision()
    ids = [x["id"] for x in tree]
    T = R.base().subjects.get(S.id) if R else None
    t = T.section(sid) if T else None
    print(f"§{sid}  {s['title']}  ·  {S.title} (`{S.id}`)\nversion {at}")
    if R:
        rec = next((r for r in R.man["settled"] if r["subject"] == S.id and r.get("section") and sid in r["covers"] and not r.get("removed")), None)
        print(f"revision '{R.name}' (commission {R.man.get('commission') or '-'}) is open: this passage is "
              + ("new in it" if not t else "unchanged since the base" if T.version(t) == at else f"changed since the base (base version {T.version(t)})")
              + (f"; settled by {rec['by']} at {rec['version']}" + (" — and CHANGED SINCE" if settlement(rec, S) else "") if rec else "; not settled"))
    print(f"to record a judgment of exactly this version:\n  memory.py review {S.id} {sid} --by WHO --at {at} --verdict accept|object "
          f"--note \"…\" [--return RETURN_ID]")
    plain = lambda x: re.sub(r"</?sub>|<a id=\"[^\"]*\"></a>\n*", "", x)
    print("\n== The passage as it reads: statements with status and grounds, open items, inherited cards, reviews\n")
    print(plain("\n\n".join(section_md(S, x, "evidence") for x in tree)))
    homes = {n for x in tree for k, v in x["items"] if k == "lean" for n in v}
    print("\n== What uses the statements stated here")
    n = 0
    for U in [S] + [U for U in S.memory.subjects.values() if U is not S]:
        x = impact_in(U, homes)
        for sec, w in x["sections"].items():
            if not (U is S and sec in ids):
                print(f"  {U.id} " + passage_line(U, sec, dict(w, home=[]))); n += 1
        for b in x["blocks"]:
            if not (U is S and b["section"] in ids):
                print(f"  {U.id} §{b['section']} [{b['kind']} {b['id']}] cites them"); n += 1
    dep = S.memory.dependents(homes) - homes
    print(("" if n else "  no other passage shows, mentions or cites them\n")
          + f"  {len(dep)} declaration(s) rest on them (`memory.py impact {S.id} NAME` says what falls with one)")
    print("\n== Reviews of this passage")
    rs = [r for r in S.review_state() if r.get("section") in ids]
    for r in rs:
        print(f"  {r['id']} · §{r['section']} · {r.get('by')} · {r.get('on')} · {r.get('verdict', 'read')} · "
              + {"current": "current", "outrun": "examined an earlier version", "passage gone": "its passage is gone"}[r["state"]]
              + plain(review_extra(r)).replace("**", ""))
    if not rs:
        print("  none recorded")
    if not R:
        return
    print(f"\n== Changed against the base of revision '{R.name}'")
    rows = [r for r in compare_commitments(R.base(), S.memory, R.entries())[0]
            if r["status"] != ["kept"] and r["subject"] == S.id and set(r["where"]) & set(ids)]
    for r in rows:
        print(row_text(r))
    es = R.contributions(S.id, ids)
    if es:
        print("  contributions: " + "; ".join(f"{e.get('by') or 'unnamed'} {e['command']} §{', §'.join(i for i in e['passages'] if i in ids)} {e['on']}" for e in es))
    for k, x in enumerate(R.man.get("notes", []), 1):
        if x.get("subject") == S.id and x.get("section") in ids and not x.get("done"):
            print(f"  unfinished (note {k}, {x.get('by') or 'unnamed'}): {x['text']}")
    old, new = dict(units(T.text)) if T else {}, dict(units(S.text))
    was = [l for x in (T.subtree(t) if t else []) for l in old.get(x["id"], [])]
    diff = list(difflib.unified_diff(was, [l for i in ids for l in new.get(i, [])], "base", "now", lineterm="", n=1))
    print("\n".join("  " + l for l in diff) if diff else "  the text of this passage is as it was at the base"
          + ("" if not rows else " (what changed lies under it)"))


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


SEED_LABEL = re.compile(r"(production research memory(?: at [0-9a-f]+)?|working edition (\S+)), read (\d{4}-\d{2}-\d{2})")


def card_source(S, c):
    """What subject S records about its own read of inherited card `c`.

    `revision` is the research record's revision (`research_get(c)` gives it as `record.revision`: a digest of what
    the card claims) as it stood in the store and on the day of `read`.  It is recorded by subject and by card, in
    the subject's seed.json: two subjects that take up one card may have read it at different revisions.
    `state`: `read`; `read earlier` (the last attempt to read it again failed, and the entry is the earlier one); or
    `NOT READ` (the subject disposed of a card its seed has no revision for)."""
    v = S.seed.get("cards", {}).get(c)
    out = {"revision": None, "version": None, "read": None, "state": "NOT READ"}
    if v is None:
        return dict(out, problem="the subject's seed has no entry for this card: no read of it is recorded")
    out.update(revision=v.get("revision") or None, version=v.get("version"))
    if v.get("read"):
        out["read"] = {"store": v["read"].get("store"), "on": v["read"].get("on"), "recorded": "for this card"}
    else:                                          # an older seed: one label for every card it read
        whole, m = S.seed.get("read") or {}, SEED_LABEL.fullmatch(S.seed.get("memory") or "")
        if len(whole.get("stores") or []) == 1:
            out["read"] = {"store": whole["stores"][0], "on": whole.get("on"), "recorded": "for the whole seed"}
        elif m:
            out["read"] = {"store": "edition:" + m.group(2) if m.group(2) else "production", "on": m.group(3),
                           "recorded": "for the whole seed"}
    if not out["revision"]:
        return dict(out, problem="the subject's seed records no revision for this card")
    out["state"] = "read"
    if v.get("unread"):
        out.update(state="read earlier", unread=v["unread"],
                   problem=f"could not be read again on {v['unread'].get('on')} ({v['unread'].get('error')}): the revision "
                           "is that of the earlier read")
    if v.get("unread_sources"):
        out["unread_sources"] = v["unread_sources"]
    return out


def card_sources(subjects):
    """One row for every card a subject has disposed of or holds in its seed: the disposition and the read behind it."""
    rows = []
    for S in subjects:
        legacy = S.legacy.get("cards", {})
        for c in sorted(set(legacy) | set(S.seed.get("cards", {}))):
            v, src = legacy.get(c) or {}, card_source(S, c)
            row = {"card": c, "subject": S.id, "disposition": v.get("disposition"), "sections": list(v.get("sections", [])),
                   "source_revision": src["revision"], "source_version": src["version"], "read": src["read"],
                   "state": src["state"]}
            row.update({k: src[k] for k in ("problem", "unread", "unread_sources") if k in src})
            rows.append(row)
    return sorted(rows, key=lambda r: (r["card"], r["subject"]))


def sources_report(subjects):
    rows = card_sources(subjects)
    revs = {}
    for r in rows:
        if r["source_revision"]:
            revs.setdefault(r["card"], set()).add(r["source_revision"])
    names = revision_names()
    return {"format": "MEMORY-SOURCES-1",
            "about": "One row for each inherited card a subject has disposed of (or holds in its seed with no disposition "
                     "yet: `disposition` null). `source_revision` is the research record's revision, as research_get(id) "
                     "returns it in `record.revision`, when this subject read the card: in the store `read.store` on the "
                     "day `read.on`. It is recorded per subject and per card. The card has changed since the read exactly "
                     "when the record's present revision is another string; a revision covers the card's body, kind, "
                     "grade, version, Lean, bridge and dependencies. `read.recorded` says whether the store and day were "
                     "recorded for this card or once for the whole seed (an older seed). `state` is `read`, `read earlier` "
                     "(the last attempt to read it again failed) or `NOT READ`. Nothing here was read from the network: "
                     "this is what the subjects' seed.json and legacy.json say in this tree.",
            "open_revision": names[0] if names else None,
            "subjects": {S.id: {"title": S.title, "seed_memory": S.seed.get("memory"), "seed_read": S.seed.get("read")}
                         for S in subjects},
            "summary": {"rows": len(rows), "cards": len({r["card"] for r in rows}),
                        "read": sum(r["state"] == "read" for r in rows),
                        "read_earlier": sum(r["state"] == "read earlier" for r in rows),
                        "not_read": sum(r["state"] == "NOT READ" for r in rows),
                        "no_disposition": sum(r["disposition"] is None for r in rows),
                        "read_at_more_than_one_revision": sorted(c for c, v in revs.items() if len(v) > 1)},
            "sources": rows}


def cmd_sources(subjects, as_json=False):
    """Read-only: for every card, which revision of it each subject read, where and when.  No network."""
    rep = sources_report(subjects)
    if as_json:                                    # one row a line: a Lab job returns only the end of a long output
        head = {k: v for k, v in rep.items() if k != "sources"}
        print(json.dumps(head, ensure_ascii=False, sort_keys=True)[:-1] + ', "sources": [')
        print(",\n".join(json.dumps(r, ensure_ascii=False, sort_keys=True) for r in rep["sources"]))
        print("]}")
        return
    if rep["open_revision"]:
        print(f"note: revision '{rep['open_revision']}' is in this tree: what follows may describe provisional work")
    print(f"{'card':<10}{'subject':<14}{'disposition':<14}{'revision read':<18}{'read from':<22}{'on':<12}passages")
    for r in rep["sources"]:
        read = r["read"] or {}
        where = (read.get("store") or "not recorded") + ("" if read.get("recorded") != "for the whole seed" else " (seed)")
        print(f"{r['card']:<10}{r['subject']:<14}{r['disposition'] or 'NONE':<14}{r['source_revision'] or 'NOT READ':<18}"
              f"{where:<22}{read.get('on') or '-':<12}{' '.join(r['sections']) or '-'}")
        if r.get("problem"):
            print(f"{'':<10}{'NOT READ' if r['state'] == 'NOT READ' else r['state']}: {r['problem']}")
        if r.get("unread_sources"):
            print(f"{'':<10}its cited Lean could not be read on {r['unread_sources'].get('on')}")
    n = rep["summary"]
    print(f"\n{n['rows']} rows, {n['cards']} cards: {n['read']} read, {n['read_earlier']} read earlier and not since, "
          f"{n['not_read']} NOT READ, {n['no_disposition']} without a disposition."
          + ("" if not n["read_at_more_than_one_revision"] else
             " Read at more than one revision: " + ", ".join(n["read_at_more_than_one_revision"]) + "."))
    print("(seed) marks a store and day recorded once for the whole seed, not for the card. Compare `revision read` with "
          "`record.revision`\nfrom research_get(id) to see whether a card has changed since; this command reads no network.")


def cards_json(subjects):
    """The card index for programs (the research server reads it at the deployed commit): the same dispositions as
    cards.md, keyed by card.  Each treatment carries `card_revision`, the revision of the card that subject read
    (null when its seed records none).  The entry's own `card_revision` is the one the deployed reader compares with
    the card being returned: the revision every treating subject read, or null when two of them read different ones,
    so that a reader that knows only the entry never reports one subject's read as another's."""
    by = {S.id: S for S in subjects}
    cards = {}
    for r in cards_index(subjects):
        treated = [dict(t, title=by[t["subject"]].title, card_revision=card_source(by[t["subject"]], r["id"])["revision"])
                   for t in r["treated"]]
        read = {t["card_revision"] for t in treated if t["card_revision"]}
        cards[r["id"]] = {"title": r["title"], "card_revision": read.pop() if len(read) == 1 else None, "treated": treated}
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
                                        "bridge", "add", "amend", "answer", "review", "dispose", "new", "examine", "revision",
                                        "sources"])
    ap.add_argument("subject")
    ap.add_argument("rest", nargs="*")
    ap.add_argument("--view", default="mathematics", choices=VIEWS)
    ap.add_argument("--section"); ap.add_argument("--decl-name", dest="decl_name")
    ap.add_argument("--against", default="HEAD")
    ap.add_argument("--portable", action="store_true", help="use a verified portable installation for independent checking")
    bridge = ap.add_mutually_exclusive_group()
    bridge.add_argument("--prepare-bridge", metavar="FILE")
    bridge.add_argument("--bridge-input", metavar="FILE")
    ap.add_argument("--bridge-sha256", metavar="HASH")
    ap.add_argument("--lean"); ap.add_argument("--foundation"); ap.add_argument("--build")
    ap.add_argument("--card", action="append"); ap.add_argument("--decl", action="append")
    ap.add_argument("--neighbours", action="store_true")
    ap.add_argument("--commission"); ap.add_argument("--who", "--participant", dest="participant")   # who is acting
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
    ap.add_argument("--at", metavar="VERSION"); ap.add_argument("--return", dest="ret", metavar="RETURN_ID")
    ap.add_argument("--answer", metavar="REVIEW")
    ap.add_argument("--subjects", action="append"); ap.add_argument("--question"); ap.add_argument("--base", metavar="COMMIT")
    ap.add_argument("--commitments", action="store_true"); ap.add_argument("--json", action="store_true")
    ap.add_argument("--require-none", dest="require_none", action="store_true")
    ap.add_argument("--file", action="append"); ap.add_argument("--done", type=int, metavar="N")
    ap.add_argument("--all", action="store_true"); ap.add_argument("--withdraw", action="store_true")
    ap.add_argument("--accept", action="append", metavar="SUBJECT:SECTION")
    ap.add_argument("--dump", metavar="DIR", help="check corpus: read the facts from this dump instead of the record")
    a = ap.parse_intermixed_args()        # options may come before the text of an item (Python 3.12 needs this)
    a.origin, a.grounds, a.partial, a.by = flat(a.origin), flat(a.grounds), flat(a.partial), flat(a.by)
    if a.command == "new":
        return cmd_new(a.subject, a)
    if a.command == "revision":
        return cmd_revision(a)
    if a.command in ("check", "build") and revision_names():
        R = Revision(revision_names()[0])
        print(f"note: revision '{R.name}' is {R.man.get('state')} in this tree" + (": what follows describes provisional work"
              if R.man.get("state") == "open" else "") + f" (`memory.py revision status {R.name}`)")
    if a.command == "check" and a.subject == "corpus":
        sys.exit(cmd_check_corpus(a))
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
        if a.command == "sources":
            return cmd_sources(subjects, a.json)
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
    if a.command == "sources":
        return cmd_sources([S], a.json)
    if a.command == "bridge":
        return cmd_bridge(S, a.rest[0], a)
    if a.command == "examine":
        return cmd_examine(S, a)
    edit = {"add": cmd_add, "amend": cmd_amend, "dispose": cmd_dispose, "answer": cmd_answer, "review": cmd_review}
    if a.command in edit:
        return tracked(S, a, edit[a.command])


if __name__ == "__main__":
    main()
