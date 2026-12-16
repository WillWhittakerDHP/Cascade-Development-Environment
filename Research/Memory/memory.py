#!/usr/bin/env python3
"""memory.py — the successor mathematical memory: check it, read it, search it, revise it.

A SUBJECT is a directory `Research/Memory/subjects/<id>/` holding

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
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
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


# ---------------------------------------------------------------- the subject

class Subject:
    def __init__(self, sid):
        self.id, self.dir = sid, sdir(sid)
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
        self.errors, self.warnings = [], []
        self._index()
        self._parse()

    # -- declarations

    def role(self, d):
        if d.get("origin") == "outside":
            return "adopted" if d["module"].split(".")[0] in ADOPTED_ROOTS else "outside"
        return self.modules.get(d["module"], "corpus")

    def _index(self):
        self.short = {}
        for n in self.decls:
            self.short.setdefault(n.split(".")[-1], []).append(n)
        self.used_by = {}
        for d in self.facts["decls"]:
            for r in d.get("refs", []):
                self.used_by.setdefault(r, set()).add(d["name"])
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
        return c[0] if len(c) == 1 else None

    def display(self, s):
        for p in self.strip:
            s = s.replace(p, "")
        return s

    def dependents(self, names):
        seen, todo = set(), list(names)
        while todo:
            for u in self.used_by.get(todo.pop(), ()):
                if u not in seen:
                    seen.add(u); todo.append(u)
        return seen

    # -- the account

    def _parse(self):
        """account.md -> sections, each a list of items: ('p', text) | ('lean', [names]) | ('block', {...})."""
        self.title, self.sections, self.homes, self.blocks = self.meta.get("title", self.id), [], {}, {}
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
        for b in self.blocks.values():
            for c in b["from"]:
                if seed_cards and c not in seed_cards and c not in self.legacy.get("cards", {}):
                    W.append(f"account [{b['kind']} {b['id']}]: from '{c}' is not a card of this subject's seed")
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
    label = {"corpus": "research corpus", "example": "research corpus · worked example", "recovers": "research corpus · recovery",
             "inherited": "inherited, unchanged from its pin", "bridge": "bridge"}.get(role, role)
    return f"{label} · elaborated on `{S.facts.get('build')}` · {axs} · `{where}`"


def lean_block_md(S, names, evidence=False):
    out = []
    for n in names:
        d = S.decls[n]
        sig = S.display(d.get("signature", n))
        out.append(f"```lean\n{d.get('kind', '')} {sig}\n```")
        line = f"<sub>`{n}` · {status_line(S, d)}"
        rec = S.recovers.get(n)
        if rec:
            line += f" · recovers `{rec[0]}` @ `{rec[1][:16]}`"
        out.append(line + "</sub>")
        if evidence:
            uses = [r for r in d.get("refs", []) if r in S.decls]
            deps = sorted(S.used_by.get(n, ()))
            if uses:
                out.append("<sub>rests on: " + ", ".join(f"`{S.display(u)}`" for u in uses) + "</sub>")
            if deps:
                out.append("<sub>used by: " + ", ".join(f"`{S.display(u)}`" for u in deps) + "</sub>")
    return "\n\n".join(out)


def block_md(S, b):
    head = f"**{BLOCK_KINDS[b['kind']]}** (`{b['id']}`)"
    body = [head, ""] + b["text"].split("\n")
    if b["grounds"]:
        body += ["", "Shown by: " + ", ".join(f"`{S.display(g)}`" for g in b["grounds"])]
    if b["partial"]:
        body += ["", "Settled in part by: " + ", ".join(f"`{S.display(g)}`" for g in b["partial"])]
    if b["from"]:
        body += ["", "Inherited from: " + ", ".join(b["from"])]
    return "\n".join("> " + x if x else ">" for x in body)


def section_md(S, s, view):
    out = []
    if s["title"]:
        out.append("#" * s["level"] + " " + s["title"])
    for kind, v in s["items"]:
        if kind == "p":
            out.append(v)
        elif kind == "lean":
            out.append(lean_block_md(S, v, evidence=(view == "evidence")))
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
    return "\n\n".join(out)


def header_md(S, view):
    names = {"mathematics": "Mathematics", "investigation": "Investigation", "evidence": "Evidence and recovery", "lists": "Lists"}
    links = " · ".join(f"[{names[v]}]({v}.md)" if v != view else f"**{names[v]}**" for v in VIEWS)
    return (f"<!-- generated by Research/Memory/memory.py build {S.id}; edit ../account.md, not this file -->\n"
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
        out.append(f"| `{inh}` | `{pin[:20]}` | `{S.display(name)}` | {', '.join('`%s`' % u for u in uses)} |")
    br = S.meta.get("bridges", [])
    if br:
        out += ["", "## Bridge checks", "",
                "A bridge is checked in a tree that holds the inherited files of one pin at their original paths beside the corpus.", "",
                "| Bridge | Inherited tree | What it shows | Last check |", "| --- | --- | --- | --- |"]
        for b in br:
            out.append(f"| `{b['file']}` | `{b['base'][:20]}` | {b['shows']} | {b.get('checked', 'not run')} |")
    miss = S.meta.get("missing_material", [])
    out += ["", "## Material this treatment could not reach", ""]
    out += [f"- {m}" for m in miss] if miss else ["None recorded."]
    return "\n".join(out)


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
    t = html.escape(t, quote=False)

    def code(m):
        raw = html.unescape(m.group(1))
        full = S.resolve(raw) if link else None
        if full:
            return f'<a class="decl" href="#" data-decl="{html.escape(full)}"><code>{html.escape(S.display(raw))}</code></a>'
        return f"<code>{m.group(1)}</code>"
    t = re.sub(r"`([^`]+)`", code, t)
    t = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", t)
    t = re.sub(r"(?<![\w*])\*([^*\n]+)\*(?![\w*])", r"<em>\1</em>", t)
    t = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", r'<a href="\2">\1</a>', t)
    return t


def md_html(S, text):
    """The small Markdown subset the accounts use: paragraphs, lists, tables, fenced code."""
    out, lines, i = [], text.split("\n"), 0
    while i < len(lines):
        l = lines[i]
        if l.startswith("```"):
            j = i + 1
            while j < len(lines) and not lines[j].startswith("```"):
                j += 1
            out.append("<pre><code>" + html.escape("\n".join(lines[i + 1:j])) + "</code></pre>"); i = j + 1; continue
        if l.startswith("|"):
            j = i
            rows = []
            while j < len(lines) and lines[j].startswith("|"):
                rows.append([c.strip() for c in lines[j].strip().strip("|").split("|")]); j += 1
            body = "".join("<tr>" + "".join(f"<td>{md_inline(S, c)}</td>" for c in r) + "</tr>" for r in rows[2:])
            head = "".join(f"<th>{md_inline(S, c)}</th>" for c in rows[0])
            out.append(f'<div class="scroll"><table><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>'); i = j; continue
        if re.match(r"\s*([-*]|\d+\.)\s+", l):
            tag = "ol" if re.match(r"\s*\d+\.", l) else "ul"
            items = []
            while i < len(lines) and (re.match(r"\s*([-*]|\d+\.)\s+", lines[i]) or (lines[i].startswith("  ") and items)):
                m = re.match(r"\s*([-*]|\d+\.)\s+(.*)", lines[i])
                if m:
                    items.append(m.group(2))
                else:
                    items[-1] += " " + lines[i].strip()
                i += 1
            out.append(f"<{tag}>" + "".join(f"<li>{md_inline(S, x)}</li>" for x in items) + f"</{tag}>"); continue
        if l.strip() == "":
            i += 1; continue
        j = i
        while j < len(lines) and lines[j].strip() and not lines[j].startswith(("```", "|")) and not re.match(r"\s*([-*]|\d+\.)\s+", lines[j]):
            j += 1
        out.append("<p>" + md_inline(S, " ".join(x.strip() for x in lines[i:j])) + "</p>"); i = j
    return "\n".join(out)


def explorer_html(S):
    secs = []
    for s in S.sections:
        parts = []
        for kind, v in s["items"]:
            if kind == "p":
                parts.append(md_html(S, v))
            elif kind == "lean":
                for n in v:
                    d = S.decls[n]
                    role = S.role(d)
                    parts.append(
                        f'<div class="stmt" data-decl="{html.escape(n)}" tabindex="0" role="button">'
                        f'<pre><code>{html.escape(d.get("kind", "") + " " + S.display(d.get("signature", n)))}</code></pre>'
                        f'<div class="status"><span class="pill {role}">{html.escape(role)}</span>'
                        f'<span class="ev">{md_inline(S, status_line(S, d), link=False)}</span></div></div>')
            else:
                b = v
                extra = ""
                if b["grounds"]:
                    extra += "<p class='meta'>Shown by " + ", ".join(md_inline(S, f"`{g}`") for g in b["grounds"]) + "</p>"
                if b["partial"]:
                    extra += "<p class='meta'>Settled in part by " + ", ".join(md_inline(S, f"`{g}`") for g in b["partial"]) + "</p>"
                if b["from"]:
                    extra += "<p class='meta ev'>Inherited from " + ", ".join(f"<code>{html.escape(c)}</code>" for c in b["from"]) + "</p>"
                parts.append(f'<aside class="block {b["kind"]}" id="b-{html.escape(b["id"])}"><div class="label">{BLOCK_KINDS[b["kind"]]}</div>'
                             f'{md_html(S, b["text"])}{extra}</aside>')
        cards = [(c, v) for c, v in sorted(S.legacy.get("cards", {}).items()) if s["id"] in v.get("sections", [])]
        if cards:
            rows = "".join(f"<tr><td><code>{c}</code></td><td>{html.escape((S.seed.get('cards', {}).get(c, {}).get('title') or '')[:120])}</td>"
                           f"<td>{v['disposition']}</td><td>{md_inline(S, v.get('note', ''))}</td></tr>" for c, v in cards)
            parts.append(f'<div class="ev scroll"><table><thead><tr><th>Inherited card</th><th>Title</th><th>Became</th><th>Note</th></tr></thead>'
                         f'<tbody>{rows}</tbody></table></div>')
        tag = f"h{min(s['level'] + 0, 4)}"
        head = f'<{tag} id="{s["id"]}">{html.escape(s["title"])}</{tag}>' if s["title"] else ""
        secs.append(f'<section data-sec="{s["id"]}">{head}{"".join(parts)}</section>')
    data = {
        "decls": {n: {"sig": S.display(d.get("signature", n)), "kind": d.get("kind"), "role": S.role(d), "module": d.get("module"),
                      "line": d.get("line"), "doc": d.get("doc"), "axioms": d.get("axioms", []),
                      "refs": [r for r in d.get("refs", []) if r in S.decls], "usedBy": sorted(S.used_by.get(n, ())),
                      "home": S.homes.get(n), "mentions": sorted(S.mentions.get(n, ())),
                      "recovers": S.recovers.get(n), "short": S.display(n)} for n, d in S.decls.items()},
        "sections": [{"id": s["id"], "title": s["title"], "level": s["level"]} for s in S.sections if s["title"]],
        "blocks": [{"id": b["id"], "kind": b["kind"], "section": b["section"], "grounds": b["grounds"] + b["partial"]} for b in S.blocks.values()],
    }
    nav = "".join(f'<a href="#{s["id"]}" class="l{s["level"]}">{html.escape(s["title"])}</a>' for s in S.sections if s["title"] and s["level"] <= 3)
    lists = md_html(S, lists_md(S).replace("## ", "### "))
    rec = md_html(S, recovery_md(S).replace("## ", "### "))
    n_sub = sum(1 for d in S.facts["decls"] if d.get("origin") == "subject" and S.role(d) in ("corpus", "example"))
    n_open = sum(1 for b in S.blocks.values() if b["kind"] in ("open", "argued"))
    tpl = open(os.path.join(HERE, "tools", "explorer.html"), encoding="utf-8").read()
    rep = {"TITLE": html.escape(S.title), "BUILD": html.escape(str(S.facts.get("build"))), "NAV": nav, "BODY": "\n".join(secs),
           "LISTS": lists, "RECOVERY": rec, "DATA": json.dumps(data, ensure_ascii=False).replace("</", "<\\/"),
           "COUNTS": f"{n_sub} corpus declarations · {len(S.recovers)} inherited statements recovered · {n_open} open items · "
                     f"{len(S.legacy.get('cards', {}))} inherited cards accounted for",
           "SUBJECT": html.escape(S.id)}
    for k, v in rep.items():
        tpl = tpl.replace("{{" + k + "}}", v)
    return tpl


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
        subs, take = [], False
        for x in S.sections:                                   # a section is shown with its subsections
            if x is s:
                take = True
            elif take and x["level"] <= s["level"]:
                break
            if take:
                subs.append(section_md(S, x, view))
        print("\n\n".join(subs))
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
            home = S.homes.get(name)
            where = f"home §{home}" if home else ("mentioned §" + ", §".join(sorted(S.mentions[name])) if name in S.mentions else "no home")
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


def impact(S, names):
    full = []
    for n in names:
        r = S.resolve(n) or sys.exit(f"'{n}' names no declaration of this subject")
        full.append(r)
    dep = S.dependents(full)
    hit = set(full) | dep
    secs = {}
    for n in hit:
        if n in S.homes:
            secs.setdefault(S.homes[n], {"home": [], "mention": []})["home"].append(n)
        for s in S.mentions.get(n, ()):
            secs.setdefault(s, {"home": [], "mention": []})["mention"].append(n)
    blocks = [b for b in S.blocks.values() if hit & set(b["grounds"] + b["partial"])]
    recovered = sorted(S.recovers[n][0] for n in hit if n in S.recovers)
    stands = sorted(n for n in S.homes if n not in hit and S.role(S.decls[n]) in ("corpus", "example"))
    return {"withdrawn": full, "dependents": sorted(dep), "sections": secs, "blocks": blocks, "recovered": recovered, "stands": stands}


def cmd_impact(S, names):
    r = impact(S, names)
    print("If these change or are withdrawn: " + ", ".join(S.display(n) for n in r["withdrawn"]))
    print(f"\n{len(r['dependents'])} declarations rest on them:")
    for n in r["dependents"]:
        print(f"  {S.display(n)}  [{S.role(S.decls[n])}" + (f"; home §{S.homes[n]}" if n in S.homes else "") + "]")
    print("\nPassages to reread:")
    for s, v in r["sections"].items():
        t = (S.section(s) or {}).get("title", "")
        print(f"  §{s} {t}: states {', '.join(S.display(n) for n in sorted(set(v['home']))) or '-'}"
              + (f"; mentions {', '.join(S.display(n) for n in sorted(set(v['mention'])))}" if v["mention"] else ""))
    if r["blocks"]:
        print("\nLimits and open items that cite them:")
        for b in r["blocks"]:
            print(f"  [{b['kind']}] {b['id']} (§{b['section']})")
    if r["recovered"]:
        print("\nInherited statements whose recovery rests on them:\n  " + "\n  ".join(r["recovered"]))
    print(f"\n{len(r['stands'])} stated results stand without them:\n  " + ", ".join(S.display(n) for n in r["stands"]))


def cmd_changes(S, against):
    rel = os.path.relpath(os.path.join(S.dir, "facts.json"), ROOT)
    p = subprocess.run(["git", "-C", ROOT, "show", f"{against}:{rel}"], capture_output=True, text=True)
    if p.returncode:
        sys.exit(f"no facts.json at {against}")
    old = {d["name"]: d for d in json.loads(p.stdout)["decls"]}
    changed = []
    for n, d in S.decls.items():
        o = old.get(n)
        if o is None:
            print("added      ", n)
        elif o.get("signature") != d.get("signature"):
            print("statement  ", n); changed.append(n)
        elif o.get("body") != d.get("body"):
            print("definition ", n, "(its statement reads the same; what it means changed)"); changed.append(n)
    for n in old:
        if n not in S.decls:
            print("removed    ", n)
    if changed:
        print(); cmd_impact(S, changed)
    else:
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


def cmd_facts(sid, args):
    d = sdir(sid)
    meta = load_json(os.path.join(d, "subject.json"))
    lean, lean_path = lean_setup(args)
    modules = list(meta["modules"])
    build, env, order = compile_modules(lean, lean_path, modules)
    # names the account embeds that are not the subject's own (adopted statements shown beside the corpus)
    text = open(os.path.join(d, "account.md"), encoding="utf-8").read()
    extra = sorted({x for m in re.findall(r"\{\{lean\s+(.+?)\}\}", text) for x in m.split() if x.split(".")[0] in ADOPTED_ROOTS}
                   | set(meta.get("also_describe", [])))
    tpl = open(os.path.join(HERE, "tools", "Facts.lean.in"), encoding="utf-8").read()
    tpl = (tpl.replace("/-IMPORTS-/", "\n".join("import " + m for m in modules))
              .replace("/-MODULES-/", ", ".join("`" + m for m in modules))
              .replace("/-EXTRA-/", ", ".join("`" + x for x in extra)))
    fpath = os.path.join(HERE, "build", f"Facts_{sid}.lean")
    with open(fpath, "w", encoding="utf-8") as f:
        f.write(tpl)
    p = subprocess.run([lean, f"--root={ROOT}", fpath], capture_output=True, text=True, env=env, cwd=ROOT)
    m = re.search(r"MEMORY_FACTS_BEGIN\n(.*)\nMEMORY_FACTS_END", p.stdout, re.S)
    if not m:
        sys.stdout.write(p.stdout[-4000:] + p.stderr[-2000:]); sys.exit("the fact extractor failed")
    decls = sorted(json.loads(m.group(1)), key=lambda x: x["name"])
    versions = load_json(os.path.join(ROOT, "VERSIONS.json"), {})
    release = (versions.get("cascade") or {}).get("active_release")
    facts = {"subject": sid,
             "build": os.environ.get("CASCADE_BUILD_ID") or ((versions.get("cascade") or {}).get("ordinary_build") or "unknown") + " (session copy of the foundation)",
             "release": release,
             "lean": subprocess.run([lean, "--version"], capture_output=True, text=True).stdout.strip(),
             "sources": {module_path(mo): sha256_file(os.path.join(ROOT, module_path(mo))) for mo in order},
             "decls": decls}
    with open(os.path.join(d, "facts.json"), "w", encoding="utf-8") as f:
        json.dump(facts, f, ensure_ascii=False, indent=0, sort_keys=True)
        f.write("\n")
    print(f"facts.json: {sum(1 for x in decls if x.get('origin') == 'subject')} subject declarations, "
          f"{sum(1 for x in decls if x.get('origin') == 'outside')} referred to outside it, build {facts['build']}")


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


def cmd_seed(sid, args):
    """Cards named with --card, cards citing a --decl, and (with --neighbours) cards one relation away from a --card."""
    d = sdir(sid)
    path = os.path.join(d, "seed.json")
    seed = load_json(path, {"cards": {}})
    bind = {"commission": args.commission, "participant_id": args.participant if args.commission else None}
    ids = set(args.card or []) | set(seed["cards"])
    for decl in args.decl or []:
        j = lab_call("research_search", decl=decl, limit=60, **bind)
        for r in (j.get("result") or {}).get("results", []):
            if r.get("match", "exact") == "exact":
                ids.add(r["id"])
    todo, done = sorted(ids), {}
    while todo:
        cid = todo.pop()
        if cid in done:
            continue
        j = lab_call("research_get", id=cid, **bind)
        if not j.get("ok"):
            print("could not read", cid, str(j)[:120]); continue
        r = j["result"]["record"]
        src = (lab_call("research_get", id=cid, section="sources", **bind).get("result") or {})
        lean = []
        for key in ("lean", "indexed_lean"):
            for L in src.get(key) or []:
                pin = L.get("source") or (("exp:" + L["build"]) if re.fullmatch(r"[0-9a-f]{40}", str(L.get("build") or "")) else None)
                lean.append({"decl": L["decl"], "source": pin, "path": L.get("path")})
        rel = [x["from"] for x in r.get("inbound") or []]
        for x in (r.get("frontmatter") or {}).get("relations") or []:
            rel += [v for k, v in x.items() if k != "note" and isinstance(v, str)]
        done[cid] = {"title": r["title"], "kind": r["kind"], "grade": r.get("grade") or r.get("state"),
                     "revision": r.get("revision"), "version": r.get("version"),
                     "origin": src.get("origin_commissions") or [], "lean": lean, "related": sorted(set(rel))}
        if args.neighbours and cid in (args.card or []):
            todo += [x for x in rel if x not in done]
    seed["cards"] = {k: done[k] for k in sorted(done)}
    seed["memory"] = "production research memory, read " + subprocess.run(["date", "-u", "+%Y-%m-%d"], capture_output=True, text=True).stdout.strip()
    with open(path, "w", encoding="utf-8") as f:
        json.dump(seed, f, ensure_ascii=False, indent=1, sort_keys=True); f.write("\n")
    print(f"seed.json: {len(done)} cards, {sum(len(c['lean']) for c in done.values())} cited declarations")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["facts", "build", "check", "show", "find", "impact", "changes", "seed", "bridge"])
    ap.add_argument("subject")
    ap.add_argument("rest", nargs="*")
    ap.add_argument("--view", default="mathematics", choices=VIEWS)
    ap.add_argument("--section")
    ap.add_argument("--against", default="HEAD")
    ap.add_argument("--lean"); ap.add_argument("--foundation")
    ap.add_argument("--card", action="append"); ap.add_argument("--decl", action="append")
    ap.add_argument("--neighbours", action="store_true")
    ap.add_argument("--commission"); ap.add_argument("--participant", default="lead")
    a = ap.parse_args()
    if a.command == "facts":
        return cmd_facts(a.subject, a)
    if a.command == "seed":
        return cmd_seed(a.subject, a)
    S = Subject(a.subject)
    if a.command == "check":
        sys.exit(0 if cmd_check(S) else 1)
    if a.command == "build":
        sys.exit(0 if cmd_build(S) else 1)
    if a.command == "show":
        return cmd_show(S, a.view, a.section)
    if a.command == "find":
        return cmd_find(S, a.rest)
    if a.command == "impact":
        return cmd_impact(S, a.rest)
    if a.command == "changes":
        return cmd_changes(S, a.against)
    if a.command == "bridge":
        return cmd_bridge(S, a.rest[0], a)


if __name__ == "__main__":
    main()
