#!/usr/bin/env python3
"""The corpus integrity checks, over the whole research Lean corpus.

    integrity.py check [--dump DIR] [--enforce] [--json] [--report-out FILE]
                                     with --dump, every check, from a fresh dump of the current sources; without it,
                                     what the files alone decide (no Lean needed)
    integrity.py labels [--json]     the commission-label report alone: every offending module path and namespace,
                                     grouped by label
    integrity.py prose --base REV    the words the change adds to the corpus: module headers, glosses, comments and
                                     strings that no changed file had at REV, for the change's reviewer

The corpus is the consolidation tree (`tree_root` in the consolidation settings, so the check follows the
reorganization) and any directories named by `maintained_dirs` in `integrity.json`.  Six checks:

  sorry        a corpus declaration whose transitive axioms include `sorryAx`
  axioms       a corpus declaration depending on an axiom outside propext, Classical.choice and Quot.sound; the
               refusal names the declaration, the axiom and one dependency path to it
  duplicates   one declaration name with more than one home module, or one module name (letter case aside) with
               more than one file
  final_names  a corpus module or declaration whose final name (`CascadeMemory.` -> `Cascade.`) collides with a
               foundation module's or declaration's planned final name: `relocate.final_name_check` decides, over
               the foundation plan named in `integrity.json`
  labels       a module path component or namespace component equal to a registered commission label in any
               spelling (hyphens or underscores dropped, any letter case), or beginning with one and continuing with
               something other than a digit (`ci/commission-labels.json` plus COMMISSIONS and RECOVERIES).
               Files under `historical_dirs` (material brought in at a pin, never renamed) are not refused; the finding
               counts them apart, and `configuration.py` fails when an entry's material is gone
  theorem_docs a theorem or lemma with a docstring: its meaning is its statement, and its reading is generated.  Read
               from the files, and with a dump from the compiled environment, which also sees a docstring that reached
               the theorem some other way.  Whether any other gloss is mathematics is a judgement: `prose` lists them

Each check is enforced or reported, per `enforce` in `integrity.json` (`--enforce` enforces all of them).  A
reported check never fails the run; an enforced check fails it when it finds something or could not run.  A check
that could not run (a stale dump, a labels file older than a commission the check can see, the plan or
`relocate.final_name_check` absent) is never a pass (Release rule 1).

Where the facts come from.  Module paths are read from the files themselves, so the label check on module paths and
the module half of `duplicates` always run without Lean, as does `theorem_docs`.  Declarations, their modules and their transitive axioms
come from a dump (`finder.py dump`), which needs Lean.  Without one, sorry, axioms, declaration homes, final names
and namespace labels are *left to the check with Lean*: said so, and neither passed nor failed.  CI makes that dump
whenever a change could alter the corpus (memory.yml, "What the change does to the existing mathematics") and runs
every check on it, so nobody commits a record of the corpus.

Registry privacy: the label check reads only the labels file and the names of directories already in this
repository; a refusal names the component, the label it matches and the file, nothing else.
"""
import argparse
import ast
import collections
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

REPO = tree.REPO
SCHEMA = "CASCADE-CORPUS-INTEGRITY-1"
STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})
CHECKS = ("sorry", "axioms", "duplicates", "final_names", "labels", "theorem_docs")
SETTINGS_FILE = HERE / "integrity.json"
DEFAULTS = {
    "maintained_dirs": [],
    "labels": "ci/commission-labels.json",
    "labels_tool": "CascadeServer/research/commission_labels.py",
    "foundation_plan": "CascadeMemory/consolidation/foundation-plan.json",
    "negative_controls": "CascadeMemory/consolidation/negative_controls.json",
    "role_words": [],
    "historical_dirs": [],
    "enforce": {c: False for c in CHECKS},
}
LEFT = "left to the check with Lean"

# -- settings and inputs

def settings(path=None):
    cfg = json.loads(json.dumps(DEFAULTS))
    path = pathlib.Path(path or os.environ.get("CASCADE_INTEGRITY_SETTINGS") or SETTINGS_FILE)
    if path.is_file():
        stored = json.loads(path.read_text())
        for k, v in stored.items():
            if k == "enforce" and isinstance(v, dict):
                cfg["enforce"].update({c: bool(x) for c, x in v.items() if c in CHECKS})
            elif k in cfg:
                cfg[k] = v
    cfg["tree_root"] = tree.SETTINGS["tree_root"]
    return cfg


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def corpus_files(repo, cfg):
    """Every corpus Lean file by repository path -> (sha256, Lean module name): the tree's files (the directories
    its layout excludes left out) and the maintained directories'."""
    out = {}
    root = (repo / cfg["tree_root"])
    if root.is_dir():
        skip = tree.layout(root).exclude             # the layout's own exclusions: tools, fixtures, history
        for p in sorted(root.rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            rel = p.relative_to(root).as_posix()
            if any(rel.startswith(e) for e in skip):
                continue
            out[p.relative_to(repo).as_posix()] = (sha_bytes(p.read_bytes()), tree.module_of(rel))
    for d in cfg["maintained_dirs"]:
        base = repo / d
        if base.is_dir():
            for p in sorted(base.rglob("*.lean")):
                rel = p.relative_to(repo).as_posix()
                out[rel] = (sha_bytes(p.read_bytes()), tree.module_of(rel))
    return out


def historical_files(repo, cfg):
    """Lean files under `historical_dirs` (inside or outside the corpus), by repository path."""
    out = set()
    for d in cfg.get("historical_dirs", []):
        base = pathlib.Path(repo) / d
        if base.is_dir():
            out |= {p.relative_to(repo).as_posix() for p in base.rglob("*.lean") if ".lake" not in p.parts}
    return sorted(out)


def excluded_files(repo, cfg):
    """Files the build leaves out on documented grounds (negative controls and history), by repository path."""
    p = repo / cfg["negative_controls"]
    if not p.is_file():
        return {}
    d = json.loads(p.read_text())
    out = {}
    prefix = cfg["tree_root"].rstrip("/") + "/"
    for key in ("controls", "history"):
        for row in d.get(key, []):              # a path under the tree, or with the tree's prefix written
            f = row["file"] if row["file"].startswith(prefix) else prefix + row["file"]
            out[f] = f"{key} in {cfg['negative_controls']}"
    return out


def name_parts(name):
    return tree.name_parts(name)


def namespace_of(name):
    """The namespace components of a declaration name (a private name's module prefix removed)."""
    parts = name_parts(name)
    if parts and parts[0] == "_private":
        try:
            parts = parts[parts.index("0", 1) + 1:]
        except ValueError:
            parts = parts[1:]
    return parts[:-1]


# -- the commission labels

def labels_rules(repo, cfg):
    """The identifier pattern and fixed names, read from its module's source (it has no importable API)."""
    p = repo / cfg["labels_tool"]
    if not p.is_file():
        return None, None
    tree_ = ast.parse(p.read_text())
    id_re, fixed = None, None
    for node in tree_.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            n = node.targets[0].id
            if n == "FIXED":
                fixed = ast.literal_eval(node.value)
            elif n == "ID_RE" and isinstance(node.value, ast.Call) and node.value.args:
                id_re = re.compile(ast.literal_eval(node.value.args[0]))
    return id_re, fixed


def compact(s):
    return re.sub(r"[-_\s«»]", "", s).upper()


class Labels:
    def __init__(self, labels, fixed):
        keys = {}
        for lab in list(labels) + list(fixed):
            keys.setdefault(compact(lab), lab)
        self.keys = sorted(keys.items(), key=lambda kv: (-len(kv[0]), kv[0]))

    def match(self, component):
        """The label a component carries, or None: equal to a label in any spelling, or beginning with one and
        continuing with something other than a digit."""
        c = compact(component)
        for k, lab in self.keys:
            if c.startswith(k) and (len(c) == len(k) or not c[len(k)].isdigit()):
                return lab
        return None


def load_labels(repo, cfg, files, accept_stale=False):
    """(Labels, inputs, None) or (None, inputs, reason the check could not run)."""
    path = repo / cfg["labels"]
    inputs = {"file": cfg["labels"]}
    if not path.is_file():
        return None, inputs, f"the labels file {cfg['labels']} is missing"
    raw = path.read_bytes()
    inputs["sha256"] = sha_bytes(raw)
    try:
        doc = json.loads(raw)
    except ValueError:
        return None, inputs, f"{cfg['labels']} is not JSON"
    inputs.update(generated_at=doc.get("generated_at"), count=doc.get("count"))
    id_re, fixed = labels_rules(repo, cfg)
    if id_re is None or fixed is None:
        return None, inputs, f"{cfg['labels_tool']} (the labels' schema and fixed names) is missing or unreadable"
    labels = doc.get("labels")
    if (doc.get("schema") != "CASCADE-COMMISSION-LABELS-1" or not isinstance(labels, list) or not labels
            or doc.get("count") != len(labels) or doc.get("fixed_names") != fixed
            or any(not isinstance(x, str) or not id_re.match(x) for x in labels)):
        return None, inputs, f"{cfg['labels']} is not a CASCADE-COMMISSION-LABELS-1 file with its fixed names"
    known = {compact(x) for x in labels}
    visible = {}
    top = repo / "COMMISSIONS"
    if top.is_dir():
        for p in sorted(top.iterdir()):
            if p.is_dir() and id_re.match(p.name):
                visible.setdefault(p.name, f"COMMISSIONS/{p.name}")
    for rel in files:
        parts = rel.split("/")
        for i, part in enumerate(parts[:-1]):
            if part == "COMMISSIONS" and id_re.match(parts[i + 1]):
                visible.setdefault(parts[i + 1], "/".join(parts[:i + 2]))
    unseen = sorted(x for x in visible if compact(x) not in known)
    inputs["commissions_seen"] = len(visible)
    if unseen and accept_stale:
        inputs["stale_accepted"] = unseen
        return Labels(sorted(set(labels) | set(unseen)), fixed), inputs, None
    if unseen:
        return None, inputs, (f"{cfg['labels']} (generated {doc.get('generated_at')}) is older than commission "
                              + ", ".join(f"{x} ({visible[x]})" for x in unseen)
                              + ": regenerate it with commission_labels.py write")
    return Labels(labels, fixed), inputs, None


# -- declaration facts: a dump or the record

def read_dump(dump):
    """Corpus and foundation declarations from a dump directory (`finder.py dump`).

    Returns {"corpus": {file: {"module", "state", "decls": [row]}}, "foundation": {...}, "identity": {...}}, where a
    row is {"name", "kind", "authored", "axioms" (list or None), "sorry", "deps"}."""
    dump = pathlib.Path(dump)
    index = json.loads((dump / "INDEX.json").read_text())
    out = {"corpus": {}, "foundation": {}, "identity": {
        "schema": index.get("schema"), "tool": index.get("tool"), "foundation": index.get("foundation"),
        "build_rows": (index.get("build") or {}).get("rows"), "maintained_sources": index.get("maintained_sources")}}
    for u in index["units"].values():
        side = "foundation" if u.get("tier") == "foundation" else "corpus"
        entry = {"module": u.get("module"), "state": u.get("state"), "decls": []}
        if u.get("state") == "ok" and u.get("dump"):
            for line in (dump / u["dump"]).read_text().splitlines():
                if not line.strip():
                    continue
                r = json.loads(line)
                own = r.get("own") or {}
                kind = own.get("kind") or ("generated" if r.get("auxiliary") else "authored")
                authored = kind != "generated"
                deps = set((r.get("type") or {}).get("c") or []) | set((r.get("value") or {}).get("c") or [])
                for b in r.get("bind") or []:
                    deps |= set((b.get("t") or {}).get("c") or [])
                entry["decls"].append({"name": r["name"], "kind": r.get("kind"), "authored": authored, "own": kind,
                                       "parent": own.get("parent") or r.get("parent"),
                                       "doc": bool(r.get("doc")), "axioms": r.get("axioms"), "sorry": bool(r.get("sorry")),
                                       "deps": sorted(deps - {r["name"]})})
        out[side][u["file"]] = entry
    return out


def dump_staleness(dump, cfg, build=None):
    """Why a dump does not describe the current sources; empty when it does: the tree's build receipt is complete
    for these sources, the dump was made from that build, and the maintained subjects' Lean is what it read."""
    dump = pathlib.Path(dump)
    build = pathlib.Path(build) if build else dump.parent / "build"
    why = []
    try:
        index = json.loads((dump / "INDEX.json").read_text())
    except (OSError, ValueError):
        return [f"{dump}/INDEX.json is missing or unreadable"]
    try:
        receipt, _ = tree.checked_build(REPO / cfg["tree_root"], build)
    except SystemExit as e:
        return [str(e)]
    if (index.get("build") or {}).get("rows") != receipt.get("rows"):
        why.append(f"the dump was not made from the build in {build}")
    try:
        import finder
        here = tree.digest_obj(tree.source_hashes(tree.REPO, finder.maintained_files()))
        if index.get("maintained_sources") != here:
            why.append("the maintained subjects' Lean changed since the dump")
    except ImportError:
        why.append("finder.py is not here to digest the maintained subjects' Lean")
    return why


def axiom_closure(facts):
    """name -> (transitive axioms, path to each): from the dump's `axioms` where present, otherwise from direct
    `sorry` and `axiom` declarations through the dependency lists."""
    rows = {}
    for side in ("corpus", "foundation"):
        for f, e in facts[side].items():
            for r in e["decls"]:
                rows[r["name"]] = r
    have_axioms = all(r.get("axioms") is not None for r in rows.values()) and rows
    direct = collections.defaultdict(set)
    if have_axioms:
        ax = {n: set(r["axioms"]) for n, r in rows.items()}
    else:
        for n, r in rows.items():
            if r["sorry"]:
                direct[n].add("sorryAx")
            if r["kind"] == "axiom":
                direct[n].add(n)
        rev = collections.defaultdict(set)
        for n, r in rows.items():
            for d in r["deps"]:
                rev[d].add(n)
        ax = collections.defaultdict(set)
        for n, xs in direct.items():
            for x in xs:
                todo, seen = [n], {n}
                while todo:
                    m = todo.pop()
                    ax[m].add(x)
                    for p in rev.get(m, ()):
                        if p not in seen:
                            seen.add(p); todo.append(p)
    return rows, ax, bool(have_axioms)


def dependency_path(rows, ax, start, axiom):
    """One shortest dependency path from `start` to where `axiom` enters: the axiom itself, or a declaration whose
    own dependencies (as far as the facts show) do not carry it."""
    prev, queue, seen = {start: None}, [start], {start}
    while queue:
        n = queue.pop(0)
        if n == axiom:
            break
        r = rows.get(n)
        nxt = [d for d in (r["deps"] if r else []) if d == axiom or axiom in ax.get(d, ())]
        if not nxt:
            break
        for d in nxt:
            if d not in seen:
                seen.add(d); prev[d] = n; queue.append(d)
    path, cur = [], n
    while cur is not None:
        path.append(cur); cur = prev[cur]
    path.reverse()
    if path[-1] != axiom:
        path.append(axiom)
    return path


def bad_axioms(facts):
    """{declaration: {non-standard axiom: one dependency path to it}} over the corpus, and where the axioms are from."""
    rows, ax, have = axiom_closure(facts)
    paths = {}
    for e in facts["corpus"].values():
        for r in e["decls"]:
            bad = sorted(set(ax.get(r["name"], ())) - STANDARD)
            if bad:
                paths[r["name"]] = {x: dependency_path(rows, ax, r["name"], x) for x in bad}
    return paths, "dump" if have else "sorry flags and axiom declarations (the dump has no per-declaration axioms)"


# -- the checks

def result(check, enforced):
    return {"check": check, "enforced": enforced, "execution": {"state": "completed"}, "coverage": {},
            "finding": {"count": 0, "items": []}, "action": None}


def could_not_run(res, reason):
    res["execution"] = {"state": "could not run", "reason": reason}
    return res


def coverage(files, facts, excluded):
    """Files whose declarations the facts examined, and those they did not, with the reason."""
    examined, unexamined, skipped = 0, {}, {}
    history = [(f.rsplit("/", 1)[0] + "/", f) for f, why in excluded.items() if why.startswith("history")]
    for f in files:
        e = facts["corpus"].get(f)
        behind = next((h for d, h in history if f.startswith(d)), None) if e and e["state"] == "blocked" else None
        if f in excluded:
            skipped[f] = excluded[f]
        elif behind:
            skipped[f] = f"blocked behind {behind}, history in the negative controls list"
        elif e and e["state"] == "ok":
            examined += 1
        else:
            unexamined[f] = e["state"] if e else "not in the facts"
    return {"files": len(files), "examined": examined, "excluded_on_documented_grounds": skipped,
            "unexamined": unexamined}


def check_axioms(facts, paths, cov, enforced):
    """sorry and the non-standard axioms, as two results."""
    out = {"sorry": result("sorry", enforced["sorry"]), "axioms": result("axioms", enforced["axioms"])}
    for res in out.values():
        res["coverage"] = {k: (len(v) if isinstance(v, dict) else v) for k, v in cov.items()}
        if cov["unexamined"]:
            res["execution"] = {"state": "incomplete", "reason": f"{len(cov['unexamined'])} corpus file(s) did not "
                                f"compile or are not in the facts, so their declarations were not examined",
                                "unexamined": dict(sorted(cov["unexamined"].items())[:50])}
    for f, e in sorted(facts["corpus"].items()):
        for r in e["decls"]:
            if not r["authored"] or r["name"] not in paths:
                continue
            for axiom, path in sorted(paths[r["name"]].items()):
                which = "sorry" if axiom == "sorryAx" else "axioms"
                out[which]["finding"]["items"].append({"declaration": r["name"], "file": f, "axiom": axiom,
                                                       "path": path})
    for res in out.values():
        res["finding"]["count"] = len(res["finding"]["items"])
    return out


def check_duplicates(files, facts, have_facts, enforced):
    res = result("duplicates", enforced)
    items = []
    by_module = collections.defaultdict(list)
    for f, (_, module) in files.items():
        by_module[module.casefold()].append(f)
    for m, fs in sorted(by_module.items()):
        if len(fs) > 1:
            items.append({"kind": "module with more than one file", "module": files[fs[0]][1], "files": sorted(fs)})
    if have_facts:
        homes = collections.defaultdict(set)
        for f, e in facts["corpus"].items():
            for r in e["decls"]:
                if r["authored"]:
                    homes[r["name"]].add(f)
        for f, e in facts["foundation"].items():
            for r in e["decls"]:
                if r["name"] in homes:
                    homes[r["name"]].add(f)
        for n, fs in sorted(homes.items()):
            if len(fs) > 1:
                items.append({"kind": "declaration with more than one home", "declaration": n, "files": sorted(fs)})
    res["finding"] = {"count": len(items), "items": items}
    return res


def final_name_check_fn():
    """`relocate.final_name_check`, or None when engineer `relocate`'s module does not provide it here."""
    try:
        import relocate
    except ImportError:
        return None
    return getattr(relocate, "final_name_check", None)


def check_final_names(repo, cfg, files, facts, enforced, fn=None, plan=None):
    res = result("final_names", enforced)
    fn = fn or final_name_check_fn()
    if fn is None:
        return could_not_run(res, "relocate.final_name_check is not available in CascadeMemory/consolidation")
    if plan is None:
        p = repo / cfg["foundation_plan"]
        if not p.is_file():
            return could_not_run(res, f"the foundation's σ plan {cfg['foundation_plan']} is missing")
        plan = json.loads(p.read_text())
    def rows(side):
        return [{"name": r["name"], "module": e["module"], "own": r.get("own") or "authored", "parent": r.get("parent"),
                 "private": r["name"].startswith("_private."), "kind": r.get("kind"), "file": f}
                for f, e in sorted(facts[side].items()) for r in e["decls"]]
    found = fn(rows("corpus"), rows("foundation"), plan)
    items = list(found.get("problems", [])) if isinstance(found, dict) else list(found or [])
    res["coverage"] = {"corpus_declarations": sum(len(e["decls"]) for e in facts["corpus"].values()),
                       "foundation_declarations": sum(len(e["decls"]) for e in facts["foundation"].values())}
    res["finding"] = {"count": len(items), "items": items}
    return res


def historical(f, cfg):
    """The `historical_dirs` entry holding repository path f, or None (identified material, never renamed)."""
    return next((d for d in cfg.get("historical_dirs", []) if f.startswith(d.rstrip("/") + "/")), None)


def label_findings(labels, files, facts, cfg):
    """(module-path findings, namespace findings, role-word leads).  Files under `historical_dirs` are left out:
    `historical_labels` lists them."""
    mods, spaces, leads = [], [], collections.defaultdict(set)
    roles = {w.casefold() for w in cfg.get("role_words", [])}
    files = [f for f in files if not historical(f, cfg)]
    if facts:
        facts = {**facts, "corpus": {f: e for f, e in facts.get("corpus", {}).items() if not historical(f, cfg)}}
    for f in sorted(files):
        for comp in pathlib.PurePosixPath(f).with_suffix("").parts:
            lab = labels.match(comp)
            if lab:
                mods.append({"label": lab, "component": comp, "file": f})
            elif any(comp.casefold().startswith(w) for w in roles):
                leads[comp].add(f)
    seen = set()
    for f, e in sorted((facts or {}).get("corpus", {}).items()):
        for r in e["decls"]:
            if not r["authored"]:
                continue
            ns = namespace_of(r["name"])
            for i, comp in enumerate(ns):
                lab = labels.match(comp)
                key = (".".join(ns[:i + 1]), f)
                if lab and key not in seen:
                    seen.add(key)
                    spaces.append({"label": lab, "component": comp, "namespace": key[0], "file": f})
                elif not lab and any(comp.casefold().startswith(w) for w in roles):
                    leads[comp].add(f)
    return mods, spaces, {k: sorted(v) for k, v in sorted(leads.items())}


def historical_labels(labels, files, cfg):
    """Labelled module paths inside `historical_dirs`, per directory: identified, reported, never refused."""
    out = collections.defaultdict(int)
    for f in files:
        d = historical(f, cfg)
        if d and any(labels.match(c) for c in pathlib.PurePosixPath(f).with_suffix("").parts):
            out[d] += 1
    return dict(sorted(out.items()))


def check_labels(labels, why, files, facts, have_facts, cfg, enforced, historical=None):
    res = result("labels", enforced)
    if labels is None:
        return could_not_run(res, why)
    mods, spaces, leads = label_findings(labels, files, facts if have_facts else None, cfg)
    res["finding"] = {"count": len(mods) + len(spaces), "items": mods + spaces,
                      "module_paths": len(mods), "namespaces": len(spaces),
                      "lexicographer_leads": {k: len(v) for k, v in leads.items()},
                      "historical": historical_labels(labels, historical or files, cfg)}
    res["coverage"] = {"files": len(files), "namespaces_examined": have_facts}
    if not have_facts:
        res["execution"] = {"state": "incomplete", "reason": "module paths checked; namespaces need the facts"}
    return res


# -- the words of a Lean file

WORDS = re.compile(r"""--(?P<line>[^\n]*) | (?P<block>/-) | «[^»\n]*» | r(?P<h>\#*)"(?P<raw>.*?)"(?P=h)
                       | "(?P<string>(?:\\.|[^"\\])*)" | (?<![\w'!?])'(?:\\[^\n']+|[^\\\n]|\\')'""", re.S | re.X)
ATTRIBUTE = r"@\[(?:[^\[\]]|\[(?:[^\[\]]|\[[^\[\]]*\])*\])*\]"
DOCUMENTED = re.compile(rf"(?:\0|(?=@\[[^\]\0]*\0){ATTRIBUTE})(?:\s|{ATTRIBUTE}|(?:private|protected|public|noncomputable|nonrec|"
                        r"scoped|local|unsafe|meta)\b)*(?:theorem|lemma|add_decl_doc)\s+([^\s:({\[]+)")


def words(text):
    """[(kind, line, words)] of a Lean text's header, gloss, comment and string literals, and the code left without
    them: each a run of spaces of its length, a gloss's beginning with NUL."""
    out, code, at = [], [], 0
    while m := WORDS.search(text, at):
        end, kind = m.end(), None
        if m["block"]:
            depth = 1
            while depth and (n := re.compile(r"/-|-/").search(text, end)):
                depth, end = depth + (1 if n[0] == "/-" else -1), n.end()
            end = len(text) if depth else end
            body = text[m.start() + 2:end - (0 if depth else 2)]
            kind = {"!": "header", "-": "gloss"}.get(body[:1], "comment")
            body = body[1:] if kind != "comment" else body
        elif m["line"] is not None:
            kind, body = "comment", m["line"]
        elif m["string"] is not None or m["raw"] is not None:
            kind, body = "string", m["string"] if m["raw"] is None else m["raw"]
        code.append(text[at:m.start()] + (("\0" if kind == "gloss" else " ") + " " * (end - m.start() - 1) if kind else m[0]))
        if kind and body.strip():
            out.append((kind, text.count("\n", 0, m.start()) + 1, " ".join(body.split())))
        at = end
    return out, "".join(code) + text[at:]


def check_theorem_docs(repo, files, facts, enforced):
    res = result("theorem_docs", enforced)
    items = {}
    for f in files:
        for name in DOCUMENTED.findall(words((repo / f).read_text(encoding="utf-8"))[1]):
            items[f, name.split(".")[-1]] = {"declaration": name, "file": f}
    for f, e in (facts or {"corpus": {}})["corpus"].items():
        for r in e["decls"]:
            if r["kind"] == "theorem" and r["authored"] and r["doc"]:
                items[f, name_parts(r["name"])[-1]] = {"declaration": r["name"], "file": f}
    res["finding"] = {"count": len(items), "items": [items[k] for k in sorted(items)]}
    res["coverage"] = {"files": len(files), "compiled_docstrings_examined": facts is not None}
    return res


def new_prose(repo, cfg, base):
    """[(file, line, kind, words)] in the corpus files a change touches that no file it touches had at `base`."""
    def git(*args):
        return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout
    before, changed = set(), git("diff", "--name-only", "--no-renames", "-z", base, "--", "*.lean").split("\0")[:-1]
    had = set(git("ls-tree", "-r", "-z", "--name-only", base).split("\0"))
    for f in changed:
        if f in had:
            before |= {w for _, _, w in words(git("show", f"{base}:{f}"))[0]}
    corpus = corpus_files(repo, cfg)
    return [(f, line, kind, w) for f in changed if f in corpus
            for kind, line, w in words((repo / f).read_text(encoding="utf-8"))[0]
            if w not in before and (kind != "string" or " " in w)]


ACTION = {
    "sorry": "prove or withdraw the declaration (its investigator, under the commission that owns it)",
    "axioms": "remove the dependency on the axiom, or withdraw the declaration (its investigator)",
    "duplicates": "give the declaration or module one home with the relocation mechanism (the lead)",
    "final_names": "rename the corpus side with the relocation mechanism, or change the σ plan (the lead)",
    "labels": "rename the component with the relocation mechanism (the Lexicographer, authorized by the lead)",
    "theorem_docs": "delete the docstring (its investigator)",
}


def run(repo=REPO, cfg=None, dump=None, enforce_all=False, final_fn=None, plan=None, check_dump=True,
        accept_stale_labels=False):
    cfg = cfg or settings()
    repo = pathlib.Path(repo)
    enforced = {c: enforce_all or cfg["enforce"].get(c, False) for c in CHECKS}
    files = corpus_files(repo, cfg)
    excluded = excluded_files(repo, cfg)
    inputs = {"tree_root": cfg["tree_root"], "maintained_dirs": cfg["maintained_dirs"], "files": len(files),
              "sources_sha256": sha_bytes("\n".join(f"{f} {s}" for f, (s, _) in sorted(files.items())).encode()),
              "tools": {"integrity.py": tree.file_sha(pathlib.Path(__file__))},
              "settings_sha256": sha_bytes(json.dumps(cfg, sort_keys=True).encode())}
    facts, paths, why_facts = None, {}, None
    stale_dump = dump_staleness(dump, cfg) if dump and check_dump else []
    if dump and stale_dump:
        why_facts = "the dump is not current: " + "; ".join(stale_dump)
    elif dump:
        facts = read_dump(dump)
        paths, axioms_from = bad_axioms(facts)
        inputs["facts"] = {"from": "dump", "dump": str(dump), **facts["identity"], "axioms_from": axioms_from}
    have = facts is not None
    labels, linputs, why_labels = load_labels(repo, cfg, files, accept_stale_labels)
    inputs["labels"] = linputs
    out = {}
    def undecided(c):
        res = result(c, enforced[c])
        return could_not_run(res, why_facts) if dump else {**res, "execution": {"state": LEFT}}
    if have:
        out.update(check_axioms(facts, paths, coverage(files, facts, excluded), enforced))
    else:
        out.update({c: undecided(c) for c in ("sorry", "axioms")})
    out["duplicates"] = check_duplicates(files, facts, have, enforced["duplicates"])
    if dump and not have:
        out["duplicates"]["execution"] = {"state": "incomplete", "reason": "module files checked; declaration "
                                          f"homes need the facts ({why_facts})"}
    out["final_names"] = (check_final_names(repo, cfg, files, facts, enforced["final_names"], final_fn, plan)
                          if have else undecided("final_names"))
    out["labels"] = check_labels(labels, why_labels, files, facts, have, cfg, enforced["labels"],
                                 historical_files(repo, cfg))
    out["theorem_docs"] = check_theorem_docs(repo, files, facts, enforced["theorem_docs"])
    if dump and not have:
        out["theorem_docs"]["execution"] = {"state": "incomplete", "reason": f"files checked; {why_facts}"}
    if not dump:
        for c in ("duplicates", "labels"):
            if out[c]["execution"]["state"] != "could not run":
                out[c]["execution"] = {"state": "completed", "reason": "module paths; declarations are " + LEFT}
    failed = []
    for c, res in out.items():
        ran = res["execution"]["state"] in ("completed", LEFT)
        found = res["finding"]["count"] > 0
        res["action"] = ("none" if ran and not found else
                         ACTION[c] if found else "make the inputs current and run the check again (the lead)")
        if res["enforced"] and (found or not ran):
            failed.append(c)
    enforced_now = [c for c, res in out.items() if res["enforced"]]
    verdict = ("fail" if failed else "pass" if len(enforced_now) == len(out) else
               "report only: no check is enforced" if not enforced_now else
               f"pass ({', '.join(enforced_now)} enforced; the others reported)")
    if not dump and not failed:
        verdict = "nothing refused by the files alone; declarations are " + LEFT
    return {"schema": SCHEMA, "inputs": inputs, "checks": out, "failed": failed, "verdict": verdict}


def human(r, limit=5):
    lines = []
    for c, res in r["checks"].items():
        ex, fd = res["execution"], res["finding"]
        mode = "enforced" if res["enforced"] else "reported"
        state = ex["state"] + (f" ({ex['reason']})" if ex.get("reason") else "")
        lines.append(f"{c} [{mode}]: {state}; {fd['count']} found")
        for it in fd["items"][:limit]:
            if c in ("sorry", "axioms"):
                lines.append(f"  {it['declaration']} depends on {it['axiom']}: " + " -> ".join(it["path"]))
            elif c == "labels":
                lines.append(f"  {it['file']}: component '{it['component']}' is commission label {it['label']}"
                             + (f" (namespace {it['namespace']})" if "namespace" in it else ""))
            else:
                lines.append("  " + json.dumps(it, ensure_ascii=False)[:300])
        if fd["count"] > limit:
            lines.append(f"  ... and {fd['count'] - limit} more")
        if c == "labels" and fd.get("historical"):
            lines.append("  historical material, identified and not refused: "
                         + ", ".join(f"{d} {n}" for d, n in fd["historical"].items()))
    if r["failed"]:
        lines.append("VERDICT: FAIL (" + ", ".join(r["failed"]) + ")")
    else:
        lines.append("VERDICT: " + r["verdict"])
    return "\n".join(lines)


def label_report(r):
    """Every offending module path and namespace, grouped by label (the reorganization's list)."""
    res = r["checks"]["labels"]
    groups = collections.defaultdict(lambda: {"module_paths": set(), "namespaces": set()})
    for it in res["finding"]["items"]:
        if "namespace" in it:
            groups[it["label"]]["namespaces"].add(it["namespace"])
        else:
            parts = pathlib.PurePosixPath(it["file"]).with_suffix("").parts
            i = parts.index(it["component"])
            groups[it["label"]]["module_paths"].add("/".join(parts[:i + 1]))
    return {"execution": res["execution"], "labels": {k: {"module_paths": sorted(v["module_paths"]),
                                                          "namespaces": sorted(v["namespaces"])}
                                                      for k, v in sorted(groups.items())}}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("check", "labels"):
        p = sub.add_parser(name)
        p.add_argument("--dump"); p.add_argument("--json", action="store_true")
        p.add_argument("--enforce", action="store_true"); p.add_argument("--report-out")
        if name == "labels":
            p.add_argument("--accept-stale-labels", action="store_true",
                           help="list labelled components even when the labels file is stale, adding the commissions "
                                "it lacks (a listing for the reorganization, never a check result)")
    p = sub.add_parser("prose")
    p.add_argument("--base", required=True)
    a = ap.parse_args(argv)
    cfg = settings()
    if a.cmd == "prose":
        new = new_prose(REPO, cfg, a.base)
        print(f"### Words this change adds to the corpus ({len(new)})\n\nA gloss fixes a reference, a convention or a "
              "misleading term. None says how the mathematics was found, tried or left.\n")
        for f, line, kind, w in new:
            print(f"- `{f}:{line}` {kind}: {w}")
        return 0
    r = run(cfg=cfg, dump=a.dump, enforce_all=a.enforce,
            accept_stale_labels=getattr(a, "accept_stale_labels", False))
    if r["inputs"]["labels"].get("stale_accepted"):
        r["checks"]["labels"]["execution"] = {"state": "could not run", "reason": "listing only: the labels file "
                                              "lacks " + ", ".join(r["inputs"]["labels"]["stale_accepted"])}
        r["failed"] = sorted(set(r["failed"]) | ({"labels"} if r["checks"]["labels"]["enforced"] else set()))
    rep = label_report(r) if a.cmd == "labels" else r
    if a.report_out:
        pathlib.Path(a.report_out).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(a.report_out).write_text(json.dumps({"check": r, "labels": label_report(r)}, indent=1,
                                                         ensure_ascii=False) + "\n")
    if a.json:
        print(json.dumps(rep, indent=1, ensure_ascii=False))
    elif a.cmd == "labels":
        for lab, g in rep["labels"].items():
            print(f"{lab}: {len(g['module_paths'])} module path(s), {len(g['namespaces'])} namespace(s)")
        print("VERDICT: " + ("could not run: " + r["checks"]["labels"]["execution"].get("reason", "")
                             if r["checks"]["labels"]["execution"]["state"] == "could not run" else
                             f"{r['checks']['labels']['finding']['count']} labelled component(s)"))
    else:
        print(human(r))
    return 1 if r["failed"] else 0


if __name__ == "__main__":
    sys.exit(main())
