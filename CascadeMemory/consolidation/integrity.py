#!/usr/bin/env python3
"""The corpus integrity checks of DESIGN §6, over the whole research Lean corpus (CE-38 step 6).

    integrity.py check [--dump DIR] [--record FILE] [--enforce] [--json] [--report-out FILE]
                                     run every check; without --dump the facts come from the checked-in record
                                     (no Lean needed), with --dump from a fresh dump of the current sources
    integrity.py record --dump DIR [--out FILE]
                                     write the checked-in record from a dump that is current for these sources
    integrity.py labels [--json]     the commission-label report alone: every offending module path and namespace,
                                     grouped by label

`memory.py check corpus` runs `check`.  The corpus is the consolidation tree (`tree_root` in the consolidation
settings, so the check follows the reorganization) and the maintained subjects' directories (`maintained_dirs` in
`integrity.json`).  Five checks:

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
               something other than a digit (`ci/commission-labels.json` plus COMMISSIONS and RECOVERIES)

Each check is enforced or reported, per `enforce` in `integrity.json` (`--enforce` enforces all of them).  A
reported check never fails the run; an enforced check fails it when it finds something or could not run.  A check
that could not run (missing or stale record or dump, a labels file older than a commission the check can see, the
plan or `relocate.final_name_check` absent) is never a pass (decision 72; Release rule 1).

Where the facts come from.  Module paths are read from the files themselves, so the label check on module paths and
the module half of `duplicates` always run without Lean.  Declarations, their modules and their transitive axioms
come from a dump (`finder.py dump`: Lean, on the research server) or from the checked-in record that `record` writes
from such a dump.  The record holds every corpus file's sha256 and the tool digests it was made with; a file whose
text differs, a file missing from it, or a changed extractor makes it stale, and every declaration check is then
*could not run*.  Reading the record decides sorry, axioms, duplicates, final names and namespace labels without
Lean; the Lean-backed run (`--dump`) re-derives them, and with `--record` refuses a record that differs.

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
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

REPO = tree.REPO
SCHEMA = "CASCADE-CORPUS-INTEGRITY-1"
RECORD_SCHEMA = "CASCADE-CORPUS-INTEGRITY-RECORD-1"
STANDARD = frozenset({"propext", "Classical.choice", "Quot.sound"})
CHECKS = ("sorry", "axioms", "duplicates", "final_names", "labels")
SETTINGS_FILE = HERE / "integrity.json"
DEFAULTS = {
    "maintained_dirs": ["CascadeMemory/Corpus", "CascadeMemory/Inherited", "CascadeMemory/bridges"],
    "labels": "ci/commission-labels.json",
    "labels_tool": "CascadeServer/research/commission_labels.py",
    "foundation_plan": "CascadeMemory/consolidation/foundation-plan.json",
    "record": "CascadeMemory/consolidation/integrity.record.json",
    "negative_controls": "CascadeMemory/consolidation/negative_controls.json",
    "role_words": [],
    "enforce": {c: False for c in CHECKS},
}
RECORD_TOOLS = ("Dump.lean", "tree.py")     # what a record's content depends on, beside RECORD_FORMAT
RECORD_FORMAT = 1                          # bump whenever make_record or read_dump changes what a record holds
SHARD_BYTES = 1_500_000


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
    """Every corpus Lean file by repository path -> (sha256, Lean module name)."""
    out = {}
    root = (repo / cfg["tree_root"])
    if root.is_dir():
        for p in sorted(root.rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            rel = p.relative_to(root).as_posix()
            out[p.relative_to(repo).as_posix()] = (sha_bytes(p.read_bytes()), tree.module_of(rel))
    for d in cfg["maintained_dirs"]:
        base = repo / d
        if base.is_dir():
            for p in sorted(base.rglob("*.lean")):
                rel = p.relative_to(repo).as_posix()
                out[rel] = (sha_bytes(p.read_bytes()), tree.module_of(rel))
    return out


def excluded_files(repo, cfg):
    """Files the build leaves out on documented grounds (negative controls and history), by repository path."""
    p = repo / cfg["negative_controls"]
    if not p.is_file():
        return {}
    d = json.loads(p.read_text())
    out = {}
    for key in ("controls", "history"):
        for row in d.get(key, []):
            out[f"{cfg['tree_root'].rstrip('/')}/{row['file']}"] = f"{key} in {cfg['negative_controls']}"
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
    """CE-37's identifier pattern and fixed names, read from its module's source (it has no importable API)."""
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
                authored = (own.get("kind") != "generated") if own else not r.get("auxiliary")
                deps = set((r.get("type") or {}).get("c") or []) | set((r.get("value") or {}).get("c") or [])
                for b in r.get("bind") or []:
                    deps |= set((b.get("t") or {}).get("c") or [])
                entry["decls"].append({"name": r["name"], "kind": r.get("kind"), "authored": authored,
                                       "axioms": r.get("axioms"), "sorry": bool(r.get("sorry")),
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


def tool_digests():
    out = {n: tree.file_sha(HERE / n) for n in RECORD_TOOLS if (HERE / n).is_file()}
    out["record_format"] = RECORD_FORMAT
    return out


def make_record(facts, files):
    rows, ax, have_axioms = axiom_closure(facts)
    corpus = {}
    for f, (sha, module) in sorted(files.items()):
        e = facts["corpus"].get(f)
        entry = {"sha256": sha, "module": module, "state": e["state"] if e else "absent"}
        if e:
            entry["decls"] = []
            for r in e["decls"]:
                bad = sorted(set(ax.get(r["name"], ())) - STANDARD)
                row = [r["name"], r["kind"], 1 if r["authored"] else 0]
                if bad:
                    row.append({x: dependency_path(rows, ax, r["name"], x) for x in bad})
                entry["decls"].append(row)
        corpus[f] = entry
    foundation = {f: {"module": e["module"], "names": [r["name"] for r in e["decls"]]}
                  for f, e in sorted(facts["foundation"].items())}
    return {"schema": RECORD_SCHEMA, "dump": facts["identity"], "axioms_from": "dump" if have_axioms else
            "sorry flags and axiom declarations (the dump has no per-declaration axioms)",
            "tools": tool_digests(), "corpus": corpus, "foundation": foundation}


def write_record(record, out):
    """The record as one file, or as shards `NAME.NNN.json` listed in `NAME` when larger than the Lab reads."""
    out = pathlib.Path(out)
    text = json.dumps(record, sort_keys=True, separators=(",", ":"))
    for old in out.parent.glob(out.stem + ".[0-9][0-9][0-9].json"):
        old.unlink()
    if len(text) <= SHARD_BYTES:
        out.write_text(text + "\n")
        return [out]
    head = {k: v for k, v in record.items() if k not in ("corpus", "foundation")}
    shards, cur, size, written = [], {"corpus": {}, "foundation": {}}, 0, []
    for side in ("corpus", "foundation"):
        for f, e in record[side].items():
            n = len(json.dumps({f: e}, sort_keys=True, separators=(",", ":")))
            if size and size + n > SHARD_BYTES:
                shards.append(cur); cur, size = {"corpus": {}, "foundation": {}}, 0
            cur[side][f] = e; size += n
    shards.append(cur)
    names = []
    for i, s in enumerate(shards):
        p = out.parent / f"{out.stem}.{i:03d}.json"
        b = (json.dumps(s, sort_keys=True, separators=(",", ":")) + "\n").encode()
        p.write_bytes(b); written.append(p)
        names.append({"file": p.name, "sha256": sha_bytes(b)})
    head["shards"] = names
    out.write_text(json.dumps(head, sort_keys=True, indent=1) + "\n")
    return [out] + written


def read_record(path):
    """(record, None) or (None, reason)."""
    path = pathlib.Path(path)
    if not path.is_file():
        return None, f"the record {path.name} is missing: run `integrity.py record --dump DIR` where Lean is"
    rec = json.loads(path.read_text())
    if rec.get("schema") != RECORD_SCHEMA:
        return None, f"{path.name} is not a {RECORD_SCHEMA} record"
    if "shards" in rec:
        rec.setdefault("corpus", {}); rec.setdefault("foundation", {})
        for s in rec["shards"]:
            p = path.parent / s["file"]
            if not p.is_file() or sha_bytes(p.read_bytes()) != s["sha256"]:
                return None, f"record shard {s['file']} is missing or is not the one {path.name} lists"
            part = json.loads(p.read_text())
            rec["corpus"].update(part["corpus"]); rec["foundation"].update(part["foundation"])
    return rec, None


def record_staleness(rec, files):
    """Why the record does not describe these sources and tools; empty when it does."""
    why = []
    tools = tool_digests()
    changed = sorted(n for n in tools if rec.get("tools", {}).get(n) != tools.get(n))
    if changed:
        why.append(f"made with other versions of {', '.join(changed)}")
    rc = rec.get("corpus", {})
    differ = sorted(f for f in files if f in rc and rc[f]["sha256"] != files[f][0])
    new = sorted(f for f in files if f not in rc)
    gone = sorted(f for f in rc if f not in files)
    for what, fs in (("changed since", differ), ("not in", new), ("gone but still in", gone)):
        if fs:
            why.append(f"{len(fs)} file(s) {what} the record (first: {fs[0]})")
    return why


def facts_from_record(rec):
    facts = {"corpus": {}, "foundation": {}, "identity": rec.get("dump", {})}
    paths = {}
    for f, e in rec["corpus"].items():
        entry = {"module": e["module"], "state": e["state"], "decls": []}
        for row in e.get("decls", []):
            entry["decls"].append({"name": row[0], "kind": row[1], "authored": bool(row[2])})
            if len(row) > 3:
                paths[row[0]] = row[3]
        facts["corpus"][f] = entry
    for f, e in rec["foundation"].items():
        facts["foundation"][f] = {"module": e["module"], "state": "ok",
                                  "decls": [{"name": n, "kind": None, "authored": True} for n in e["names"]]}
    return facts, paths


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
    corpus = {"modules": [{"module": m, "file": f} for f, (_, m) in sorted(files.items())],
              "declarations": [{"name": r["name"], "module": e["module"], "file": f}
                               for f, e in sorted(facts["corpus"].items()) for r in e["decls"]]}
    foundation = {"modules": [{"module": e["module"], "file": f} for f, e in sorted(facts["foundation"].items())],
                  "declarations": [{"name": r["name"], "module": e["module"], "file": f}
                                   for f, e in sorted(facts["foundation"].items()) for r in e["decls"]]}
    found = fn(corpus, foundation, plan)
    if isinstance(found, dict):
        if found.get("execution", {}).get("state") not in (None, "completed"):
            return could_not_run(res, f"final_name_check: {found['execution']}")
        found = found.get("collisions", [])
    items = list(found or [])
    res["finding"] = {"count": len(items), "items": items}
    return res


def label_findings(labels, files, facts, cfg):
    """(module-path findings, namespace findings, role-word leads)."""
    mods, spaces, leads = [], [], collections.defaultdict(set)
    roles = {w.casefold() for w in cfg.get("role_words", [])}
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


def check_labels(labels, why, files, facts, have_facts, cfg, enforced):
    res = result("labels", enforced)
    if labels is None:
        return could_not_run(res, why)
    mods, spaces, leads = label_findings(labels, files, facts if have_facts else None, cfg)
    res["finding"] = {"count": len(mods) + len(spaces), "items": mods + spaces,
                      "module_paths": len(mods), "namespaces": len(spaces),
                      "lexicographer_leads": {k: len(v) for k, v in leads.items()}}
    res["coverage"] = {"files": len(files), "namespaces_examined": have_facts}
    if not have_facts:
        res["execution"] = {"state": "incomplete", "reason": "module paths checked; namespaces need the facts"}
    return res


ACTION = {
    "sorry": "prove or withdraw the declaration (its investigator, under the commission that owns it)",
    "axioms": "remove the dependency on the axiom, or withdraw the declaration (its investigator)",
    "duplicates": "give the declaration or module one home with the relocation mechanism (the lead)",
    "final_names": "rename the corpus side with the relocation mechanism, or change the σ plan (the lead)",
    "labels": "rename the component with the relocation mechanism (the Lexicographer, authorized by the lead)",
}


def run(repo=REPO, cfg=None, dump=None, record=None, enforce_all=False, final_fn=None, plan=None, compare=False,
        check_dump=True, accept_stale_labels=False):
    cfg = cfg or settings()
    repo = pathlib.Path(repo)
    enforced = {c: enforce_all or cfg["enforce"].get(c, False) for c in CHECKS}
    files = corpus_files(repo, cfg)
    excluded = excluded_files(repo, cfg)
    record = pathlib.Path(record) if record else repo / cfg["record"]
    inputs = {"tree_root": cfg["tree_root"], "maintained_dirs": cfg["maintained_dirs"], "files": len(files),
              "sources_sha256": sha_bytes("\n".join(f"{f} {s}" for f, (s, _) in sorted(files.items())).encode()),
              "tools": {**tool_digests(), "integrity.py": tree.file_sha(pathlib.Path(__file__))},
              "settings_sha256": sha_bytes(json.dumps(cfg, sort_keys=True).encode())}
    facts, paths, why_facts = None, {}, None
    stale_dump = dump_staleness(dump, cfg) if dump and check_dump else []
    if dump and stale_dump:
        why_facts = "the dump is not current: " + "; ".join(stale_dump)
    elif dump:
        facts = read_dump(dump)
        inputs["facts"] = {"from": "dump", "dump": str(dump), **facts["identity"]}
        rec = make_record(facts, files)
        inputs["facts"]["axioms_from"] = rec["axioms_from"]
        _, paths = facts_from_record(rec)
        if compare:
            old, why = read_record(record)
            inputs["record_compared"] = record.name
            if why or {k: old[k] for k in ("corpus", "foundation")} != {k: rec[k] for k in ("corpus", "foundation")}:
                why_facts = why or f"the checked-in record {record.name} is not what this dump gives: regenerate it"
    else:
        rec, why = read_record(record)
        if why:
            why_facts = why
        else:
            stale = record_staleness(rec, files)
            inputs["facts"] = {"from": "record", "record": cfg["record"], "dump": rec.get("dump"),
                               "axioms_from": rec.get("axioms_from")}
            if stale:
                why_facts = f"the record {record.name} is stale: " + "; ".join(stale)
            else:
                facts, paths = facts_from_record(rec)
    have = facts is not None and why_facts is None
    labels, linputs, why_labels = load_labels(repo, cfg, files, accept_stale_labels)
    inputs["labels"] = linputs
    out = {}
    if have:
        out.update(check_axioms(facts, paths, coverage(files, facts, excluded), enforced))
    else:
        for c in ("sorry", "axioms"):
            out[c] = could_not_run(result(c, enforced[c]), why_facts)
    out["duplicates"] = check_duplicates(files, facts, have, enforced["duplicates"])
    if not have:
        out["duplicates"]["execution"] = {"state": "incomplete", "reason": "module files checked; declaration "
                                          f"homes need the facts ({why_facts})"}
    out["final_names"] = (check_final_names(repo, cfg, files, facts, enforced["final_names"], final_fn, plan)
                          if have else could_not_run(result("final_names", enforced["final_names"]), why_facts))
    out["labels"] = check_labels(labels, why_labels, files, facts, have, cfg, enforced["labels"])
    failed = []
    for c, res in out.items():
        ran = res["execution"]["state"] == "completed"
        found = res["finding"]["count"] > 0
        res["action"] = ("none" if ran and not found else
                         ACTION[c] if found else "make the inputs current and run the check again (the lead)")
        if res["enforced"] and (found or not ran):
            failed.append(c)
    enforced_now = [c for c, res in out.items() if res["enforced"]]
    verdict = ("fail" if failed else "pass" if len(enforced_now) == len(out) else
               "report only: no check is enforced" if not enforced_now else
               f"pass ({', '.join(enforced_now)} enforced; the others reported)")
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
        p.add_argument("--dump"); p.add_argument("--record"); p.add_argument("--json", action="store_true")
        p.add_argument("--enforce", action="store_true"); p.add_argument("--report-out")
        if name == "labels":
            p.add_argument("--accept-stale-labels", action="store_true",
                           help="list labelled components even when the labels file is stale, adding the commissions "
                                "it lacks (a listing for the reorganization, never a check result)")
        p.add_argument("--compare-record", action="store_true",
                       help="with --dump: refuse a checked-in record that differs from what the dump gives")
    p = sub.add_parser("record")
    p.add_argument("--dump", required=True); p.add_argument("--out")
    p.add_argument("--build", help="the tree build the dump was made from (default: beside the dump)")
    a = ap.parse_args(argv)
    cfg = settings()
    if a.cmd == "record":
        files = corpus_files(REPO, cfg)
        stale = dump_staleness(a.dump, cfg, a.build)
        if stale:
            print("record not written: the dump is not current: " + "; ".join(stale), file=sys.stderr)
            return 1
        facts = read_dump(a.dump)
        dumped = {f for f in facts["corpus"]}
        missing = sorted(set(files) - dumped - set(excluded_files(REPO, cfg)))
        rec = make_record(facts, files)
        written = write_record(rec, a.out or REPO / cfg["record"])
        print(f"record: {len(files)} corpus files, {sum(len(e.get('decls', [])) for e in rec['corpus'].values())} "
              f"declarations, {len(rec['foundation'])} foundation modules -> "
              + ", ".join(str(p.relative_to(REPO)) if p.is_relative_to(REPO) else str(p) for p in written))
        if missing:
            print(f"note: {len(missing)} corpus file(s) have no unit in the dump (first: {missing[0]})")
        return 0
    r = run(cfg=cfg, dump=a.dump, record=a.record, enforce_all=a.enforce, compare=a.compare_record,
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
