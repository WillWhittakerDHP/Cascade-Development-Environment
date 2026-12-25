#!/usr/bin/env python3
"""Bring a workspace up to the corpus head, when its investigator asks.

    sync.py plan --pin DIR --target DIR --files F.lean … [--deleted F.lean …] [--json]
    sync.py assess --pin DIR --files F.lean … [--deleted F.lean …]
    sync.py apply --plan ID --pin DIR --target DIR
    sync.py trace --files F.lean …                              what they declare, for searching this workspace alone

`DIR` is the reading of a revision that the server keeps (`reading.json.gz`, from `assess.py published`): the workspace's pin, and the revision to come up to.  `--files` are the .lean files the workspace has
changed since its pin.  Only they are elaborated, with what they import; everything else is read from the pin.

`plan` changes nothing.  It finds what became of each declaration since the pin, and says what it would rewrite in those files, and what it cannot:
a name since used for something else, a declaration changed or removed, a declaration both sides changed, a new name
main has taken.  `apply` follows a plan after the gateway has merged the target into the working tree: it rewrites the
sites, elaborates the files again and compares.  Every declaration of the workspace must still say what it said, up to
the renaming; a file with a reference the plan could not rewrite may fail to elaborate, and is named.  Anything else
is a failure, and the gateway puts the workspace back.  Exit 0 done, 1 refused or failed (the JSON says why).
"""
import argparse
import json
import pathlib
import pickle
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import assess as A  # noqa: E402
import compare as C  # noqa: E402
import relocate as R  # noqa: E402
import tree  # noqa: E402

WORK = tree.DATA / "sync"


class Stop(Exception):
    """Nothing further can be done; the workspace is as it was."""


def reading(d):
    d = pathlib.Path(d)
    if not (d / "reading.json.gz").is_file():
        raise Stop(f"no reading of that revision is kept ({d.name})")
    return C.load_facts(d / "reading.json.gz")


def own(files):
    """These files of the working tree, elaborated here: (tree, tree paths, facts, module names)."""
    state = R.TreeState(dump=WORK / "dump")
    by_repo = {state.repo_rel(r): r for r in state.g}
    rels = [by_repo[f] for f in files if f in by_repo]
    if not rels:
        return state, [], C.Facts(), set()
    import finder
    env, paths, foundation, project, exe, key = R.lean_ready()
    tree.build(state.root, state.out, jobs=3, only=rels, quiet=True)
    rows = tree.read_json(state.out / "STATUS.json")
    wanted = {state.module_of(r) for r in rels}
    units = [u for u in state.units(rows) if u["module"] in wanted]
    env = dict(env, LEAN_PATH=":".join([str(state.out), *paths]))
    finder.read_units(units, env, exe, key, {"lean": foundation["lean"], "foundation": foundation["build_id"],
                                             "foundation_kind": foundation["kind"]}, dump=WORK / "dump", jobs=2, say=lambda m: None)
    got = C.load_facts(WORK / "dump")
    # what the build said of a file that did not compile is more use than that it did not
    for r in rels:
        m = state.module_of(r)
        if m in got.failures and (rows.get(r) or {}).get("errors"):
            e = rows[r]["errors"][0]
            got.failures[m]["diagnostic"] = f"{state.repo_rel(r)}:{(e.get('pos') or {}).get('line', '?')}: {e['data'][:400]}"
    return state, rels, got, wanted


def laid_over(base, got, modules, deleted=()):
    """`base` with these modules read from `got` instead, and the deleted ones gone."""
    gone = set(modules) | set(deleted)
    ext = None
    if base.externals is not None:
        ext = {**(got.externals or {}), **base.externals}
    out = C.Facts([dict(d) for d in base.decls if d["module"] not in gone] + [dict(d) for d in got.decls if d["module"] in modules],
                  None if ext is None else list(ext.values()),
                  imports={**{m: x for m, x in base.imports.items() if m not in gone}, **{m: x for m, x in got.imports.items() if m in modules}},
                  failures=[{"module": m, **f} for m, f in {**{m: f for m, f in base.failures.items() if m not in gone},
                                                            **{m: f for m, f in got.failures.items() if m in modules}}.items()],
                  identity={k: v for k, v in base.identity.items() if k != "facts_digest"}, slimmed=True)
    out.adopted = set(base.adopted)
    return out


def modules_of(files):
    return {tree.module_of(pathlib.Path(tree.REPO / f).resolve().relative_to(tree.ROOT).as_posix()) for f in files
            if (tree.REPO / f).resolve().is_relative_to(tree.ROOT)}


def sites(state, rels, rewrites):
    """Where the files name what is rewritten: (edits, uncertain).  An edit is made only where the text at the site is
    the old name or an end of it, standing by itself."""
    edits, unsure = [], []
    for rel in rels:
        il = tree.ilean_of(state.root, state.out, rel)
        if not pathlib.Path(il).is_file():
            continue
        lines = state.path(rel).read_text(encoding="utf-8").split("\n")
        refs, _, _ = R.read_ilean(il)
        for old, w in rewrites.items():
            if w["to"] == old:
                continue
            for kind, l0, c0, l1, c1, *_ in refs.get(old, ()):
                if kind != "use":
                    continue
                raw = lines[l0].encode("utf-16-le")
                text = raw[2 * c0:2 * c1].decode("utf-16-le") if l0 == l1 else None
                before = raw[:2 * c0].decode("utf-16-le")[-1:]
                bare = (text or "").replace("«", "").replace("»", "").removeprefix("_root_.")
                if text and before not in (".", "@") and (old == bare or old.endswith("." + bare)) or \
                        text and before == "@" and (old == bare or old.endswith("." + bare)):
                    edits.append({"file": state.repo_rel(rel), "line": l0 + 1, "from": c0, "to": c1, "old": text,
                                  "new": R.join(R.parts(w["to"]))})
                else:
                    unsure.append({"file": state.repo_rel(rel), "line": l0 + 1, "reference": old, "to": w["to"],
                                   "why": "written in a form that does not spell the name (dot notation, notation or a macro)"})
    return edits, unsure


def import_changes(state, rels, main, target):
    """Imports of modules main has moved: {old module: [the modules its declarations went to]}."""
    went = {}
    for r in main["records"]:
        if r["module"] not in target.imports and r.get("target"):
            went.setdefault(r["module"], set()).add(r["target"]["module"])
    out, lost = [], []
    for rel in rels:
        text = state.path(rel).read_text(encoding="utf-8")
        for m in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?(\S+)", tree.clean(text)):
            if m in went:
                out.append({"file": state.repo_rel(rel), "import": m, "becomes": sorted(went[m])})
            elif m.startswith("CascadeMemory") and m not in target.imports and m not in {state.module_of(r) for r in state.g if r in rels}:
                lost.append({"file": state.repo_rel(rel), "import": m, "why": "main no longer has this module"})
    return out, lost


def plan(pin_dir, target_dir, files, deleted):
    pin, target = reading(pin_dir), reading(target_dir)
    if pin.identity.get("foundation") != target.identity.get("foundation"):
        raise Stop("main has moved to another foundation build since the pin: open a new workspace, which starts on it")
    state, rels, got, mods = own(files)
    ws = laid_over(pin, got, mods, modules_of(deleted))
    p = C.synchronization_plan(pin, ws, target)
    if p["execution"]["status"] != "completed":
        raise Stop(f"the comparison did not run: {p['execution'].get('reason')}")
    main = C.compare(pin, target)
    edits, unsure = sites(state, rels, p["rewrites"])
    imports, lost = import_changes(state, rels, main, target)
    doc = {"id": p["id"], "files": files, "deleted": deleted, "from": pin.identity.get("revision"), "to": target.identity.get("revision"),
           "rewrites": {k: {**v, "in": sorted(set(v["in"]))[:20]} for k, v in p["rewrites"].items()}, "edits": edits, "imports": imports,
           "cannot_rewrite": p["cannot_rewrite"] + unsure + lost, "conflicting_edits": p["conflicting_edits"],
           "name_conflicts": p["name_conflicts"], "did_not_compile": [{"module": m, **f} for m, f in got.failures.items() if m in mods],
           "main_since_the_pin": p["main"], "workspace": p["workspace"], "declarations_reused_by_main": p["sigma"].get("reused")}
    doc["id"] = C.digest_obj([doc["id"], edits, imports])[:16]
    WORK.mkdir(parents=True, exist_ok=True)
    keep = {"plan": doc, "own": sorted(mods)}
    (WORK / f"{doc['id']}.json").write_text(json.dumps(keep, ensure_ascii=False), encoding="utf-8")
    with open(WORK / f"{doc['id']}.own", "wb") as f:       # read back only by `apply`, in this workspace's own sandbox
        pickle.dump(got, f)
    return doc


def apply(pid, pin_dir, target_dir):
    try:
        kept = json.loads((WORK / f"{pid}.json").read_text(encoding="utf-8"))
    except OSError:
        raise Stop(f"no plan {pid} was made in this workspace; ask for the plan first")
    p = kept["plan"]
    by_file = {}
    for e in p["edits"]:
        by_file.setdefault(e["file"], []).append(e)
    for f in {*by_file, *(i["file"] for i in p["imports"])}:
        path = tree.REPO / f
        lines = path.read_text(encoding="utf-8").split("\n")
        for e in sorted(by_file.get(f, ()), key=lambda e: (e["line"], e["from"]), reverse=True):
            raw = lines[e["line"] - 1].encode("utf-16-le")
            if raw[2 * e["from"]:2 * e["to"]].decode("utf-16-le") != e["old"]:
                raise Stop(f"{f}:{e['line']} is not as the plan read it")
            lines[e["line"] - 1] = (raw[:2 * e["from"]] + e["new"].encode("utf-16-le") + raw[2 * e["to"]:]).decode("utf-16-le")
        text = "\n".join(lines)
        for i in p["imports"]:
            if i["file"] == f:
                text = re.sub(rf"(?m)^(\s*(?:public\s+)?import\s+(?:all\s+)?){re.escape(i['import'])}[ \t]*$",
                              lambda m, i=i: "\n".join(m.group(1) + x for x in i["becomes"]), text)
        path.write_text(text, encoding="utf-8")
    # verified by the engine: the workspace as the plan read it, on its pin, against the workspace now, on the target
    pin, target = reading(pin_dir), reading(target_dir)
    state, rels, got, mods = own(p["files"])
    with open(WORK / f"{pid}.own", "rb") as f:
        was = pickle.load(f)
    before = laid_over(pin, was, set(kept["own"]), modules_of(p["deleted"]))
    after = laid_over(target, got, mods, modules_of(p["deleted"]))
    res = C.compare(before, after)
    if res["execution"]["status"] != "completed":
        raise Stop(f"the result could not be compared: {res['execution'].get('reason')}")
    told = {c["in"] for c in p["cannot_rewrite"] if c.get("in")} | {c["name"] for c in p["conflicting_edits"]}
    files = {state.module_of(r): state.repo_rel(r) for r in rels}
    excused = {d["module"] for d in was.decls if d["name"] in told} | {m for m, f in files.items() if f in {
        c.get("file") for c in p["cannot_rewrite"]}} | {f["module"] for f in p["did_not_compile"]}
    broken = {m: f for m, f in got.failures.items() if m in mods}
    bad = {files.get(m, m): f.get("diagnostic") for m, f in broken.items() if m not in excused}
    if bad:
        raise Stop("after the merge these no longer compile, and nothing in the plan says why: "
                   + "; ".join(f"{k} ({(v or '')[:300]})" for k, v in list(bad.items())[:5]))
    mine = [r for r in res["records"] if r["module"] in mods and not r.get("artifact")]
    kept_as = [r for r in mine if r["status"] == "classified" and r.get("class") in ("M0", "M1")]
    changed = [r["name"] for r in mine if r not in kept_as and r["name"] not in told and r["module"] not in broken]
    if changed:
        raise Stop("the merge would change what the workspace's own declarations say: " + "; ".join(sorted(changed)[:10]))
    return {"applied": pid, "to": p["to"], "edits": len(p["edits"]), "imports": len(p["imports"]), "verified": len(kept_as),
            "left_for_you": [{k: c[k] for k in ("in", "file", "line", "reference", "why") if c.get(k)} for c in p["cannot_rewrite"]],
            "do_not_compile_yet": {files.get(m, m): f.get("diagnostic") for m, f in broken.items()}}


def assess(pin_dir, files, deleted):
    pin = reading(pin_dir)
    _, _, got, mods = own(files)
    return A.judge(pin, laid_over(pin, got, mods, modules_of(deleted)), historical=A.historical_module())[0]


def trace(files):
    """The structure of what these files declare, for the search of one workspace (gateway named.py)."""
    import population as P
    state, rels, got, mods = own(files)
    ok = {m for m in mods if m not in got.failures}
    left = [{"file": f, "state": "not read", "why": "not a file of the corpus"} for f in files if f not in {state.repo_rel(r) for r in rels}]
    left += [{"file": state.repo_rel(r), "state": "failed", "why": "did not compile", "first_error": str(got.failures[m].get("diagnostic") or "")[:300]}
             for r in rels if (m := state.module_of(r)) not in ok]
    out = WORK / "population"
    if ok:
        P.build(out, WORK / "dump", foundation=False, log=lambda m: None, only=ok)
    else:
        out.mkdir(parents=True, exist_ok=True)
        (out / "structure.jsonl").write_text("")
    return {"rows": (out / "structure.jsonl").relative_to(tree.REPO).as_posix(), "left_out": left}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("plan", "assess", "apply"):
        q = sub.add_parser(name)
        q.add_argument("--pin", required=True)
        if name != "apply":
            q.add_argument("--files", nargs="*", default=[])
            q.add_argument("--deleted", nargs="*", default=[])
        else:
            q.add_argument("--plan", required=True)
        if name != "assess":
            q.add_argument("--target", required=True)
    sub.add_parser("trace").add_argument("--files", nargs="+", required=True)
    a = ap.parse_args(argv)
    try:
        doc = trace(a.files) if a.cmd == "trace" else plan(a.pin, a.target, a.files, a.deleted) if a.cmd == "plan" else apply(a.plan, a.pin, a.target) if a.cmd == "apply" \
            else assess(a.pin, a.files, a.deleted)
        code = 0
    except (Stop, C.Refusal) as e:
        doc, code = {"stopped": str(e)}, 1
    print("SYNC-RESULT " + json.dumps(doc, ensure_ascii=False, default=str))
    return code


if __name__ == "__main__":
    sys.exit(main())
