#!/usr/bin/env python3
"""The finder (CE-36): equivalence proofs and definitional copies across Cascade's Lean, read from elaborated
declarations.

    finder.py dump [-j N] [--force]     read every compiled unit (the tree's `ok` modules and the adopted
                                        foundation) with Dump.lean; one JSON line per
                                        constant, under $CASCADE_CONSOLIDATION_DATA/dump (default
                                        .work/consolidation); incremental by compiled inputs
    finder.py families                  canonical digests, the families of every class, clusters;
                                        writes families/families.json and families/SUMMARY.md
    finder.py show FAMILY_ID            one family in full

Nothing here reads Lean text or interprets a name: structure comes from `Expr` (Dump.lean), and identity from
Merkle digests over it (families.py).  No model is called.  A rerun on unchanged inputs is byte-identical.
"""
import argparse
import concurrent.futures
import json
import os
import pathlib
import resource
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

REPO = tree.REPO
DATA = tree.DATA
DUMP = DATA / "dump"
TOOL = DATA / "tool"
MAINTAINED_BUILD = DATA / "maintained-build"
VIEW = DATA / "view"             # the destination layout: one `CascadeMemory/` over both builds (search_dirs)
FAMILIES = DATA / "families"
MAINTAINED_DIRS = []            # directories of Lean outside the tree that a dump also compiles and reads; none now
SCHEMA = "CASCADE-CONSOLIDATION-DUMP-2"      # facts, version 2: own, attrs, axioms, comp, bind, externals.jsonl
EXTERNALS = "externals.jsonl"
ATTRS_ADDED = "attributes_added.jsonl"


sha_file = tree.file_sha


def lean_setup(extra_paths=(), expect_build=None):
    env, paths, foundation, project = tree.lean_env(expect_build)
    env["LEAN_PATH"] = os.pathsep.join([*map(str, extra_paths), *paths])
    return env, paths, foundation, project


# -- where Lean finds the tree's and the maintained files' modules

def search_dirs(out=None):
    """The directories, in order, ahead of the foundation's on LEAN_PATH.  Lean takes a module's root package
    from the first entry that holds its directory and looks nowhere else, so in the destination layout, where the
    tree's build and the maintained build both hold `CascadeMemory/`, neither may be listed first alone: a
    research module would be sought only in the maintained build, or the reverse.  There `VIEW` is listed first:
    one `CascadeMemory/` of links to both builds' files (the tree's build wins a clash), refreshed on each call."""
    out = pathlib.Path(out or tree.OUT)
    lay = tree.layout()
    if lay.legacy:
        return [MAINTAINED_BUILD, out]
    refresh_view(out, lay.prefix[0])
    return [VIEW, out, MAINTAINED_BUILD]


def refresh_view(out, root):
    want = {}
    for base in (MAINTAINED_BUILD, out):            # later wins: the tree's own build
        d = base / root
        if d.is_dir():
            for f in d.rglob("*"):
                if f.is_file():
                    want[f.relative_to(base)] = f.resolve()
    top = VIEW / root
    if top.is_dir():
        for f in list(top.rglob("*")):
            if f.is_symlink() or f.is_file():
                rel = f.relative_to(VIEW)
                if want.get(rel) is None or not f.is_symlink() or pathlib.Path(os.readlink(f)) != want[rel]:
                    f.unlink()
    for rel, target in want.items():
        link = VIEW / rel
        if not link.is_symlink():
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(target)


# -- the reader, compiled once

def build_tool(env, foundation):
    """Dump.lean → a native binary (the interpreter is an order of magnitude slower on proof terms)."""
    src = HERE / "Dump.lean"
    key = tree.digest_obj([sha_file(src), foundation])
    out = TOOL / key
    out.mkdir(parents=True, exist_ok=True)
    exe = out / "dump"
    if exe.is_file():
        return exe, key
    p = subprocess.run(["lean", f"--root={HERE}", "-o", str(out / "Dump.olean"), "-c", str(out / "Dump.c"), str(src)],
                       env=env, capture_output=True, text=True, cwd=out)
    if p.returncode or "error" in p.stdout:
        raise SystemExit("Dump.lean does not elaborate:\n" + p.stdout[-3000:] + p.stderr[-1000:])
    staged = exe.with_suffix(".pending")
    p = subprocess.run(["leanc", "-O2", "-rdynamic", "-o", str(staged), str(out / "Dump.c")],
                       env=env, capture_output=True, text=True, cwd=out)
    if p.returncode:
        raise SystemExit("leanc failed:\n" + p.stdout[-2000:] + p.stderr[-2000:])
    staged.replace(exe)
    return exe, key


def big_stack():
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    except (ValueError, OSError):
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        try:
            resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
        except (ValueError, OSError):
            pass


# -- units

def maintained_files():
    """The maintained files outside the tree.  In the destination layout (`tree.layout`) the tree holds them."""
    inside = set(tree.TREE_PREFIX + rel for rel in tree.files()) if not tree.layout().legacy else set()
    out = []
    for d in MAINTAINED_DIRS:
        out += sorted(r for r in (p.relative_to(REPO).as_posix() for p in (REPO / d).rglob("*.lean")) if r not in inside)
    return out


def build_maintained(env_base, paths, foundation, build_rows, jobs=2, project=None):
    """Compile the files outside the tree (`MAINTAINED_DIRS`; root = the repository, module = path), into a
    scratch directory; the bridge reads the successor tree's build.  Returns rel -> row."""
    files = maintained_files()
    MAINTAINED_BUILD.mkdir(parents=True, exist_ok=True)
    env = dict(env_base)
    env["LEAN_PATH"] = os.pathsep.join([*map(str, search_dirs()), *paths])
    stamp_path = MAINTAINED_BUILD / "STATUS.json"
    old = tree.read_json(stamp_path)
    texts = {rel: (REPO / rel).read_text(encoding="utf-8") for rel in files}
    by_module = {rel[:-5].replace("/", "."): rel for rel in files}
    deps, external = {}, {}
    for rel in files:
        names = [n for _, _, n in tree.import_spans(texts[rel])]
        deps[rel] = sorted({by_module[n] for n in names if n in by_module})
        external[rel] = sorted(n for n in names if n not in by_module)
    rows, keys = {}, {}
    code = sha_file(__file__)
    expected = {MAINTAINED_BUILD / (rel[:-5] + ".olean") for rel in files}
    for artifact in MAINTAINED_BUILD.rglob("*.olean"):
        if artifact not in expected:
            artifact.unlink()

    def key_of(rel):
        ext = []
        for n in external[rel]:      # a successor-tree module the file imports (the bridge): its olean is an input
            path = pathlib.PurePosixPath(*tree.name_parts(n)).as_posix()
            row = build_rows.get(path + ".lean", {})
            o = tree.OUT / (path + ".olean")
            ext.append(row.get("key") if row.get("ok") and o.is_file() else None)
        return tree.digest_obj([foundation, code, rel, tree.digest(texts[rel]),
                                [keys.get(d) for d in deps[rel]], ext])

    def compile_one(rel):
        olean = MAINTAINED_BUILD / (rel[:-5] + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        t0 = time.time()
        # named from the repository, as tree.py does: an .olean keeps the name Lean was given
        p = subprocess.run(["lean", "--json", "--root=.", "-o", str(olean), rel],
                           env=env, capture_output=True, text=True, cwd=REPO)
        errors = []
        says = lambda s: tree.plain(s, (tree.OUT, "<build>"), (project, "<foundation>"))[:2000]  # noqa: E731
        for line in (p.stdout + p.stderr).splitlines():
            try:
                m = json.loads(line)
            except ValueError:
                if line.strip() and p.returncode:
                    errors.append({"data": says(line), "pos": None})
                continue
            if isinstance(m, dict) and m.get("severity") == "error":
                errors.append({"data": says(str(m.get("data", ""))), "pos": m.get("pos")})
        ok = p.returncode == 0 and not errors
        if not ok and olean.exists():
            olean.unlink()
        return {"ok": ok, "state": "ok" if ok else "failed", "errors": errors[:8], "error_count": len(errors),
                "secs": round(time.time() - t0, 1)}

    done, order = set(), []

    def topo(n):
        if n in done:
            return
        done.add(n)
        for d in deps[n]:
            topo(d)
        order.append(n)
    for rel in files:
        topo(rel)
    finished = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while len(finished) < len(order):
            for rel in order:
                if rel in finished or rel in running.values() or not set(deps[rel]) <= finished:
                    continue
                bad = [d for d in deps[rel] if not rows[d]["ok"]]
                if bad:
                    (MAINTAINED_BUILD / (rel[:-5] + ".olean")).unlink(missing_ok=True)
                    rows[rel] = {"ok": False, "state": "blocked", "blocked_by": bad, "errors": [], "error_count": 0}
                    keys[rel] = None; finished.add(rel)
                    continue
                k = key_of(rel)
                prev = old.get(rel)
                if prev and prev.get("key") == k and prev["ok"] and (MAINTAINED_BUILD / (rel[:-5] + ".olean")).exists():
                    rows[rel] = prev; keys[rel] = k if prev["ok"] else None; finished.add(rel)
                    continue
                if len(running) < jobs:
                    keys[rel] = k
                    running[pool.submit(compile_one, rel)] = rel
            if running:
                fin, _ = concurrent.futures.wait(list(running), return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in fin:
                    rel = running.pop(fut)
                    row = fut.result(); row["key"] = keys[rel]
                    if not row["ok"]:
                        keys[rel] = None
                    rows[rel] = row; finished.add(rel)
                    if row["ok"] and not tree.layout().legacy:
                        search_dirs()                   # a maintained file importing this one finds it
                    print(f"maintained {'ok  ' if row['ok'] else 'FAIL'} {rel} ({row['secs']}s)", flush=True)
            elif len(finished) < len(order):
                # A local import cycle was never compilable. Do not spin until the workspace job expires.
                for rel in set(order) - finished:
                    (MAINTAINED_BUILD / (rel[:-5] + ".olean")).unlink(missing_ok=True)
                    rows[rel] = {"ok": False, "state": "blocked", "blocked_by": deps[rel],
                                 "errors": [], "error_count": 0}
                break
    tree.write_json(stamp_path, rows)
    return rows


def units(project, maintained_rows, status):
    """Every unit of the search: id, tier, module path, olean, source file, state."""
    out = []
    lib = project / ".lake" / "build" / "lib" / "lean"
    for o in sorted(lib.rglob("*.olean")):
        rel = o.relative_to(lib).with_suffix("").as_posix()
        out.append({"id": "foundation:" + rel, "tier": "foundation", "modpath": rel, "olean": str(o),
                    "module": ".".join(rel.split("/")), "file": "Cascade:NATIVE/LEAN/" + rel + ".lean",
                    "source": str(project / (rel + ".lean")), "state": "ok"})
    for rel in tree.files():
        row = status.get(rel)
        olean = tree.olean_of(tree.ROOT, tree.OUT, rel)        # the module as a path, in either layout
        mod = olean.relative_to(tree.OUT).with_suffix("").as_posix()
        u = {"id": "research:" + mod, "tier": "research", "modpath": mod, "module": tree.module_of(rel),
             "olean": str(olean), "file": tree.TREE_PREFIX + rel,
             "source": str(tree.ROOT / rel), "state": row["state"] if row else "not built"}
        if row and row["state"] == "failed":
            e = (row.get("errors") or [{}])[0]
            u["first_error"] = {"line": (e.get("pos") or {}).get("line"), "text": str(e.get("data", ""))[:400]}
            u["error_count"] = row.get("error_count")
        if row and row["state"] == "blocked":
            u["blocked_by"] = row.get("blocked_by")
        if u["state"] == "ok" and not pathlib.Path(u["olean"]).is_file():
            u["state"] = "not built"
        out.append(u)
    # compiled material the tree imports from outside its population (Inherited copies, tooling) that the maintained
    # build does not compile: read from the tree's build, under the module name its directory gives it
    maintained = set(maintained_files())
    for rel in sorted(status):
        path = os.path.normpath(tree.TREE_PREFIX + rel).replace(os.sep, "/")
        if not tree.fixed(rel) or path in maintained:
            continue
        row = status.get(rel)
        olean = tree.olean_of(tree.ROOT, tree.OUT, rel)
        mod = olean.relative_to(tree.OUT).with_suffix("").as_posix()
        u = {"id": "maintained:" + mod, "tier": "maintained", "modpath": mod, "module": tree.module_of(rel),
             "olean": str(olean), "file": path, "source": str(REPO / path), "state": row["state"] if row else "not built"}
        if u["state"] == "ok" and not olean.is_file():
            u["state"] = "not built"
        out.append(u)
    for rel in maintained_files():
        row = maintained_rows.get(rel, {"state": "not built"})
        mod = rel[:-5]
        u = {"id": "maintained:" + mod, "tier": "maintained", "modpath": mod, "module": mod.replace("/", "."),
             "olean": str(MAINTAINED_BUILD / (mod + ".olean")), "file": rel, "source": str(REPO / rel),
             "state": row["state"]}
        if row["state"] == "failed":
            e = (row.get("errors") or [{}])[0]
            u["first_error"] = {"line": (e.get("pos") or {}).get("line"), "text": str(e.get("data", ""))[:400]}
        if row["state"] == "blocked":
            u["blocked_by"] = row.get("blocked_by")
        out.append(u)
    return out


def dump_path(u, dump=None):
    return (dump or DUMP) / u["tier"] / u["key"] / (u["modpath"] + ".jsonl")


def ext_path(u, dump=None):
    """Beside a unit's rows: the rows of the constants of other modules that those rows name."""
    return dump_path(u, dump).with_suffix(".ext")


def attr_path(u, dump=None):
    """Beside a unit's rows: the attributes its module attaches to declarations of other modules."""
    return dump_path(u, dump).with_suffix(".attr")


def write_attrs_added(dump, ok):
    """`attributes_added.jsonl`: every attribute a module of the population attaches to a declaration of another
    module (`attribute [simp] X` elsewhere), under the module that attaches it.  Not an attribute of `X`: a
    declaration's `attrs` are those its own module attaches.  Returns its INDEX entry."""
    lines = set()
    for u in ok:
        with open(attr_path(u, dump), encoding="utf-8") as f:
            lines.update(line.rstrip("\n") for line in f if line.strip())
    text = "".join(line + "\n" for line in sorted(lines))
    out = dump / ATTRS_ADDED
    if not out.is_file() or out.read_text(encoding="utf-8") != text:
        tmp = out.with_suffix(".tmp")
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(out)
    return {"file": ATTRS_ADDED, "rows": len(lines), "sha256": sha_file(out)}


def write_externals(dump, ok):
    """`externals.jsonl`: one row for every constant outside the population that a dumped row names, by name.
    A unit's `.ext` depends only on what it imports, so it is reused with its rows; which of its constants are
    outside is decided here, from the modules of the units read.  Returns its INDEX entry."""
    inside = set()
    for u in ok:
        with open(dump_path(u, dump), encoding="utf-8") as f:
            first = f.readline()
        if first.strip():
            inside.add(json.loads(first)["module"])
    rows = {}
    for u in ok:
        with open(ext_path(u, dump), encoding="utf-8") as f:
            for line in f:
                line = line.rstrip("\n")
                if line:
                    d = json.loads(line)
                    if d.get("module") not in inside:
                        rows.setdefault(d["name"], line)
    text = "".join(rows[n] + "\n" for n in sorted(rows))
    out = dump / EXTERNALS
    if not out.is_file() or out.read_text(encoding="utf-8") != text:
        tmp = out.with_suffix(".tmp")
        tmp.write_text(text, encoding="utf-8")
        tmp.replace(out)                # never rewritten in place: a snapshot may hold the earlier file by link
    return {"file": EXTERNALS, "rows": len(rows), "sha256": sha_file(out)}


def pack(todo, names, closure):
    """Groups of units that can be imported together: no constant declared by two modules of one group's import
    closure.  First fit, in order; deterministic."""
    groups = []
    for u in todo:
        mods = closure[u["id"]]
        placed = False
        for g in groups:
            if len(g["units"]) >= g["cap"]:
                continue
            new = [m for m in mods if m not in g["mods"]]
            if any(c in g["names"] and g["names"][c] != m for m in new for c in names.get(m, ())):
                continue
            # two new modules of this closure may clash with each other only if the unit itself is broken
            for m in new:
                g["mods"].add(m)
                for c in names.get(m, ()):
                    g["names"][c] = m
            g["units"].append(u); placed = True
            break
        if not placed:
            g = {"units": [u], "mods": set(mods), "names": {}, "cap": 120}
            for m in mods:
                for c in names.get(m, ()):
                    g["names"][c] = m
            groups.append(g)
    return [g["units"] for g in groups]


def read_units(us, env, exe, tool_key, meta, dump=None, jobs=3, force=False, say=print):
    """Read every compiled unit of `us` with the dump tool into `dump`, and write its INDEX.json.  A unit is a dict
    with id, tier, modpath (its module as a path), module, olean, file, state."""
    dump = pathlib.Path(dump or DUMP)
    dump.mkdir(parents=True, exist_ok=True)
    index_path = dump / "INDEX.json"
    old = json.loads(index_path.read_text()).get("units", {}) if index_path.is_file() and not force else {}
    ok = [u for u in us if u["state"] == "ok"]
    for u in ok:
        u["olean_sha"] = sha_file(u["olean"])
    # constant names and imports of every compiled unit, without importing anything
    by_olean = {u["olean"]: u for u in ok}
    names, imports = {}, {}
    oleans = sorted(by_olean)
    for i in range(0, len(oleans), 400):
        p = subprocess.run([str(exe), "names", *oleans[i:i + 400]], env=env, capture_output=True, text=True)
        if p.returncode:
            raise SystemExit("dump names failed: " + p.stderr[-2000:])
        for line in p.stdout.splitlines():
            r = json.loads(line)
            u = by_olean[r["olean"]]
            names[u["id"]] = r["consts"]
            imports[u["id"]] = r["imports"]
    by_module = {}
    for u in ok:                       # imports are matched by module path
        by_module.setdefault(u["modpath"], u["id"])
    closure = {}

    def close(uid):
        if uid in closure:
            return closure[uid]
        closure[uid] = set()          # import cycles do not occur in compiled units
        acc = {uid}
        for m in imports.get(uid, ()):
            d = by_module.get(m)
            if d:
                acc |= close(d)
        closure[uid] = acc
        return acc
    sys.setrecursionlimit(20000)
    for u in ok:
        close(u["id"])
    by_id = {u["id"]: u for u in ok}
    for u in ok:
        u["key"] = tree.digest_obj([tool_key, u["id"], [(uid, by_id[uid]["olean_sha"])
                                                        for uid in sorted(closure[u["id"]])]])
    todo = [u for u in ok if not (old.get(u["id"], {}).get("state") == "ok"
                                 and old[u["id"]].get("key") == u["key"] and dump_path(u, dump).is_file()
                                 and ext_path(u, dump).is_file() and attr_path(u, dump).is_file())]
    say(f"{len(us)} units; {len(ok)} compiled; {len(todo)} to read")
    if todo:
        groups = pack(todo, names, closure)
        say(f"{len(groups)} import groups")
        lists = dump / ".lists"
        lists.mkdir(exist_ok=True)
        big_stack()

        def run_group(tag, group):
            lf = lists / f"{tag}.txt"
            stage = lists / tag
            staged = [dump_path(u, stage) for u in group]
            lf.write_text("".join(f"{u['modpath']}\t{path}\n" for u, path in zip(group, staged)))
            p = subprocess.run([str(exe), "run", str(lf)], env=env, capture_output=True, text=True)
            if p.returncode == 0:
                for u, path in zip(group, staged):
                    dest = dump_path(u, dump)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    path.with_suffix(".ext").replace(ext_path(u, dump))
                    path.with_suffix(".attr").replace(attr_path(u, dump))
                    path.replace(dest)
                return [(u, None) for u in group]
            if len(group) == 1:
                return [(group[0], tree.plain(p.stderr or p.stdout, (dump, "<dump>"))[-600:] or f"exit {p.returncode}")]
            mid = len(group) // 2
            return run_group(tag + "a", group[:mid]) + run_group(tag + "b", group[mid:])
        t0 = time.time()
        errors = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {pool.submit(run_group, f"g{i:03d}", g): i for i, g in enumerate(groups)}
            for fut in concurrent.futures.as_completed(futs):
                res = fut.result()
                for u, err in res:
                    if err:
                        errors[u["id"]] = err
                say(f"[{int(time.time() - t0)}s] group {futs[fut]}: {len(res)} units"
                    + (f", {sum(1 for _, e in res if e)} not read" if any(e for _, e in res) else ""))
        for u in todo:
            if u["id"] in errors:
                u["state"] = "read failed"; u["read_error"] = errors[u["id"]]
    doc = {}
    total = 0
    for u in us:
        row = {k: v for k, v in u.items() if k not in ("olean", "source")}
        if u["id"] in imports:
            row["imports"] = sorted({by_module[m] for m in imports[u["id"]] if m in by_module})
            row["external_imports"] = sorted({m for m in imports[u["id"]] if m not in by_module})
        if u["state"] == "ok":
            with open(dump_path(u, dump), encoding="utf-8") as f:
                n = sum(1 for _ in f)
            row["declarations"] = n; total += n
            row["dump"] = dump_path(u, dump).relative_to(dump).as_posix()
        doc[u["id"]] = row
    externals = write_externals(dump, [u for u in us if u["state"] == "ok"])
    added = write_attrs_added(dump, [u for u in us if u["state"] == "ok"])
    tree.write_json(index_path, {"schema": SCHEMA, "tool": tool_key, **meta, "externals": externals,
                                 "attributes_added": added, "units": doc})
    return doc, total


def cmd_dump(a):
    if a.out:
        tree.OUT = pathlib.Path(a.out).resolve()
    env, paths, foundation, project = lean_setup(expect_build=a.expect_build)
    # Separate `--out` values may still point at the same dump and native-reader data directory.
    with tree.build_lock(DATA / "dump"), tree.build_lock(tree.OUT):
        build, status = tree.checked_build(foundation=foundation, out=tree.OUT)
        exe, tool_key = build_tool(env, foundation)
        maintained = tree.digest_obj(tree.source_hashes(REPO, maintained_files()))
        maintained_rows = build_maintained(env, paths, foundation, status, jobs=min(a.j, 2), project=project)
        us = units(project, maintained_rows, status)
        env["LEAN_PATH"] = os.pathsep.join([*map(str, search_dirs()), *paths])
        if (tree.checked_build(foundation=foundation, out=tree.OUT)[0] != build
                or maintained != tree.digest_obj(tree.source_hashes(REPO, maintained_files()))):
            raise SystemExit("source inputs changed during the dump; refresh the build and retry")
        doc, total = read_units(us, env, exe, tool_key,
                                {"lean": foundation["lean"], "foundation": foundation["build_id"],
                                 "foundation_kind": foundation["kind"], "build": build, "maintained_sources": maintained},
                                jobs=a.j, force=a.force, say=lambda m: print(m, flush=True))
    states = {}
    for u in doc.values():
        states[(u["tier"], u["state"])] = states.get((u["tier"], u["state"]), 0) + 1
    print(json.dumps({"units": {f"{t}:{s}": n for (t, s), n in sorted(states.items())}, "declarations": total}))


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    dp = sub.add_parser("dump"); dp.add_argument("-j", type=int, default=3); dp.add_argument("--force", action="store_true")
    dp.add_argument("--out", help="directory used for tree.py build")
    dp.add_argument("--expect-build", help="assert the workspace's exact build ID")
    sub.add_parser("families")
    sp = sub.add_parser("show"); sp.add_argument("family")
    a = ap.parse_args(argv)
    if a.cmd == "dump":
        cmd_dump(a)
    else:
        import families
        return families.main(a)


if __name__ == "__main__":
    sys.exit(main())
