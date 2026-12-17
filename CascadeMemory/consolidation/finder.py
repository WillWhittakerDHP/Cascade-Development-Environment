#!/usr/bin/env python3
"""The finder (CE-36): equivalence proofs and definitional copies across Cascade's Lean, read from elaborated
declarations.

    finder.py dump [-j N] [--force]     read every compiled unit (the successor tree's `ok` modules, the adopted
                                        foundation, the maintained subjects) with Dump.lean; one JSON line per
                                        constant, under $CASCADE_CONSOLIDATION_DATA/dump (default
                                        .work/ce36); incremental by compiled inputs
    finder.py families                  canonical digests, the families of every class, clusters;
                                        writes families/families.json and families/SUMMARY.md
    finder.py coverage [--sweep FILE]   units by source and state, declarations read, and the reconciliation
                                        against the server's structural sweep; writes families/COVERAGE.md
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
FAMILIES = DATA / "families"
MAINTAINED_DIRS = ["CascadeMemory/Corpus", "CascadeMemory/Inherited", "CascadeMemory/bridges"]
SCHEMA = "CASCADE-CONSOLIDATION-DUMP-1"


sha_file = tree.file_sha


def lean_setup(extra_paths=(), expect_build=None):
    env, paths, foundation, project = tree.lean_env(expect_build)
    env["LEAN_PATH"] = os.pathsep.join([*map(str, extra_paths), *paths])
    return env, paths, foundation, project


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
    out = []
    for d in MAINTAINED_DIRS:
        out += sorted(p.relative_to(REPO).as_posix() for p in (REPO / d).rglob("*.lean"))
    return out


def build_maintained(env_base, paths, foundation, build_rows, jobs=2):
    """Compile the maintained subjects' files as memory.py does (root = the repository, module = path), into a
    scratch directory; the bridge reads the successor tree's build.  Returns rel -> row."""
    files = maintained_files()
    MAINTAINED_BUILD.mkdir(parents=True, exist_ok=True)
    env = dict(env_base)
    env["LEAN_PATH"] = os.pathsep.join([str(MAINTAINED_BUILD), str(tree.OUT), *paths])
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
        p = subprocess.run(["lean", "--json", f"--root={REPO}", "-o", str(olean), str(REPO / rel)],
                           env=env, capture_output=True, text=True, cwd=REPO)
        errors = []
        for line in (p.stdout + p.stderr).splitlines():
            try:
                m = json.loads(line)
            except ValueError:
                if line.strip() and p.returncode:
                    errors.append({"data": line[:2000], "pos": None})
                continue
            if isinstance(m, dict) and m.get("severity") == "error":
                errors.append({"data": str(m.get("data", ""))[:2000], "pos": m.get("pos")})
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
        mod = rel[:-5]
        u = {"id": "research:" + mod, "tier": "research", "modpath": mod, "module": tree.module_of(rel),
             "olean": str(tree.OUT / (mod + ".olean")), "file": "CascadeMemory/Successor/" + rel,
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
                                 and old[u["id"]].get("key") == u["key"] and dump_path(u, dump).is_file())]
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
                    path.replace(dest)
                return [(u, None) for u in group]
            if len(group) == 1:
                return [(group[0], (p.stderr or p.stdout)[-600:] or f"exit {p.returncode}")]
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
    tree.write_json(index_path, {"schema": SCHEMA, "tool": tool_key, **meta, "units": doc})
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
        maintained_rows = build_maintained(env, paths, foundation, status, jobs=min(a.j, 2))
        us = units(project, maintained_rows, status)
        env["LEAN_PATH"] = os.pathsep.join([str(MAINTAINED_BUILD), str(tree.OUT), *paths])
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
    cp = sub.add_parser("coverage"); cp.add_argument("--sweep")
    sp = sub.add_parser("show"); sp.add_argument("family")
    a = ap.parse_args(argv)
    if a.cmd == "dump":
        cmd_dump(a)
    else:
        import families
        return families.main(a)


if __name__ == "__main__":
    sys.exit(main())
