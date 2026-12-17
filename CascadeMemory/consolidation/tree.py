#!/usr/bin/env python3
"""The successor tree as one library: module names, local imports, an incremental build (CE-36, design §12).

    tree.py normalize              move the case-colliding top directories, then rewrite every local import to the
                                   one module name its file has in the tree (run once on the verbatim baseline)
    tree.py graph [--json FILE]    modules, local imports, unresolved names, cycles
    tree.py build [-j N] [--only PREFIX ...] [--keep-going]
                                   compile every module (or those under the prefixes, with what they import) into
                                   $CASCADE_CONSOLIDATION_BUILD (default ~/.cascade/consolidation/build); a module is
                                   recompiled only when its text or anything it imports changed
    tree.py status [--json FILE]   the last build: ok, failed with its first error, blocked by a failed import

A module's name is its path under the tree root (`Research/B005/Core.lean` is `Research.B005.Core`; a directory
that is not a Lean identifier is quoted, `COMMISSIONS.«B3-A10».histories.Justification`). One file, one name: the
research runner (`scripts/research-lean.py`, and so the Lab's `lean_check`) resolves such a name from any file in
the tree, because it tries the importing file's directory and then every parent. Everything else in an import
line is the foundation or Mathlib, read from the compiled adopted build of the session
(`scripts/provision-session.sh --full`).

The build is the ordinary `lean -o`, one process per module, against that build: fresh elaboration of the research
files, not a re-check of the foundation. `sorry` is reported, not refused (the admission audit stays with
`lean_check`)."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parents[2]
ROOT = REPO / "CascadeMemory" / "Successor"
OUT = pathlib.Path(os.environ.get("CASCADE_CONSOLIDATION_BUILD",
                                  pathlib.Path.home() / ".cascade" / "consolidation" / "build"))
MOVES = [("RESEARCH/", "RECOVERIES/"), ("research/", "Research/")]   # one directory on a case-insensitive disk
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_'!?]*$")


def clean(text):
    """`text` with comments and strings blanked, line structure kept (so an import in a comment selects nothing)."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif string:
            if text[i] == "\\":
                out.append("  "); i += 2
            else:
                string = text[i] != '"'
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.append(" " * (end - i)); i = end
        else:
            string = text[i] == '"'
            out.append(" " if string else text[i]); i += 1
    return "".join(out)


IMPORT_LINE = re.compile(r"(?m)^(\s*(?:(?:public|private|meta)\s+)*import\s+)([^\n]+)")
NAME = re.compile(r"(?:«[^»]+»|[^\s«])+")


def import_spans(text):
    """(start, end, name) of every imported module name in `text`."""
    spans = []
    for m in IMPORT_LINE.finditer(clean(text)):
        base = m.start(2)
        for n in NAME.finditer(m[2]):
            spans.append((base + n.start(), base + n.end(), text[base + n.start():base + n.end()]))
    return spans


def name_parts(name):
    return [a or b for a, b in re.findall(r"«([^»]+)»|([^.«»]+)", name)]


def module_of(rel):
    parts = list(pathlib.PurePosixPath(rel).with_suffix("").parts)
    return ".".join(p if IDENT.match(p) else f"«{p}»" for p in parts)


def files(root=ROOT):
    return sorted(p.relative_to(root).as_posix() for p in root.rglob("*.lean"))


OUTSIDE = "CascadeMemory"     # a module named from the repository root: a maintained subject's file


def outside(rel):
    """A file outside the tree that a tree file imports (a maintained subject's): its path starts with `../`."""
    return rel.startswith("../")


def outside_rel(root, name):
    """`CascadeMemory.Corpus.Withdrawal.Core` -> `../Corpus/Withdrawal/Core.lean` when the repository has it."""
    parts = name_parts(name)
    if len(parts) < 2 or parts[0] != OUTSIDE or parts[1] == root.name:
        return None
    path = root.parent.joinpath(*parts[1:-1], parts[-1] + ".lean")
    return "../" + path.relative_to(root.parent).as_posix() if path.is_file() else None


def module_root(root, rel):
    """What Lean names a file by: tree files by their path under the tree, outside files by their path in the
    repository."""
    return root.parent.parent if outside(rel) else root


def olean_of(root, out, rel):
    rel = (OUTSIDE + "/" + rel[3:]) if outside(rel) else rel
    return out / pathlib.PurePosixPath(rel).with_suffix(".olean")


def resolve(rel, name, available):
    """The research runner's rule: the name as a path, tried in the importing file's directory, then each parent."""
    parts = name_parts(name)
    if not parts:
        return None
    target = pathlib.PurePosixPath(*parts[:-1], parts[-1] + ".lean")
    directory = pathlib.PurePosixPath(rel).parent
    for base in [directory, *directory.parents]:
        cand = (base / target).as_posix()
        if cand in available:
            return cand
    return None


def moved(rel):
    for old, new in MOVES:
        if rel.startswith(old):
            return new + rel[len(old):]
    return rel


def normalize(root=ROOT):
    before = files(root)
    available = set(before)
    targets = {rel: moved(rel) for rel in before}
    clash = [t for t in set(targets.values()) if list(targets.values()).count(t) > 1]
    if clash:
        raise SystemExit(f"two files would take one path: {clash[:5]}")
    rewritten = edits = 0
    texts = {}
    for rel in before:
        text = (root / rel).read_text(encoding="utf-8")
        out, last, changed = [], 0, False
        for start, end, name in import_spans(text):
            dep = resolve(rel, name, available)
            if dep:
                canon = module_of(targets[dep])
                if canon != name:
                    out.append(text[last:start]); out.append(canon); last = end
                    changed = True; edits += 1
        out.append(text[last:])
        texts[rel] = "".join(out)
        rewritten += changed
    for rel in before:
        (root / rel).unlink()
    for rel, text in texts.items():
        dest = root / targets[rel]
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8")
    for d in sorted((p for p in root.rglob("*") if p.is_dir()), reverse=True):
        if not any(d.iterdir()):
            d.rmdir()
    print(f"{len(before)} files; {sum(1 for r in before if targets[r] != r)} moved; "
          f"{edits} import names rewritten in {rewritten} files")
    return {rel: targets[rel] for rel in before if targets[rel] != rel}


def graph(root=ROOT):
    """Imports between the tree's files.  A tree file may also import a maintained subject's file by its
    repository name (`CascadeMemory.Corpus...`); those files join the graph under paths that start with `../`."""
    rels = files(root)
    by_module = {module_of(r): r for r in rels}
    g, external, unresolved_local = {}, {}, {}
    todo = list(rels)
    while todo:
        rel = todo.pop()
        if rel in g:
            continue
        text = (root / rel).read_text(encoding="utf-8")
        deps, ext = [], []
        for _, _, name in import_spans(text):
            canon = ".".join(p if IDENT.match(p) else f"«{p}»" for p in name_parts(name))
            far = outside_rel(root, name)
            if canon in by_module and not outside(rel):
                deps.append(by_module[canon])
            elif far:
                deps.append(far); todo.append(far)
            else:
                ext.append(name)
                if not outside(rel) and resolve(rel, name, set(rels)):
                    unresolved_local.setdefault(rel, []).append(name)   # resolvable by the runner, not canonical
        g[rel] = sorted(set(deps))
        external[rel] = sorted(set(ext))
    return g, external, unresolved_local


def cycles(g):
    state, found = {}, []

    def visit(n, stack):
        state[n] = 1
        for d in g[n]:
            if state.get(d) == 1:
                found.append(stack[stack.index(d):] + [d] if d in stack else [n, d])
            elif d not in state:
                visit(d, stack + [d])
        state[n] = 2
    sys.setrecursionlimit(10000)
    for n in sorted(g):
        if n not in state:
            visit(n, [n])
    return found


def lean_env():
    """Lean and the compiled adopted foundation, found as `memory.py` finds them: `lean` on PATH or the session's
    toolchain; `$CASCADE_FOUNDATION` (a Lab workspace job sets it) or the session's provisioned foundation."""
    import glob
    import shutil
    lean_bin = shutil.which("lean")
    home = os.environ.get("CASCADE_RUNTIME_HOME") or str(pathlib.Path.home() / ".cascade" / "runtime-home")
    if not lean_bin:
        found = sorted(glob.glob(os.path.join(home, "toolchains", "*", "bin", "lean")))
        lean_bin = found[-1] if found else None
    work = os.environ.get("CASCADELAB_WORK") or str(pathlib.Path.home() / ".cascade" / "lab-work")
    cands = [os.environ.get("CASCADE_FOUNDATION")]
    try:
        versions = json.loads((REPO / "VERSIONS.json").read_text())
        source = versions["cascade"]["releases"][versions["cascade"]["active_release"]]["source"]
        cands += sorted(glob.glob(os.path.join(work, "foundations", f"{source}-*")))
    except (OSError, KeyError, ValueError):
        cands += sorted(glob.glob(os.path.join(work, "foundations", "*")))
    project = None
    for c in cands:
        for sub in ("", "NATIVE/LEAN"):
            if c and os.path.isdir(os.path.join(c, sub, ".lake", "build", "lib", "lean")):
                project = pathlib.Path(c, sub)
                break
        if project:
            break
    if not lean_bin or project is None:
        raise SystemExit("Lean or the compiled foundation was not found: in a session run "
                         "scripts/provision-session.sh --full; in a Lab workspace run this through python_script")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["PATH"] = os.path.dirname(lean_bin) + os.pathsep + env.get("PATH", "")
    paths = [str(project / ".lake" / "build" / "lib" / "lean")] + sorted(
        glob.glob(str(project / ".lake" / "packages" / "*" / ".lake" / "build" / "lib" / "lean")))
    lean = subprocess.run([lean_bin, "--version"], env=env, capture_output=True, text=True).stdout.strip()
    return env, paths, lean, project


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def build(root=ROOT, out=OUT, jobs=4, only=(), timeout=3600, quiet=False, dependents=False):
    g, external, _ = graph(root)
    env, paths, lean, project = lean_env()
    out = pathlib.Path(out).resolve()      # Lean runs in the foundation project, so a relative path would land there
    out.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
    want = set(g)
    if only:
        seeds = {r for r in g if any(r.startswith(p) or module_of(r).startswith(p) for p in only)}
        if dependents:                       # and every file that imports one of them, directly or not
            importers = {}
            for r, ds in g.items():
                for d in ds:
                    importers.setdefault(d, set()).add(r)
            todo = list(seeds)
            while todo:
                n = todo.pop()
                for r in importers.get(n, ()):
                    if r not in seeds:
                        seeds.add(r); todo.append(r)
        want, todo = set(), list(seeds)
        while todo:
            n = todo.pop()
            if n not in want:
                want.add(n); todo.extend(g[n])
    stamp = {}       # rel -> key once decided
    result = {}      # rel -> row
    order, seen = [], set()

    def topo(n, stack=()):
        if n in seen:
            return
        if n in stack:
            return
        for d in g[n]:
            topo(d, stack + (n,))
        seen.add(n); order.append(n)
    sys.setrecursionlimit(10000)
    for n in sorted(want):
        topo(n)
    cyc = {n for c in cycles({k: [d for d in v if d in want] for k, v in g.items() if k in want}) for n in c}

    def key(rel):
        text = (root / rel).read_text(encoding="utf-8")
        return digest(json.dumps([lean, digest(text), [stamp.get(d) for d in g[rel]]]))

    def compile_one(rel):
        t0 = time.time()
        olean = olean_of(root, out, rel)
        olean.parent.mkdir(parents=True, exist_ok=True)
        try:
            p = subprocess.run(["lean", "--json", f"--root={module_root(root, rel)}", "-o", str(olean),
                                str((root / rel).resolve())],
                               cwd=project, env=env, capture_output=True, text=True, timeout=timeout)
            code, text = p.returncode, p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            code, text = 124, json.dumps({"severity": "error", "data": f"timeout after {timeout}s", "pos": None})
        msgs = []
        for line in text.splitlines():
            try:
                m = json.loads(line)
            except ValueError:
                if line.strip():
                    msgs.append({"severity": "error" if code else "information", "data": line[:2000], "pos": None})
                continue
            if isinstance(m, dict) and "severity" in m:
                msgs.append({"severity": m["severity"], "data": str(m.get("data", ""))[:2000], "pos": m.get("pos"),
                             "kind": m.get("kind")})
        errors = [m for m in msgs if m["severity"] == "error"]
        row = {"ok": code == 0 and not errors, "exit": code, "secs": round(time.time() - t0, 1),
               "errors": errors[:8], "error_count": len(errors),
               "sorry": sum(1 for m in msgs if "declaration uses `sorry`" in m["data"] or "declaration uses 'sorry'" in m["data"]),
               "warnings": sum(1 for m in msgs if m["severity"] == "warning")}
        if not row["ok"] and olean.exists():
            olean.unlink()
        return row

    pending = {rel: set(d for d in g[rel] if d in want) for rel in order}
    done = set()
    rows_path = out / "STATUS.json"
    old = json.loads(rows_path.read_text()) if rows_path.is_file() else {}
    t_start = time.time()
    compiled = reused = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while len(done) < len(order):
            progressed = False
            for rel in order:
                if rel in done or rel in running.values() or not pending[rel] <= done:
                    continue
                if rel in cyc:
                    result[rel] = {"ok": False, "state": "cycle", "errors": [], "error_count": 0}
                    stamp[rel] = None; done.add(rel); progressed = True
                    continue
                bad = [d for d in g[rel] if d in want and not result[d]["ok"]]
                if bad:
                    result[rel] = {"ok": False, "state": "blocked", "blocked_by": bad[:5], "errors": [], "error_count": 0}
                    stamp[rel] = None; done.add(rel); progressed = True
                    continue
                k = key(rel)
                prev = old.get(rel)
                olean = olean_of(root, out, rel)
                if prev and prev.get("key") == k and (prev.get("ok") is False or olean.exists()):
                    result[rel] = prev; stamp[rel] = k if prev["ok"] else None
                    done.add(rel); reused += 1; progressed = True
                    continue
                if len(running) < jobs:
                    fut = pool.submit(compile_one, rel)
                    running[fut] = rel
                    stamp[rel] = k
                    progressed = True
            if running:
                finished, _ = concurrent.futures.wait(list(running), return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in finished:
                    rel = running.pop(fut)
                    row = fut.result()
                    row["key"] = stamp[rel]
                    row["state"] = "ok" if row["ok"] else "failed"
                    if not row["ok"]:
                        stamp[rel] = None
                    result[rel] = row
                    done.add(rel); compiled += 1
                    if not quiet:
                        mark = "ok  " if row["ok"] else "FAIL"
                        print(f"[{len(done)}/{len(order)} {int(time.time() - t_start)}s] {mark} {rel} ({row['secs']}s)",
                              flush=True)
                    if compiled % 20 == 0:
                        rows_path.write_text(json.dumps({**old, **result}, indent=0, sort_keys=True))
            elif not progressed:
                break
    merged = {**old, **result}
    merged = {k: v for k, v in merged.items() if k in g}
    rows_path.write_text(json.dumps(merged, indent=0, sort_keys=True))
    counts = {}
    for rel in order:
        counts[result[rel]["state"] if "state" in result[rel] else ("ok" if result[rel]["ok"] else "failed")] = \
            counts.get(result[rel].get("state", "ok"), 0) + 1
    print(json.dumps({"modules": len(order), "compiled": compiled, "reused": reused, **counts,
                      "secs": int(time.time() - t_start), "lean": lean}))
    return result


def status(root=ROOT, out=OUT, json_out=None):
    rows = json.loads((out / "STATUS.json").read_text())
    g, external, _ = graph(root)
    states = {}
    for rel in g:
        row = rows.get(rel)
        states.setdefault(row["state"] if row else "not built", []).append(rel)
    doc = {"counts": {k: len(v) for k, v in sorted(states.items())},
           "failed": {rel: {"first_error": (rows[rel]["errors"] or [{}])[0], "errors": rows[rel]["error_count"]}
                      for rel in sorted(states.get("failed", []))},
           "blocked": {rel: rows[rel].get("blocked_by") for rel in sorted(states.get("blocked", []))},
           "cycle": sorted(states.get("cycle", [])),
           "sorry": {rel: rows[rel]["sorry"] for rel in sorted(g) if rows.get(rel, {}).get("sorry")}}
    if json_out:
        pathlib.Path(json_out).write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    print(json.dumps(doc["counts"]))
    return doc


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("normalize")
    gp = sub.add_parser("graph"); gp.add_argument("--json")
    bp = sub.add_parser("build")
    bp.add_argument("-j", type=int, default=os.cpu_count() or 4)
    bp.add_argument("--only", nargs="*", default=[])
    bp.add_argument("--dependents", action="store_true", help="with --only: also every file that imports them")
    bp.add_argument("--timeout", type=int, default=3600)
    bp.add_argument("--quiet", action="store_true")
    bp.add_argument("--out", help="build directory (default $CASCADE_CONSOLIDATION_BUILD or ~/.cascade/consolidation/build)")
    sp = sub.add_parser("status"); sp.add_argument("--json", help="also write the rows to this file"); sp.add_argument("--out")
    a = ap.parse_args(argv)
    if a.cmd == "normalize":
        normalize()
    elif a.cmd == "graph":
        g, external, loose = graph()
        cyc = cycles(g)
        doc = {"modules": len(g), "local_imports": sum(len(v) for v in g.values()),
               "not_canonical": loose, "cycles": cyc[:20],
               "external": sorted({n for v in external.values() for n in v})}
        if a.json:
            pathlib.Path(a.json).write_text(json.dumps({**doc, "graph": g}, indent=1, sort_keys=True) + "\n")
        print(json.dumps({k: (v if isinstance(v, int) else len(v)) for k, v in doc.items()}))
        for rel, names in sorted(loose.items())[:20]:
            print("not canonical:", rel, names)
    elif a.cmd == "build":
        build(out=pathlib.Path(a.out) if a.out else OUT, jobs=a.j, only=a.only, timeout=a.timeout, quiet=a.quiet,
              dependents=a.dependents)
    else:
        status(out=pathlib.Path(a.out) if a.out else OUT, json_out=a.json)


if __name__ == "__main__":
    sys.exit(main())
