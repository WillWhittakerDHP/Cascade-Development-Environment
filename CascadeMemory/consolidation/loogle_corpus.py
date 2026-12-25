#!/usr/bin/env python3
"""Loogle over Cascade: one on-disk Loogle index of the adopted foundation and the whole research corpus.

    loogle_corpus.py build --out DIR --loogle BIN [-j N]     build the tree and the maintained files, one import-all
                                                             module over every compiled module, and its Loogle index
    loogle_corpus.py query --index DIR --loogle BIN PATTERN  ask that index one pattern (JSON), as the server does

DIR then holds:

    lib/                    every compiled module of the tree and of the maintained build (`.olean` files only), and
                            `CascadeLoogle.olean`, the module that imports all of them and every module of the
                            foundation's own build
    CascadeLoogle.loogle-index   Loogle's index of `CascadeLoogle` (foundation, corpus and what they import of
                            Mathlib and its dependencies)
    index.json              what it covers: source revision, foundation build, Loogle commit, modules indexed, modules
                            left out and why, timings and sizes

A query reads the index with LEAN_PATH = DIR/lib, then the foundation's own build and packages, then Lean's library.
The corpus declares each name once, so every compiled module imports into one environment; a module
that still collides is left out and named in index.json, never silently dropped.

The corpus refresh (CascadeServer/sbin/cascade-corpus-refresh) runs `build` on the server at the corpus head, against
the ordinary foundation build, and serves DIR to search_theorems(match="loogle").  Locally it runs in the portable mode of the other tools
(CASCADE_CONSOLIDATION_PORTABLE=1, CASCADE_FOUNDATION)."""
import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

SCHEMA = "CASCADE-LOOGLE-CORPUS-1"
ROOT_MODULE = "CascadeLoogle"
HERE = pathlib.Path(__file__).resolve().parent
COLLIDES = re.compile(r"import (\S+) failed, environment already contains '([^']+)' from (\S+)")
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_'!?]*$")


def _log(*a):
    print(*a, flush=True)


def module_of(rel):
    """`CascadeMemory/A/1.0/B.olean` -> `CascadeMemory.A.«1.0».B`."""
    parts = pathlib.PurePosixPath(rel).with_suffix("").parts
    return ".".join(p if IDENT.match(p) else f"«{p}»" for p in parts)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def gather(lib, sources):
    """Copy every compiled module of `sources` (earlier wins a clash: the tree's own build first) into `lib`,
    `.olean` files only.  Returns the module names."""
    mods = {}
    for src in sources:
        src = pathlib.Path(src)
        if not src.is_dir():
            continue
        for f in sorted(src.rglob("*.olean")):
            rel = f.relative_to(src).as_posix()
            if rel in mods:
                continue
            dest = lib / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            for part in sorted(f.parent.glob(f.stem + ".olean*")):      # .olean and its .server/.private parts
                shutil.copyfile(part, dest.parent / part.name)
            mods[rel] = module_of(rel)
    return sorted(mods.values())


def import_all(lib, mods, env, log=_log):
    """Compile `CascadeLoogle` importing `mods`; a module whose import collides is left out (returned with the
    clash).  Lean reports one clash at a time, so this repeats until the module compiles."""
    left_out = []
    while True:
        src = lib.parent / f"{ROOT_MODULE}.lean"
        src.write_text("".join(f"import {m}\n" for m in mods), encoding="utf-8")
        p = subprocess.run(["lean", "-o", str(lib / f"{ROOT_MODULE}.olean"), str(src)], env=env,
                           capture_output=True, text=True, cwd=lib.parent)
        if not p.returncode:
            return mods, left_out
        text = p.stdout + p.stderr
        m = COLLIDES.search(text)
        if not m or m.group(1) not in mods:
            raise SystemExit(f"{ROOT_MODULE} does not compile:\n" + text[-3000:])
        log(f"  {m.group(1)} collides ({m.group(2)!r} is already declared by {m.group(3)}); left out")
        mods = [x for x in mods if x != m.group(1)]
        left_out.append({"module": m.group(1), "why": "collides", "name": m.group(2), "with": m.group(3)})


def loogle_env(lib, paths, toolchain_lib):
    return os.pathsep.join([str(lib), *map(str, paths), str(toolchain_lib)])


def run_measured(cmd, env):
    """Run one process: (exit code, its output, the peak resident memory of that process in bytes). The peak is what
    the kernel reports for this child when it is reaped (`wait4`), so no other process of the build is in it. It
    counts resident pages of mapped files (the .olean files) as well as the process's own memory."""
    with tempfile.TemporaryFile() as log:
        child = subprocess.Popen(cmd, env=env, stdout=log, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        log.seek(0)
        text = log.read().decode(errors="replace")
    return child.returncode, text, usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)


def build(out, loogle, jobs=3, foundation_build=None, source_revision=None, work=None, log=_log):
    out = pathlib.Path(out).resolve()
    # The tree's build directory. Kept between runs when named (`--work`): the tree build is keyed by content, so a
    # later run recompiles only what changed. Otherwise it is scratch under DIR and removed at the end.
    data = pathlib.Path(work).resolve() if work else out / "work"
    # the tools read these when imported: everything they write goes under DIR, nothing into the checkout
    os.environ["CASCADE_CONSOLIDATION_DATA"] = str(data)
    os.environ["CASCADE_CONSOLIDATION_BUILD"] = str(data / "build")
    sys.path.insert(0, str(HERE))
    import tree
    import finder
    t0 = time.time()
    env, paths, foundation, project = tree.lean_env()
    log(f"building the tree into {tree.OUT} (foundation {foundation})")
    p = subprocess.run([sys.executable, "-I", "-B", str(HERE / "tree.py"), "build", "-j", str(jobs), "--quiet"],
                       env={**os.environ}, text=True)
    log(f"tree build exit {p.returncode} after {round(time.time() - t0)}s")
    status = tree.read_json(tree.OUT / "STATUS.json") or {}
    if not status:
        raise SystemExit(f"the tree build wrote no STATUS.json (exit {p.returncode})")
    import refresh
    outside = refresh.not_the_sources(status)
    if outside:
        raise SystemExit(f"{len(outside)} files could not be compiled for a reason outside their sources; no index is "
                         "made: " + "; ".join(f"{r}: {w}" for r, w in sorted(outside.items())[:5]))
    failed = sorted(r for r, row in status.items() if not row.get("ok"))
    maintained = finder.build_maintained(env, paths, foundation, status, jobs=min(jobs, 2))
    m_failed = sorted(r for r, row in maintained.items() if not row.get("ok"))
    build_secs = round(time.time() - t0)
    lib = out / "lib"
    shutil.rmtree(lib, ignore_errors=True)
    lib.mkdir(parents=True)
    corpus_mods = gather(lib, [tree.OUT, finder.MAINTAINED_BUILD])
    # the foundation's own modules, every one (a corpus file imports only some): already on LEAN_PATH, not copied
    flib = pathlib.Path(project) / ".lake" / "build" / "lib" / "lean"
    found_mods = sorted({module_of(f.relative_to(flib).as_posix()) for f in flib.rglob("*.olean")})
    mods = sorted(set(corpus_mods) | set(found_mods))
    t1 = time.time()
    lenv = dict(env)
    lenv["LEAN_PATH"] = os.pathsep.join([str(lib), *map(str, paths)])
    mods, collided = import_all(lib, mods, lenv, log)
    # Loogle keys its index to the root module's Lake trace (depHash): write one that changes with the module
    olean = lib / f"{ROOT_MODULE}.olean"
    (lib / f"{ROOT_MODULE}.trace").write_text(json.dumps({"depHash": sha256(olean)[:16], "by": "loogle_corpus.py"}))
    lean = shutil.which("lean", path=env.get("PATH"))
    toolchain_lib = pathlib.Path(lean).resolve().parent.parent / "lib" / "lean"
    index = out / f"{ROOT_MODULE}.loogle-index"
    log(f"{len(mods)} modules import together; building the Loogle index")
    t2 = time.time()
    code, text, peak = run_measured(
        [str(loogle), "--module", ROOT_MODULE, "--index-mode", "write", "--index-file", str(index)],
        {**env, "LEAN_PATH": loogle_env(lib, paths, toolchain_lib)})
    if code or not index.is_file() or not index.stat().st_size:
        raise SystemExit("Loogle did not write the index:\n" + text[-3000:])
    index_secs = round(time.time() - t2)
    if not work:
        shutil.rmtree(data, ignore_errors=True)                     # the oleans now live in lib/
    rev = source_revision or subprocess.run(["git", "rev-parse", "HEAD"], cwd=tree.REPO, capture_output=True,
                                            text=True).stdout.strip()
    meta = {
        "schema": SCHEMA,
        "root_module": ROOT_MODULE,
        "source_revision": rev or None,
        "foundation": foundation,
        # the server build the corpus was compiled against (the refresh names it; cascade-job checks it against
        # the querying workspace's build); a portable build has only its content identity
        "foundation_build": foundation_build or foundation["build_id"],
        "loogle": {"binary_sha256": sha256(loogle)},
        "modules_indexed": len(mods),
        "modules": {"foundation": len(set(found_mods) & set(mods)), "corpus": len(set(corpus_mods) & set(mods))},
        "left_out": ([{"file": r, "why": "does not compile"} for r in failed]
                     + [{"file": r, "why": "does not compile (maintained)"} for r in m_failed] + collided),
        "secs": {"build": build_secs, "import_all": round(t2 - t1), "index": index_secs},
        "memory_peak": {"bytes": peak, "of": "the Loogle indexing process alone, resident set including mapped files "
                                             "(wait4 ru_maxrss); the Lean builds before it are not measured"},
        "bytes": {"index": index.stat().st_size, "lib": sum(f.stat().st_size for f in lib.rglob("*") if f.is_file())},
        "covers": "the adopted foundation, every compiling module of the research tree and the maintained files, and "
                  "what they import of Mathlib and its dependencies",
        "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }
    (out / "index.json").write_text(json.dumps(meta, indent=1, sort_keys=True) + "\n")
    log(json.dumps({k: meta[k] for k in ("modules_indexed", "secs", "bytes")}))
    return meta


def query(index_dir, loogle, pattern, limit=20):
    sys.path.insert(0, str(HERE))
    import tree
    env, paths, _, _ = tree.lean_env()
    d = pathlib.Path(index_dir)
    lean = shutil.which("lean", path=env.get("PATH"))
    toolchain_lib = pathlib.Path(lean).resolve().parent.parent / "lib" / "lean"
    p = subprocess.run([str(loogle), "--json", "--module", ROOT_MODULE, "--index-mode", "read",
                        "--index-file", str(d / f"{ROOT_MODULE}.loogle-index"), "--max-results", str(limit), pattern],
                       env={**env, "LEAN_PATH": loogle_env(d / "lib", paths, toolchain_lib)},
                       capture_output=True, text=True)
    return p.stdout.strip().splitlines()[-1] if p.stdout.strip() else p.stderr


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--out", required=True)
    b.add_argument("--loogle", required=True)
    b.add_argument("-j", type=int, default=3)
    b.add_argument("--foundation-build", help="the server build ID the foundation directory is")
    b.add_argument("--source-revision", help="the commit the checkout was exported from, when it is not a git checkout")
    b.add_argument("--work", help="a build directory kept between runs (incremental); default: scratch under --out")
    q = sub.add_parser("query")
    q.add_argument("--index", required=True)
    q.add_argument("--loogle", required=True)
    q.add_argument("--limit", type=int, default=20)
    q.add_argument("pattern")
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(a.out, a.loogle, a.j, a.foundation_build, a.source_revision, a.work)
    else:
        print(query(a.index, a.loogle, a.pattern, a.limit))
    return 0


if __name__ == "__main__":
    sys.exit(main())
