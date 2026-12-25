#!/usr/bin/env python3
"""The one current population, for statement-pattern search.

The population is what the consolidation dump read: the adopted foundation's own modules, every compiling module
of the research tree (`tree_root` in the settings) and the maintained subjects, at the revision and build the
dump records. This tool adds no build and no unit list of its own. It reads the dump's `INDEX.json`, imports
every dumped unit into one module, and runs CascadeLab's DeclTrace over that one environment with statement trees
(CASCADE-STREE-1), the trees the gateway's `search_theorems` `pattern` and `related` match on.

    population.py build [--out DIR] [--no-foundation]
                    compile the import-all module and trace it; writes DIR (default <data>/population):
                    POPULATION.json (population, currency, coverage), structure.jsonl (one row per declaration)
    population.py status [--out DIR]
                    POPULATION.json, and whether it still matches the dump it was made from
    population.py search pattern|related QUERY [--out DIR] [--limit N] [--json]
                    the gateway's own structural search (structure.py, unchanged) over the population, locally

The import-all module is compiled once per population refresh (one `lean -o`, about a minute for the whole tree
against Mathlib), then traced once. A unit the dump did not read (failed, blocked, a negative control or declared
history) is not in the population; POPULATION.json lists each with its first error or reason. Standard library
only; runs locally (CASCADE_CONSOLIDATION_PORTABLE=1) and through a Lab workspace's python_script.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

SCHEMA = "CASCADE-POPULATION-1"
DATA = tree.DATA
DUMP = DATA / "dump"
MAINTAINED_BUILD = DATA / "maintained-build"
DEFAULT_OUT = DATA / "population"
BODY = tree.REPO / "CascadeLab/cascadelab/directory/DeclTrace.body.lean"
ROOT_MODULE = "CascadePopulation"
KEEP = ("name", "kind", "module", "line", "end_line", "type", "doc", "stree", "unused", "stree_truncated", "private",
        "user_name", "value_refs")
TIERS = ("foundation", "research", "maintained")


def sha(path):
    return tree.file_sha(path)


def read_index(dump=DUMP):
    path = dump / "INDEX.json"
    if not path.is_file():
        raise SystemExit(f"no dump at {dump} (INDEX.json missing): run the consolidation stages first "
                         "(README, Continue a run)")
    return json.loads(path.read_text(encoding="utf-8")), sha(path)


def controls():
    """Files deliberately left out (negative_controls.json): file -> "negative control" or "declared history"."""
    path = HERE / "negative_controls.json"
    data = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}
    return {r["file"]: label for key, label in (("controls", "negative control"), ("history", "declared history"))
            for r in data.get(key, []) if r.get("file")}


def coverage(index, foundation=True):
    """Which units are in the population and which are not, with reasons, from the dump's own unit states."""
    ctl = controls()
    units, left = [], []
    for uid, u in sorted(index["units"].items()):
        tier = uid.split(":", 1)[0]
        if tier == "foundation" and not foundation:
            continue
        if u.get("dump") and u.get("module"):
            units.append(u)
            continue
        hit = [c for c in ctl if u.get("file", "") == c or u.get("file", "").endswith("/" + c)]
        why = ctl[hit[0]] if hit else u.get("state")
        left.append({"unit": uid, "file": u.get("file"), "state": u.get("state"), "why": why,
                     **({"first_error": str(u["first_error"])[:300]} if u.get("first_error") else {}),
                     **({"blocked_by": u["blocked_by"][:5]} if u.get("blocked_by") else {})})
    return units, left


def lean_setup():
    env, paths, foundation, project = tree.lean_env()
    import finder
    env["LEAN_PATH"] = os.pathsep.join([*map(str, finder.search_dirs()), *paths])
    return env, foundation


REALIZED = re.compile(r"\.(eq_\d+|eq_def|eq_unfold|congr_simp|else_eq)$")


def unit_names(u, dump):
    """The names a unit declares, less what Lean realizes (`f.eq_1`, `f.congr_simp`) on demand in every module that
    needs it, and identical realizations in two modules import together; a true collision is still caught when
    the import-all module is compiled (compile_group)."""
    names = set()
    with (dump / u["dump"]).open(encoding="utf-8") as fh:
        for line in fh:
            n = json.loads(line)["name"]
            if not REALIZED.search(n):
                names.add(n)
    return names


def groups_of(units, index, dump):
    """Partition the units into as few groups as possible such that each group's modules can be imported together:
    no constant declared by two different modules of one group's import closure (the research tree holds copies of
    one file under two paths, e.g. a commission's file and its inherited maintained copy). Greedy, in unit order,
    from the declaration names the dump recorded (auxiliaries included)."""
    by_id = index["units"]
    names = {}

    def closure(uid, acc):
        if uid in acc or uid not in by_id:
            return acc
        acc.add(uid)
        for d in by_id[uid].get("imports") or []:
            closure(d, acc)
        return acc

    groups = []      # [(unit list, {name: unit id}, set of unit ids in closure)]
    for u in units:
        cl = {c for c in closure(u["id"], set()) if by_id[c].get("dump")}
        for c in cl:
            if c not in names:
                names[c] = unit_names(by_id[c], dump)
        for g in groups:
            new = cl - g[2]
            if all(g[1].get(n, c) == c for c in new for n in names[c]):
                break
        else:
            g = ([], {}, set())
            groups.append(g)
        g[0].append(u)
        for c in cl - g[2]:
            for n in names[c]:
                g[1].setdefault(n, c)
        g[2].update(cl)
    return [g[0] for g in groups]


def compile_group(out, k, mods, env, log):
    """Compile one import-all module; a module whose import still collides moves to a later group (returned)."""
    deferred = []
    while True:
        name = f"{ROOT_MODULE}{k}"
        src = out / f"{name}.lean"
        src.write_text("".join(f"import {m}\n" for m in mods), encoding="utf-8")
        p = subprocess.run(["lean", "-o", str(out / "olean" / f"{name}.olean"), str(src)], env=env,
                           capture_output=True, text=True, cwd=out)
        if not p.returncode:
            return name, mods, deferred
        text = p.stdout + p.stderr
        m = re.search(r"import (\S+) failed, environment already contains", text)
        if not m or m.group(1) not in mods:
            raise SystemExit(f"the import-all module {name} does not compile:\n" + text[-3000:])
        log(f"  {m.group(1)} collides in group {k}; deferred")
        mods = [x for x in mods if x != m.group(1)]
        deferred.append(m.group(1))


def lake_traces(out, names):
    """Beside each import-all .olean, the `.trace` file Lake would write, with a `depHash` that changes whenever the
    module does: tools that key a cache to it (Loogle's on-disk index: `--module CascadePopulation<k>`) then reuse
    the cache for this population and rebuild it for the next."""
    for name in names:
        olean = out / "olean" / f"{name}.olean"
        tree.write_json(olean.with_suffix(".trace"), {"depHash": sha(olean)[:16], "by": "population.py"})


def build(out=DEFAULT_OUT, dump=DUMP, foundation=True, log=print, only=None):
    index, index_sha = read_index(dump)
    units, left = coverage(index, foundation)
    if only is not None:                       # the modules of some files alone (sync.py trace)
        units = [u for u in units if u["module"] in only]
    env, ident = lean_setup()
    if index.get("foundation") and index["foundation"] != ident["build_id"]:
        raise SystemExit(f"the dump was read against foundation build {index['foundation']}; this environment "
                         f"supplies {ident['build_id']}: refresh the dump first")
    out.mkdir(parents=True, exist_ok=True)
    (out / "olean").mkdir(exist_ok=True)
    for old in list(out.glob(f"{ROOT_MODULE}*.lean")) + list((out / "olean").glob("*")):
        old.unlink()
    env["LEAN_PATH"] = os.pathsep.join([str(out / "olean"), env["LEAN_PATH"]])
    t0 = time.time()
    pending = [sorted({u["module"] for u in g}) for g in groups_of(units, index, dump)]
    plan_secs = round(time.time() - t0, 1)
    roots, k = [], 0
    t0 = time.time()
    while k < len(pending):
        name, mods, deferred = compile_group(out, k, pending[k], env, log)
        roots.append((name, mods))
        if deferred:
            if k + 1 == len(pending):
                pending.append([])
            pending[k + 1] = sorted(set(pending[k + 1]) | set(deferred))
        k += 1
    import_secs = round(time.time() - t0, 1)
    lake_traces(out, [name for name, _ in roots])
    log(f"import-all modules: {[len(m) for _, m in roots]} modules in {import_secs}s (plan {plan_secs}s)")
    body = BODY.read_text(encoding="utf-8")
    unit_of = {u["module"]: u for u in units}
    n, kinds, seen, trace_secs = 0, {}, set(), []
    tmp = out / ".structure.jsonl.tmp"
    with tmp.open("w", encoding="utf-8") as fh:
        for name, mods in roots:
            probe = out / f"Trace{name}.lean"
            probe.write_text(f"import {name}\nimport Lean\n" + body, encoding="utf-8")
            trace = out / "trace.jsonl"
            tenv = dict(env, CASCADELAB_ROOTS=",".join(mods), CASCADELAB_OUT=str(trace), CASCADELAB_STREE="1")
            t0 = time.time()
            p = subprocess.run(["lean", str(probe)], env=tenv, capture_output=True, text=True, cwd=out)
            trace_secs.append(round(time.time() - t0, 1))
            probe.unlink()
            if p.returncode or not trace.is_file():
                raise SystemExit(f"DeclTrace failed over {name}:\n" + (p.stdout + p.stderr)[-3000:])
            for line in trace.read_text(encoding="utf-8").splitlines():
                r = json.loads(line)
                if r.get("record") != "decl" or "stree" not in r:
                    continue
                u = unit_of.get(r.get("module"))
                if u is None or (u["id"], r["name"]) in seen:      # a module shared by two groups: once
                    continue
                seen.add((u["id"], r["name"]))
                row = {k: r[k] for k in KEEP if k in r}
                row.update(unit=u["id"], file=u["file"], tier=u["id"].split(":", 1)[0])
                fh.write(json.dumps(row, sort_keys=True, ensure_ascii=False) + "\n")
                n += 1
                kinds[row["tier"]] = kinds.get(row["tier"], 0) + 1
            trace.unlink()
    tmp.replace(out / "structure.jsonl")
    mods = sorted(unit_of)
    build_rec = index.get("build") or {}
    meta = {
        "schema": SCHEMA,
        "population": "current",
        "describes": "the adopted foundation's own modules, every compiling module of the research tree and the "
                     "maintained subjects, as the consolidation dump read them" if foundation else
                     "every compiling module of the research tree and the maintained subjects, as the consolidation "
                     "dump read them (the foundation is served from the adopted build's own index)",
        "tree_root": tree.SETTINGS["tree_root"],
        "revision": build_rec.get("checkout"),
        "foundation": index.get("foundation"),
        "build": {k: build_rec.get(k) for k in ("checkout", "rows", "sources", "state", "tool")},
        "dump": {"index_sha256": index_sha, "schema": index.get("schema"), "tool": index.get("tool")},
        "extractor": {"DeclTrace.body.lean": hashlib.sha256(body.encode()).hexdigest(),
                      "population.py": sha(pathlib.Path(__file__))},
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "structure": {"file": "structure.jsonl", "sha256": sha(out / "structure.jsonl"), "records": n,
                      "by_tier": kinds},
        "coverage": {"units": len(units), "modules": len(mods),
                     "by_tier": {t: sum(1 for u in units if u["id"].startswith(t + ":")) for t in TIERS},
                     "left_out": left, "left_out_count": len(left)},
        "import_modules": [{"module": nm, "modules": len(ms)} for nm, ms in roots],
    }
    tree.write_json(out / "POPULATION.json", meta)
    log(f"traced {n} declarations in {trace_secs}s; {len(left)} units left out; {out / 'POPULATION.json'}")
    return meta


def status(out=DEFAULT_OUT, dump=DUMP):
    meta = tree.read_json(out / "POPULATION.json")
    if not meta:
        return {"state": "absent", "why": f"no population at {out}: population.py build"}
    try:
        _, index_sha = read_index(dump)
    except SystemExit as e:
        return {"state": "unverified", "why": str(e), "population": meta}
    current = index_sha == meta["dump"]["index_sha256"]
    return {"state": "current" if current else "stale",
            "why": "made from the dump now present" if current else "the dump changed since: population.py build",
            "population": {k: v for k, v in meta.items() if k != "coverage"},
            "left_out_count": meta["coverage"]["left_out_count"]}


def gateway():
    sys.path.insert(0, str(tree.REPO / "CascadeServer/gateway"))
    from cascade_gateway import population as PO, structure as ST  # noqa: E402  (pure modules, used unchanged)
    return PO, ST


def search(query, mode, limit=20, out=DEFAULT_OUT):
    """The gateway's structural search over this population, locally (population.py in the gateway, unchanged)."""
    PO, ST = gateway()
    pop, why = PO.load(out)
    if pop is None:
        raise SystemExit(why)
    si = pop.index()
    t0 = time.time()
    if mode == "pattern":
        shown, hits = PO.pattern(si, query, limit)
        rows = [PO.row(k, si.meta[k], where=w) for k, w in hits[:limit]]
        return {"population": pop.label(), "pattern": shown, "results": rows, "count": len(rows),
                "truncated": len(hits) > limit, "secs": round(time.time() - t0, 4), "index_secs": si.secs}
    key = PO.find(si, query)
    if key is None:
        raise SystemExit(f"{query} is not a theorem or definition of the population")
    r = PO.related(si, key)
    rows = {k: [PO.row(x, si.meta[x]) for x in r[k]] for k in ("same", "equivalent")}
    rows.update({k: [PO.row(x, si.meta[x]) for x, _ in r[k]] for k in ("generalizations", "specializations")})
    return {"population": pop.label(), "declaration": query, **{k: v[:limit] for k, v in rows.items()},
            "counts": {k: len(v) for k, v in rows.items()}, "secs": round(time.time() - t0, 4),
            "index_secs": si.secs}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT)
    b.add_argument("--dump", type=pathlib.Path, default=DUMP)
    b.add_argument("--no-foundation", action="store_true",
                   help="research and maintained units only (the server serves the foundation from its own index)")
    s = sub.add_parser("status")
    s.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT)
    s.add_argument("--dump", type=pathlib.Path, default=DUMP)
    q = sub.add_parser("search")
    q.add_argument("mode", choices=["pattern", "related"])
    q.add_argument("query")
    q.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT)
    q.add_argument("--limit", type=int, default=20)
    q.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(a.out, a.dump, not a.no_foundation)
    elif a.cmd == "status":
        print(json.dumps(status(a.out, a.dump), indent=1))
    else:
        res = search(a.query, a.mode, a.limit, a.out)
        if a.json:
            print(json.dumps(res, indent=1, ensure_ascii=False))
        else:
            for r in res.get("results") or []:
                print(r["name"], " ", r.get("corpus"))
            print({k: res[k] for k in ("count", "counts", "secs") if k in res})

if __name__ == "__main__":
    main()
