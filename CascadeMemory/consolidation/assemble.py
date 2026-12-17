#!/usr/bin/env python3
"""Assemble the research Lean population into one successor tree (CE-36, design §12).

    assemble.py pin  [--out population.json]     read every fetched ref; choose the live version of every research
                                                 Lean file; write the pinned population (no tree is written)
    assemble.py tree [--population population.json] [--root CascadeMemory/Successor]
                                                 write the chosen version of every admitted file under ROOT, at its
                                                 original repository path, byte for byte

The population is every `*.lean` path on every fetched remote branch and tag of this repository (fetch all
heads and tags in a complete Git clone first), less the
groups in EXCLUDED, each of which is counted and listed with its reason. A path held in several versions gets
the version last touched (newest commit that changed the path on any ref); the others are listed as `alternates`
with their refs, and are never dropped silently. A branch's copy of a `main` file that is an earlier `main`
version is a stale checkout, not a version, and is ignored.

Nothing here reads the network or writes outside --out / --root. The output is deterministic for fixed refs."""
import argparse
import collections
import hashlib
import json
import pathlib
import subprocess
import sys

REPO = pathlib.Path(__file__).resolve().parents[2]

# prefix -> why the group is outside the successor tree.  Order matters: first match wins.
EXCLUDED = [
    ("CASCADE/", "foundation: the in-tree copy of Cascade's own sources from before the Cascade repository; "
                 "the foundation is searched and changed in WillWhittakerDHP/Cascade"),
    ("sources/", "historical archive: preserved source corpora on their own historical foundations"),
    ("CascadeMemory/Successor/", "the successor tree itself"),
    ("CascadeMemory/revisions/", "revision bases: snapshots a subject revision started from"),
    ("CascadeMemory/Corpus/", "maintained subjects: already one home per statement; searched, changed in place"),
    ("CascadeMemory/Inherited/", "inherited statements kept verbatim for SameStatement checks"),
    ("CascadeMemory/bridges/", "maintained subjects' bridge to an inherited source"),
    ("CascadeLab/", "tooling: the Lab's own Lean (instruments, tests, examples)"),
    ("CascadeRuntime/", "tooling: runtime closure and tests"),
    ("CascadeServer/", "tooling: server probes, proposal trials and fixtures"),
    ("ci/", "tooling: CI smoke files"),
    ("Lessons/", "lessons: presentation, not research Lean"),
    ("ce22/", "trial evidence: CE-22's competing implementation trials solve the same tasks several times by "
              "design; consolidating them would destroy the comparison (#456)"),
    (".claude/", "tooling: agent fixtures"),
]


def git(*args, check=True):
    p = subprocess.run(["git", "-C", str(REPO), *args], capture_output=True)
    if check and p.returncode:
        raise SystemExit(f"git {' '.join(args)}: {p.stderr.decode()[-400:]}")
    return p.stdout.decode("utf-8", "replace")


def refs():
    out = git("for-each-ref", "--format=%(refname) %(objectname) %(committerdate:unix)",
              "refs/remotes/origin", "refs/tags")
    rows = []
    for line in out.splitlines():
        parts = line.split()           # an annotated tag has no committer date
        name, sha, when = parts[0], parts[1], (parts[2] if len(parts) > 2 else "0")
        if name.endswith("/HEAD"):
            continue
        rows.append((name, sha, int(when or 0)))
    return sorted(rows)


def lean_tree(ref):
    out = git("ls-tree", "-r", ref)
    files = {}
    for line in out.splitlines():
        meta, path = line.split("\t", 1)
        if path.endswith(".lean"):
            files[path] = meta.split()[2]
    return files


def excluded(path):
    for prefix, why in EXCLUDED:
        if path.startswith(prefix):
            return prefix
    return None


def history_blobs(ref, path):
    """Every blob `path` has held in `ref`'s history, newest first, with the commit time of each change."""
    out = git("log", "--format=%H %ct", "--raw", "--no-abbrev", "-m", "--first-parent", ref, "--", path)
    rows, when = [], None
    for line in out.splitlines():
        if line and line[0] != ":":
            parts = line.split()
            if len(parts) == 2:
                when = int(parts[1])
        elif line.startswith(":"):
            new = line.split()[3]
            if set(new) != {"0"}:
                rows.append((new, when))
    return rows


def pin(out_path):
    if git("rev-parse", "--is-shallow-repository").strip() != "false":
        raise SystemExit("pin needs full Git history; fetch it in the source-acquisition checkout")
    ref_rows = refs()
    main_ref = "refs/remotes/origin/main"
    pinned = {name: sha for name, sha, _ in ref_rows}
    if main_ref not in pinned:
        raise SystemExit("pin needs fetched origin/main")
    main = pinned[main_ref]
    main_files = lean_tree(main)
    by_path = collections.defaultdict(lambda: collections.defaultdict(list))  # path -> blob -> [ref]
    for name, sha, when in ref_rows:
        for path, blob in lean_tree(sha).items():
            by_path[path][blob].append(name)
    files, groups = {}, collections.defaultdict(lambda: {"paths": 0, "versions": 0})
    stale_main = 0
    for path in sorted(by_path):
        versions = by_path[path]
        prefix = excluded(path)
        if prefix:
            groups[prefix]["paths"] += 1
            groups[prefix]["versions"] += len(versions)
            continue
        on_main = main_files.get(path)
        old_main = {b for b, _ in history_blobs(main, path)} if on_main else set()
        cands = {}
        for blob, holders in versions.items():
            if on_main and blob != on_main and blob in old_main:
                stale_main += 1          # a branch that was cut from an earlier main
                continue
            # when was this blob last written to this path on any ref that holds it
            best = None
            for ref in holders:
                for b, when in history_blobs(pinned[ref], path):
                    if b == blob:
                        if best is None or when > best[0]:
                            best = (when, ref)
                        break
            if best is None:             # a tag or ref whose first-parent history does not show the change
                best = (0, holders[0])
            cands[blob] = {"blob": blob, "written": best[0], "ref": best[1],
                           "refs": sorted(holders), "holders": len(holders)}
        if not cands:
            continue
        order = sorted(cands.values(), key=lambda c: (-c["written"], c["blob"]))
        live = order[0]
        files[path] = {
            "blob": live["blob"], "ref": live["ref"].replace("refs/remotes/origin/", ""),
            "commit": git("rev-parse", pinned[live["ref"]] + "^{commit}").strip(), "written": live["written"],
            "on_main": bool(on_main), "holders": live["holders"],
            "alternates": [{"blob": c["blob"], "written": c["written"],
                            "refs": [r.replace("refs/remotes/origin/", "") for r in c["refs"]]}
                           for c in order[1:]],
        }
    doc = {
        "schema": "CASCADE-CONSOLIDATION-POPULATION-1",
        "repository": "WillWhittakerDHP/Cascade-Development-Environment",
        "refs": {name.replace("refs/remotes/origin/", "").replace("refs/tags/", "tag:"): sha
                 for name, sha, _ in ref_rows},
        "refs_digest": hashlib.sha256("".join(f"{n} {s}\n" for n, s, _ in ref_rows).encode()).hexdigest(),
        "main": main,
        "excluded": {prefix: {**groups[prefix], "why": why} for prefix, why in EXCLUDED if prefix in groups},
        "stale_main_copies_ignored": stale_main,
        "counts": {"paths": len(files), "with_alternates": sum(1 for f in files.values() if f["alternates"]),
                   "alternate_versions": sum(len(f["alternates"]) for f in files.values())},
        "files": files,
    }
    pathlib.Path(out_path).write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(doc["counts"]), "excluded:", {k: v["paths"] for k, v in doc["excluded"].items()},
          "refs:", len(doc["refs"]))


def tree(pop_path, root):
    doc = json.loads(pathlib.Path(pop_path).read_text(encoding="utf-8"))
    root = REPO / root
    n = 0
    for path, f in sorted(doc["files"].items()):
        data = subprocess.run(["git", "-C", str(REPO), "cat-file", "blob", f["blob"]],
                              capture_output=True, check=True).stdout
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        n += 1
    print(f"wrote {n} files under {root}")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    here = pathlib.Path(__file__).resolve().parent
    p = sub.add_parser("pin")
    p.add_argument("--out", default=str(here / "population.json"))
    t = sub.add_parser("tree")
    t.add_argument("--population", default=str(here / "population.json"))
    t.add_argument("--root", default="CascadeMemory/Successor")
    a = ap.parse_args(argv)
    if a.cmd == "pin":
        pin(a.out)
    else:
        tree(a.population, a.root)


if __name__ == "__main__":
    sys.exit(main())
