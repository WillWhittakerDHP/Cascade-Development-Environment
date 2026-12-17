#!/usr/bin/env python3
"""Commits the records cite that this repository does not hold (CE-35), and the one way to get them.

    python3 CascadeMemory/recovery/lean_pins.py [--snapshot COMMIT] [--repo PATH]            list them
    python3 CascadeMemory/recovery/lean_pins.py --fetch                                      fetch them from origin

`objects.py` never uses the network: a cited commit that is not in the repository is reported there as
`exp_commit_missing`, missing evidence. A commission's commit can be absent only because no branch that was fetched
reaches it (a deleted branch, a pull request head). `--fetch` asks `origin` for each such commit by its id and keeps
it under `refs/recovery/pins/<commit>`, a local ref that is never pushed, so that later runs read the same history.
It belongs to the pull, before the stages run; it changes nothing on the remote and nothing in the working tree.
"""
import argparse
import pathlib
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import common            # noqa: E402
import lean_cite as LC   # noqa: E402
import lean_index as LI  # noqa: E402


def cited_commits(records):
    """{commit as cited: number of citations} over every record's citations."""
    out = {}
    for rec in records:
        for c in rec.get("citations") or []:
            _, source, build, _, _ = LC.citation_fields(c)
            m = LC.HEX.match(source if source.startswith("exp:") else build if not source else "")
            if m:
                out[m.group(1)] = out.get(m.group(1), 0) + 1
    return out


def missing(git, records):
    return {c: n for c, n in sorted(cited_commits(records).items()) if not git.commit(c)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--snapshot")
    ap.add_argument("--repo")
    ap.add_argument("--fetch", action="store_true")
    a = ap.parse_args(argv)
    snapshot = a.snapshot or common.latest_snapshot()
    if not snapshot:
        print("lean_pins: no snapshot", file=sys.stderr)
        return 2
    git = LI.Git(a.repo or common.REPO)
    absent = missing(git, common.records(snapshot))
    for c, n in absent.items():
        print(f"missing: {c} cited {n} time(s)")
    if a.fetch:
        for c in absent:
            if len(c) < 40:
                print(f"not fetched: {c} is abbreviated; a remote serves full ids only")
                continue
            r = subprocess.run(["git", "-C", git.repo, "fetch", "--quiet", "origin", f"{c}:refs/recovery/pins/{c}"],
                               capture_output=True, text=True)
            print(f"{'fetched' if r.returncode == 0 else 'not fetched'}: {c}"
                  + ("" if r.returncode == 0 else " (" + r.stderr.strip().splitlines()[-1][:120] + ")"))
    if a.fetch:
        absent = missing(LI.Git(a.repo or common.REPO), common.records(snapshot))
    print(f"cited commits: {len(cited_commits(common.records(snapshot)))}; not in the repository: {len(absent)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
