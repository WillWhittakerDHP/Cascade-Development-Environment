#!/usr/bin/env python3
"""Commits the records cite that this repository does not hold (CE-35), and the one way to get them.

    python3 CascadeMemory/recovery/lean_pins.py [--snapshot COMMIT] [--repo PATH]            list missing ones
    python3 CascadeMemory/recovery/lean_pins.py --snapshot ID --repo SOURCE --fetch        fetch into a source checkout

`objects.py` never uses the network: a cited commit that is not in the repository is reported there as
`exp_commit_missing`, missing evidence. A commission's commit can be absent only because no branch that was fetched
reaches it (a deleted branch, a pull request head). `--fetch` asks `origin` for each such commit by its id and keeps
it under `refs/recovery/pins/<commit>`, a local ref that is never pushed, so that later runs read the same history.
Use a separate source checkout, then make a fresh pull to capture the newly available objects. It changes no remote or working-tree files.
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
    snap = common.snapshot_dir(snapshot)
    if a.fetch and not a.repo:
        ap.error("--fetch requires a separate explicit source checkout")
    if a.repo and pathlib.Path(a.repo).resolve().is_relative_to(common.data_root()):
        ap.error("use a source checkout outside the private recovery data directory")
    if a.repo:
        git = LI.Git(a.repo)
    elif (snap / "history.git").is_dir():
        git = LI.Git(snap / "history.git", common.pins(snapshot)["repository"]["cited_commits"])
    else:
        ap.error("older snapshots require --repo")
    records = common.records(snapshot)
    absent = missing(git, records)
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
        absent = missing(LI.Git(a.repo), records)
    print(f"cited commits: {len(cited_commits(records))}; not in the repository: {len(absent)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
