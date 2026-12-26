#!/usr/bin/env python3
"""Every tracked path belongs to a registered directory with a current reader.

    check_tree.py [--repo DIR] [--register FILE] [--table]

`ci/tree.json` lists the directories of this repository.  An entry is

    {"path": "scripts/tests/", "class": "engineering", "readers": ["CascadeServer/config/landing.json"], "holds": "…"}

A `path` ending in `/` covers what is under it, any other path that one file, and `"."` the files at the root.
`"served": true` at the top says that investigators are served this tree: the gateway reads it from a commit before it
gives that commit to one, as a revision or as a workspace's base (core.served).
Two optional keys narrow an entry: `"files_only": true` covers only the files directly in the directory, and `"suffixes": [".lean"]` only
files with those endings.  A tracked path belongs to the entry with the longest `path` above it, and to no other: if
that entry's keys leave it out, it is not covered.

An entry covers code and data, told by the endings in CODE; a `.json` is data only if it holds an object or a list.  Any
other file, whatever its ending or without one, may be a text or an archive of texts, and what stands in an entry of
class `guidance` is read as one whatever it is: such a file is also named itself, in `GUIDANCE/reachable.json` (what an investigator reaches,
checked by check_guidance.py) or in the register's `named` (every other such file).

A reader is a tracked file that uses the directory: code, a workflow, a deploy step, a module that imports it, or a
document that sends its reader there.  It must stand outside the directory and name it.

Refused (exit 1): a register without `served`; a tracked path that no entry covers; one that must be named and
is not; a name in `named` that is not tracked; an entry without a reader, or whose reader is not tracked,
stands inside the directory or does not name it; a class that is not allowed in the live tree; an entry that covers
nothing."""
import argparse
import json
import pathlib
import re
import subprocess
import sys

SCHEMA = "CASCADE-TREE-1"
# What the live tree may hold.  The register cannot widen this: a new class is a change to this file.
ALLOWED = {
    "current mathematics": "Lean the corpus compiles, and what it imports",
    "engineering": "code, configuration, releases and locks that build, serve, check or deploy, and their manuals",
    "guidance": "instructions a session or a person reads now",
    "test fixture": "inputs a test or a check runs on",
    "evidence": "measurements, receipts, digests and witnesses that something reads now",
}

CODE = (".lean", ".py", ".sh", ".js", ".css", ".cpp", ".json", ".sha256", ".service", ".timer", ".slice")
WORKFLOW = re.compile(r"\.github/workflows/[\w-]+\.yml")
REACHABLE = "GUIDANCE/reachable.json"


def tracked(repo):
    out = subprocess.run(["git", "-C", str(repo), "ls-files", "-z"], check=True, capture_output=True, text=True).stdout
    return [p for p in out.split("\0") if p]


def owner(path, entries):
    """The entry with the longest directory above `path`, or None."""
    above = [e for e in entries if (e["path"] == "." and "/" not in path) or
             path == e["path"] or
             (e["path"].endswith("/") and path.startswith(e["path"]))]
    return max(above, key=lambda e: len(e["path"]), default=None)


def covers(entry, path):
    if entry is None:
        return False
    if entry.get("files_only") and "/" in path[len(entry["path"]):] and entry["path"] != ".":
        return False
    return not entry.get("suffixes") or path.endswith(tuple(entry["suffixes"]))


def data(text):
    try:
        return isinstance(json.loads(text), (dict, list))
    except ValueError:
        return False


def problems(register, paths, read):
    """What is wrong, as sentences.  `paths`: the tracked paths; `read(path)`: a tracked file's text."""
    if register.get("schema") != SCHEMA or not isinstance(register.get("entries"), list):
        return [f"the register is not a {SCHEMA} document with `entries`"]
    bad, entries, known = [], [], set(paths)
    if register.get("served") is not True:
        bad.append("the register does not say `served`: no investigator could be given this commit")
    for e in register["entries"]:
        where = e.get("path") if isinstance(e, dict) else None
        if not isinstance(where, str) or not where or where.startswith("/"):
            bad.append(f"entry {e!r}: `path` must be `.`, a directory ending in `/` or a file, from the repository")
        elif any(x["path"] == where for x in entries):
            bad.append(f"{where}: registered twice")
        else:
            entries.append(e)
    listed = register.get("named") or []
    bad += [f"{p}: named in the register, not tracked" for p in listed if p not in known]
    named = {*listed, *(json.loads(read(REACHABLE)) if REACHABLE in known else ())}
    bad += [f"{p}: neither code nor data, and named nowhere" for p in paths if not p.endswith(CODE) and not WORKFLOW.fullmatch(p) and p not in named]
    bad += [f"{p}: not the data its ending says, and named nowhere" for p in paths if p.endswith(".json") and p not in named and not data(read(p))]
    used = {e["path"]: 0 for e in entries}
    for p in paths:
        e = owner(p, entries)
        if covers(e, p):
            used[e["path"]] += 1
            if e.get("class") == "guidance" and p.endswith(CODE) and p not in named:
                bad.append(f"{p}: stands among the guidance, and named nowhere")
        else:
            bad.append(f"{p}: no entry covers it" + (f" ({e['path']} does not take it)" if e else ""))
    for e in entries:
        where = e["path"]
        if e.get("class") not in ALLOWED:
            bad.append(f"{where}: class {e.get('class')!r} is not allowed in the live tree ({', '.join(ALLOWED)})")
        if not used[where]:
            bad.append(f"{where}: covers no tracked path; remove the entry")
        if where == ".":
            continue                    # the root's files are what a session, git and the tools open first
        readers = e.get("readers")
        if not isinstance(readers, list) or not readers:
            bad.append(f"{where}: no reader")
            continue
        name = where.rstrip("/").split("/")[-1]
        for r in readers:
            if r not in known:
                bad.append(f"{where}: its reader {r} is not a tracked file")
            elif r.startswith(where) and not (e.get("files_only") and "/" in r[len(where):]):
                bad.append(f"{where}: its reader {r} stands inside it")
            elif name not in read(r):
                bad.append(f"{where}: its reader {r} does not name it")
    return bad


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[1])
    ap.add_argument("--register", type=pathlib.Path, help="default: ci/tree.json of the repository")
    ap.add_argument("--table", action="store_true", help="print the register with the number of files in each entry")
    a = ap.parse_args(argv)
    register = json.loads((a.register or a.repo / "ci/tree.json").read_text(encoding="utf-8"))
    paths = tracked(a.repo)
    bad = problems(register, paths, lambda p: (a.repo / p).read_text(encoding="utf-8", errors="replace"))
    if a.table:
        entries = [e for e in register["entries"] if isinstance(e, dict) and "path" in e]
        for e in entries:
            n = sum(1 for p in paths if owner(p, entries) is e)
            print(f"{e['path']}\t{n}\t{e.get('class')}\t{', '.join(e.get('readers') or [])}\t{e.get('holds', '')}")
    for b in bad[:60]:
        print("REFUSED " + b)
    if len(bad) > 60:
        print(f"… and {len(bad) - 60} more")
    print(f"{len(paths)} tracked paths, {len(register.get('entries') or [])} entries: "
          + (f"{len(bad)} problem(s)" if bad else "every path is registered, read and of an allowed class"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
