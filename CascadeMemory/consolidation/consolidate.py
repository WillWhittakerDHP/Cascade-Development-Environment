#!/usr/bin/env python3
"""The consolidation routine: one call that says where a changed definition, file or module stands, and, in an
authorized working revision, carries out what the engine can carry out and proves it changed nothing but names.

    consolidate.py [plan] [TARGET ...] [--whole-tree] [--no-build] [--fresh] [--json]
        Read-only (the default action; it never edits a tracked file).  TARGET is a file or directory of the
        tree, a module name or prefix, or a declaration name.  The affected set is the target's files, every
        file that imports one of them (directly or not) and what all of those import.  The scratch build, the
        finder's dump and the families are brought up to date for that set (only what is missing or stale),
        then the report: coverage, the families touching the set, the merges the engine supports, the ones it
        cannot carry out with the reason, and what `apply` would do.  `--no-build` reports from the results
        already there and marks what is stale or missing.

    consolidate.py apply --label LABEL --commission ID [TARGET ... | --whole-tree] [--max-rounds N] [--resume]
                         [--source-revision SHA] [--out DIR]
        Edits the working revision.  Each round: plan, `migrate.py run`, `migrate.py verify`, rebuild of what the
        round touched, then the checks: every file that compiled still compiles, every file the reader read is
        read again, every negative control still fails as recorded, no pinned file and no file beyond the round's
        reach changed, every deleted name is gone; then a checkpoint; until no supported merge is left.  A round
        that fails a check is undone file by file: only the files its engine could rewrite are put back, none is
        removed, and the text put back over is kept.  Then the account and the index are refreshed.  It never
        commits or publishes: the edits stay in the working tree for the caller to review.  One apply runs in a
        workspace at a time, and a label is not started or resumed over another label's interrupted round.

    consolidate.py status [--label LABEL] [--json]
        The last result and the checkpoints, read-only.

One verdict line ends every run, and the exit status is the verdict's:

    clean       0   every file of the affected set compiles (expected negative controls aside), nothing the engine
                    could merge, no family left unsettled
    actionable 10   the engine supports merges that `apply` would make
    incomplete 11   coverage is missing or stale, or a compiled file was not read by the finder, or a file fails
                    or is blocked, or a result could not be refreshed
    blocked    12   a family needs a merge the engine cannot carry out and no ledger has settled it
    stopped    13   a failed check (a negative control compiles or is not in the tree, a verification failed, a
                    file that compiled fails, a deleted name is still there), an error of the routine itself, no
                    progress, or --max-rounds: the checkpoint says what was kept and what was rolled back, and
                    the message gives the command that continues
    refused    14   `apply` did not start: no commission named, a working tree in an unknown state (uncommitted
                    changes, a git that cannot answer, a checkpoint the tree no longer matches where there is no
                    git), an interrupted round of this label without --resume or of another label, another
                    apply at work, a checkpoint of another foundation build
    (2 a usage error, 3 a tool that could not run: no tree here, no Lean environment, a failing stage)

When several hold, the first of these is the verdict and the line names the rest: a failed check; stale or missing
results (what is read from them cannot be relied on); supported merges (`apply` can act whatever else stands);
failing or blocked files; unsettled families.  Only `clean` is a pass.  Nothing here runs on import or by itself, and nothing is implemented twice: the build is
`tree.py`, the reading and grouping `finder.py`, the merges and their proof `migrate.py`, the standing of each
family `account.py`, the stored index `index.py`.  README.md beside this file is the manual.
"""
import argparse
import collections
import fcntl
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
import traceback

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

DATA = tree.DATA
WORK = DATA / "consolidate"                     # this routine's own scratch: results, checkpoints, logs
LEDGER = HERE / "ledger"
CONTROLS = HERE / "negative_controls.json"
CONTROLS_SCHEMA = "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1"
RESULT_SCHEMA = "CASCADE-CONSOLIDATION-RESULT-1"
CHECKPOINT_SCHEMA = "CASCADE-CONSOLIDATION-CHECKPOINT-1"
TOOLS = ("consolidate.py", "tree.py", "finder.py", "Dump.lean", "families.py", "equivalences.py", "migrate.py",
         "account.py", "index.py")
SIDE_INPUTS = ("population.json", "population.workspaces.json", "alternates.json")   # what the index is cut by
FAMILY_TOOLS = ("finder.py", "Dump.lean", "families.py", "equivalences.py")
REPORT_FILES = ("ACCOUNT.md", "account.json", "account.names.json")      # written by `account.py report`
RESIDUAL_FILES = ("RESIDUALS.md", "mapping.json", "residuals.json")       # written by `account.py residuals`
EXIT = {"clean": 0, "actionable": 10, "incomplete": 11, "blocked": 12, "stopped": 13, "refused": 14,
        "usage": 2, "tool-failure": 3}
ORDINARY = "server-ordinary"                    # the one identity whose results are the live account and index
CANDIDATE = "server-candidate"                  # a candidate foundation (candidate.py): its own directories, given by tree
SETTLED = ("justified-difference", "pinned history", "foundation", "already-done")
WAITS = ("merged on the foundation candidate", "needs-foundation")
KEPT = "recorded as a justified difference (ledger/kept.json)"
LABEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}")
COMMIT = re.compile(r"[0-9a-f]{40}")


class Halt(Exception):
    """The run ends here with this verdict; `lines` is the explanation a person reads."""

    def __init__(self, verdict, reason, lines=(), extra=None):
        super().__init__(reason)
        self.verdict, self.reason, self.lines, self.extra = verdict, reason, list(lines), dict(extra or {})


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def shown(path):
    """A path as a person in the checkout would write it."""
    path = pathlib.Path(path)
    return path.relative_to(tree.REPO).as_posix() if path.is_relative_to(tree.REPO) else str(path)


def tool_digest(names=TOOLS):
    return tree.digest_obj({n: tree.file_sha(HERE / n) for n in names if (HERE / n).is_file()})


def side_digest():
    """The lists beside the tools that decide what an index holds: the population and what is withheld."""
    return {n: tree.file_sha(HERE / n) if (HERE / n).is_file() else None for n in SIDE_INPUTS}


def dir_digest(directory):
    directory = pathlib.Path(directory)
    if not directory.is_dir():
        return None
    return tree.digest_obj({p.name: tree.file_sha(p) for p in sorted(directory.glob("*.json"))})


# -- the other tools, each run as it is run by hand

HELD = []                                       # the open lock file of a running apply (see `hold_apply`)


def hold_apply():
    """One apply at a time in a workspace.  The lock is an flock on a file of the scratch directory; every tool
    the apply starts inherits it, so an engine that outlives a killed routine still holds it, and a resume waits
    for that engine instead of rolling the tree back under it."""
    (WORK / "apply").mkdir(parents=True, exist_ok=True)
    lock = open(WORK / "apply" / "LOCK", "a")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        lock.close()
        raise Halt("refused", "an apply is at work in this workspace: another run, or the engine of one that was interrupted",
                   ["  Nothing was changed by this call.  Wait for it to end (an engine finishes its round by itself),",
                    "  then run the command again."]) from None
    HELD.append(lock)


def run_tool(name, args, tag):
    """One existing tool as its own process, its output kept in the routine's log directory.  Returns
    (exit status, output); the caller decides what a failure means."""
    logs = WORK / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    p = subprocess.run([sys.executable, "-I", "-B", str(HERE / name), *map(str, args)], capture_output=True, text=True,
                       pass_fds=[f.fileno() for f in HELD])
    text = p.stdout + (("\n" + p.stderr) if p.stderr.strip() else "")
    (logs / f"{tag}.log").write_text(f"$ {name} {' '.join(map(str, args))}\n[exit {p.returncode}]\n{text}", encoding="utf-8")
    return p.returncode, text


def must(name, args, tag, what):
    code, text = run_tool(name, args, tag)
    if code:
        tail = [ln for ln in text.strip().splitlines() if ln.strip()][-6:]
        raise Halt("tool-failure", f"{what} did not finish ({name} {args[0]}, exit {code})",
                   ["  " + ln[:300] for ln in tail] + [f"  full output: {shown(WORK / 'logs' / (tag + '.log'))}"])
    return text


def last_json(text):
    for line in reversed(text.strip().splitlines()):
        try:
            doc = json.loads(line)
        except ValueError:
            continue
        if isinstance(doc, dict):
            return doc
    return {}


def identity_of(expect_build=None):
    """(the foundation identity `tree.lean_env` selects, None) or (None, why there is no Lean environment)."""
    try:
        return tree.lean_env(expect_build)[2], None
    except SystemExit as exc:
        return None, str(exc)


# -- the tree and its imports

class Tree:
    def __init__(self):
        root = tree.ROOT
        if not root.is_dir() or not any(root.rglob("*.lean")):
            raise Halt("tool-failure", f"there is no Lean tree at {shown(root)} in this checkout",
                       ["  The consolidated tree travels on its own branch; this checkout has the tools and the",
                        "  read-only index (existing.py).  Run the routine in a workspace made from a revision that",
                        "  holds the tree, or name the tree's directory in settings.json beside the tools",
                        '  ({"tree_root": "..."}).'])
        try:
            self.g, self.external, _ = tree.graph()
        except (OSError, UnicodeDecodeError, RecursionError) as exc:
            raise Halt("tool-failure", f"the tree at {shown(root)} could not be read: {exc}") from exc
        self.files = sorted(rel for rel in self.g if not tree.outside(rel))
        self.importers = collections.defaultdict(set)
        for rel, deps in self.g.items():
            for d in deps:
                self.importers[d].add(rel)
        self._hashes = {}

    def dependents(self, seeds):
        """`seeds` and every file that imports one of them, directly or not."""
        out, todo = set(seeds), list(seeds)
        while todo:
            for rel in self.importers.get(todo.pop(), ()):
                if rel not in out:
                    out.add(rel); todo.append(rel)
        return out

    def closure(self, seeds):
        """`seeds` and everything they import inside the tree (or from a maintained subject)."""
        out, todo = set(), list(seeds)
        while todo:
            rel = todo.pop()
            if rel not in out and rel in self.g:
                out.add(rel); todo.extend(self.g[rel])
        return out

    def sha(self, rel):
        if rel not in self._hashes:
            self._hashes[rel] = tree.file_sha(tree.ROOT / rel)
        return self._hashes[rel]

    def hashes(self, rels=None):
        return {rel: self.sha(rel) for rel in sorted(self.g if rels is None else rels)}

    def digest(self):
        """One digest of every Lean file of the tree, by path and content."""
        return tree.digest_obj(self.hashes(self.files))


def research_units(dump=None):
    idx = tree.read_json((dump or DATA / "dump") / "INDEX.json")
    for uid, row in sorted((idx.get("units") or {}).items()):
        if row.get("tier") == "research" and row.get("state") == "ok" and row.get("dump"):
            yield uid, row


def not_read_by_finder(rels, states):
    """Files that compile and whose declarations the dump does not hold (the reader failed on them, or the dump
    has no unit for them), and units of the maintained subjects the reader failed on.  What is not read is in no
    family and is compared with nothing, so it is never counted as covered."""
    units = {row.get("file"): row for row in (tree.read_json(DATA / "dump" / "INDEX.json").get("units") or {}).values()}
    out = []
    for rel in sorted(rels):
        if states.get(rel) != "ok" or tree.outside(rel):
            continue
        row = units.get(tree.TREE_PREFIX + rel)
        if not row or row.get("state") != "ok" or not row.get("dump"):
            out.append({"file": rel, "unit": (row or {}).get("state") or "no unit in the dump",
                        "error": " ".join(str((row or {}).get("read_error") or "").split())[:200]})
    for file, row in sorted(units.items(), key=lambda kv: str(kv[0])):
        if row.get("tier") != "research" and row.get("state") == "read failed":
            out.append({"file": file, "unit": "read failed", "error": " ".join(str(row.get("read_error") or "").split())[:200]})
    return out


def declared(name, T):
    """Tree files declaring `name` and tree files using it, from the dump when there is one, else the declaring
    file from the committed index.  Returns (declaring files, using files, where the answer came from)."""
    import migrate
    quoted = json.dumps(name)
    by_last = "." + name
    exact, suffix, users = set(), {}, set()
    dump = DATA / "dump"
    seen_dump = False
    for uid, row in research_units(dump):
        rel = migrate.rel_of(row.get("file", ""))
        path = dump / row["dump"]
        if rel not in T.g or not path.is_file():
            continue
        seen_dump = True
        with open(path, encoding="utf-8") as lines:
            for line in lines:
                if name not in line:
                    continue
                d = json.loads(line)
                dn = migrate.shown(d["name"])
                if dn == name:
                    exact.add(rel)
                elif dn.endswith(by_last):
                    suffix.setdefault(dn, set()).add(rel)
                if quoted in line and dn != name:
                    consts = set(d["type"]["c"]) | set(d.get("value", {}).get("c", []))
                    for c in d.get("ctors", []):
                        consts.update(c.get("c", []))
                    if name in consts:
                        users.add(rel)
    if exact:
        return sorted(exact), sorted(users - exact), "the dump"
    if len(suffix) == 1:
        full, rels = next(iter(suffix.items()))
        return sorted(rels), [], f"the dump (as {full})"
    if suffix:
        raise Halt("usage", f"`{name}` is the end of several declarations' names: " + ", ".join(sorted(suffix)[:8]),
                   ["  Give the full name, or the file."])
    try:
        import existing
        ix = existing.Index()
        rows = [(name, r) for r in ix.decls.get(name, [])]
        found = sorted({migrate.rel_of(ix.units[r[0]]["file"]) for _, r in rows if r[6] and ix.units[r[0]]} - {None})
        found = [rel for rel in found if rel in T.g]
        if found:
            return found, [], f"the committed index (revision {ix.meta['source']['revision'][:12]})"
    except (SystemExit, OSError, ValueError, KeyError, TypeError):
        pass
    raise Halt("usage", f"`{name}` is not a file, directory or module of the tree, and no declaration of that name is "
               + ("in the dump or the committed index" if seen_dump else "known here (there is no dump yet, and the "
                                                                        "committed index does not hold it)"),
               ["  Name the file that declares it: consolidate.py plan " + tree.TREE_PREFIX + "<path>.lean"])


def resolve(targets, T):
    """Each target as the tree files it names.  Returns ([{target, kind, files, ...}], the files)."""
    rows, files = [], set()
    for raw in targets:
        t = raw
        p = pathlib.Path(raw)
        if p.is_absolute() and p.is_relative_to(tree.ROOT):
            t = p.relative_to(tree.ROOT).as_posix()
        elif t.startswith(tree.TREE_PREFIX):
            t = t[len(tree.TREE_PREFIX):]
        t = t.rstrip("/")
        row = {"target": raw}
        if t.endswith(".lean"):
            if t not in T.g:
                raise Halt("usage", f"no file {tree.TREE_PREFIX}{t} in the tree")
            row.update(kind="file", files=[t])
        elif any(rel.startswith(t + "/") for rel in T.files):
            row.update(kind="directory", files=[rel for rel in T.files if rel.startswith(t + "/")])
        elif any(tree.module_of(rel) == t or tree.module_of(rel).startswith(t + ".") for rel in T.files):
            row.update(kind="module", files=[rel for rel in T.files
                                             if tree.module_of(rel) == t or tree.module_of(rel).startswith(t + ".")])
        else:
            found, users, source = declared(t, T)
            row.update(kind="declaration", files=found, used_in=users, found_in=source)
        files.update(row["files"])
        rows.append(row)
    return rows, files


# -- what the build holds for each file, and whether it is current

def row_states(T, identity):
    """For every file of the tree's graph: ok, failed, blocked or cycle when the build directory holds a row made
    from exactly the file's present inputs, `stale` when it holds another, `missing` when it holds none.  Also
    returns the rows and whether the whole receipt is current."""
    receipt = tree.read_json(tree.OUT / "BUILD.json")
    rows = tree.read_json(tree.OUT / "STATUS.json")
    sources = T.hashes()
    whole = (receipt.get("state") == "complete" and receipt.get("rows") == tree.digest_obj(rows)
             and receipt.get("tool") == tree.file_sha(tree.__file__))
    foundation = identity or receipt.get("foundation")
    current = whole and receipt.get("sources") == tree.digest_obj(sources) and receipt.get("foundation") == foundation
    keys = tree.row_keys(T.g, T.external, sources, foundation) if foundation and whole else {}
    states = {}
    for rel in T.g:
        row = rows.get(rel)
        if not row or not whole:
            states[rel] = "missing" if not row else "stale"
        elif row.get("state") in ("ok", "failed"):
            fresh = row.get("key") == keys.get(rel) and (not row.get("ok") or tree.olean_of(tree.ROOT, tree.OUT, rel).is_file())
            states[rel] = row["state"] if fresh else "stale"
        else:
            states[rel] = (row.get("state") or "stale") if current else "stale"
    return states, rows, receipt, current


def controls():
    """What `negative_controls.json` declares: the negative controls (files that are meant to fail, each with the
    error it must fail with), the file's digest, and the declared history (snapshots that are not maintained and
    do not compile, each with the reason)."""
    if not CONTROLS.is_file():
        return {}, None, {}
    try:
        doc = json.loads(CONTROLS.read_text(encoding="utf-8"))
        if doc.get("schema") != CONTROLS_SCHEMA or not isinstance(doc.get("controls"), list) \
                or not isinstance(doc.get("history", []), list):
            raise ValueError(f"schema is not {CONTROLS_SCHEMA}")

        def rel_of(entry):
            return entry["file"][len(tree.TREE_PREFIX):] if entry["file"].startswith(tree.TREE_PREFIX) else entry["file"]
        out = {rel_of(c): {"reason": c.get("reason"), "expected_error": c.get("expected_error") or ""}
               for c in doc["controls"]}
        history = {rel_of(h): {"reason": h.get("reason")} for h in doc.get("history", [])}
        if set(out) & set(history):
            raise ValueError("a file is listed both as a negative control and as history: "
                             + ", ".join(sorted(set(out) & set(history))))
    except (ValueError, KeyError, TypeError, AttributeError) as exc:
        raise Halt("tool-failure", f"{shown(CONTROLS)} cannot be read as negative controls and declared history: {exc}") from exc
    return out, tree.file_sha(CONTROLS), history


def behind_history(T, states, history):
    """Files that fail as declared history, and files blocked only behind those: every import of theirs that
    does not compile is one of the two.  A file also blocked by anything else is not among them."""
    failed = {rel for rel in history if states.get(rel) == "failed"}
    memo = {}

    def only_behind(rel):
        if rel not in memo:
            memo[rel] = False                       # (an import cycle is never excluded)
            bad = [d for d in T.g.get(rel, ()) if states.get(d) != "ok"]
            memo[rel] = states.get(rel) == "blocked" and bool(bad) and all(d in failed or only_behind(d) for d in bad)
        return memo[rel]
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))
    return failed, {rel for rel in T.g if only_behind(rel)}


def coverage(T, affected, identity):
    states, rows, receipt, current = row_states(T, identity)
    listed, _, history = controls()
    out = {"counts": collections.Counter(), "failed": [], "blocked": [], "stale": [], "missing": [], "cycle": [],
           "negative_controls": {"listed_here": 0, "failed_as_expected": [], "compiled": [], "failed_otherwise": [],
                                 "not_read": [], "not_in_tree": sorted(set(listed) - set(T.g))},
           "excluded_history": {"listed_here": 0, "failed": [], "blocked_only_behind_them": [], "now_compile": [],
                                "not_in_tree": [], "compared": False}}
    nc, ex = out["negative_controls"], out["excluded_history"]
    hist_failed, hist_blocked = behind_history(T, states, history)
    for rel in sorted(affected):
        state, row = states.get(rel, "missing"), rows.get(rel) or {}
        if rel in history:
            ex["listed_here"] += 1
            if state == "ok":
                ex["now_compile"].append(rel)           # a notice; it is compared like any file
        if rel in hist_failed or rel in hist_blocked:   # declared history: named, counted apart, not compared
            ex["failed" if rel in hist_failed else "blocked_only_behind_them"].append(rel)
            out["counts"]["excluded"] += 1
            continue
        if rel in listed:
            nc["listed_here"] += 1
            errors = " ".join(str(e.get("data", "")) for e in row.get("errors") or [])
            if state == "ok":
                nc["compiled"].append(rel)
                continue
            if state == "failed" and listed[rel]["expected_error"] and listed[rel]["expected_error"] in errors:
                nc["failed_as_expected"].append(rel)
                continue
            if state == "failed":
                nc["failed_otherwise"].append({"file": rel, "expected": listed[rel]["expected_error"],
                                               "got": errors[:300]})
            else:
                nc["not_read"].append({"file": rel, "state": state})
        out["counts"][state] += 1
        if state == "failed":
            e = (row.get("errors") or [{}])[0]
            out["failed"].append({"file": rel, "line": (e.get("pos") or {}).get("line"),
                                  "error": " ".join(str(e.get("data", "")).split())[:240]})
        elif state == "blocked":
            out["blocked"].append({"file": rel, "blocked_by": row.get("blocked_by")})
        elif state in ("stale", "missing", "cycle"):
            out[state].append(rel)
    ex["not_in_tree"] = sorted(set(history) - set(T.g))
    out["counts"] = dict(sorted(out["counts"].items()))
    compiled = sum(1 for rel in T.files if states.get(rel) == "ok")
    known = sum(1 for rel in T.files if states.get(rel) in ("ok", "failed", "blocked", "cycle"))
    out["compared_with"] = {"tree_files": len(T.files), "compiled_here": compiled,
                            "not_built_here": len(T.files) - known, "partial": known < len(T.files)}
    return out, states, rows, receipt, current


# -- bringing the build, the dump and the families up to date

def dump_digest():
    idx = tree.read_json(DATA / "dump" / "INDEX.json")
    if not idx.get("units"):
        return None
    import families
    return families.h(*[r["key"] for u, r in sorted(idx["units"].items()) if r["state"] == "ok"])


def families_state():
    """fresh, stale or missing: families.json against the dump and against the tools that made it."""
    path = DATA / "families" / "families.json"
    if not path.is_file():
        return "missing"
    dig = dump_digest()
    stamp = tree.read_json(WORK / "families.stamp.json")
    if not dig or stamp != {"dump_digest": dig, "tools": tool_digest(FAMILY_TOOLS), "families": tree.file_sha(path)}:
        return "stale"                  # another dump, other tools, or a families.json this routine did not see made
    return "fresh"


def ensure(seeds, whole, opts, identity, steps):
    """The scratch build for the seeds, their dependents and what those import (or the whole tree), then the
    finder's dump and families: each stage does only what its inputs have made necessary."""
    expect = ["--expect-build", identity["build_id"]]
    args = ["build", "-j", opts.jobs, "--quiet", *expect]
    if not whole:
        args += ["--only", *sorted(seeds), "--dependents"]
    doc = last_json(must("tree.py", args, "build", "the build of the tree"))
    steps.append({"stage": "build", "modules": doc.get("modules"), "compiled": doc.get("compiled"),
                  "reused": doc.get("reused")})
    text = must("finder.py", ["dump", "-j", min(int(opts.jobs), 3), *expect], "dump", "the finder's dump")
    read = re.search(r"(\d+) units; (\d+) compiled; (\d+) to read", text)
    steps.append({"stage": "dump", "units": int(read.group(1)) if read else None,
                  "read_now": int(read.group(3)) if read else None})
    if families_state() == "fresh":
        steps.append({"stage": "families", "reused": True})
    else:
        regroup()
        steps.append({"stage": "families", "reused": False})


def regroup():
    must("finder.py", ["families"], "families", "the grouping into families")
    tree.write_json(WORK / "families.stamp.json", {"dump_digest": dump_digest(), "tools": tool_digest(FAMILY_TOOLS),
                                                   "families": tree.file_sha(DATA / "families" / "families.json")})


def engine_plan(core, whole, tag="plan"):
    """`migrate.py plan` restricted to the files asked for: the supported merges by file, and what it leaves."""
    args = ["plan"]
    if not whole:
        listing = WORK / "touching.txt"
        listing.write_text("".join(rel + "\n" for rel in sorted(core) if not tree.outside(rel)), encoding="utf-8")
        args += ["--touching-file", listing]
    summary = last_json_block(must("migrate.py", args, tag, "the engine's plan"))
    units = tree.read_json(DATA / "migrate" / "plan.json")
    judgment = json.loads((DATA / "migrate" / "judgment.json").read_text(encoding="utf-8"))
    return summary, units, judgment


def last_json_block(text):
    """`migrate.py plan` prints one indented JSON document."""
    start = text.find("{")
    try:
        return json.loads(text[start:text.rindex("}") + 1]) if start >= 0 else {}
    except ValueError:
        return {}


def family_rows(core, whole, units, judgment):
    """Every family with a member in the files asked for, with where it stands and what that means here."""
    import migrate
    doc = json.loads((DATA / "families" / "families.json").read_text(encoding="utf-8"))
    standing = {r["id"]: r for r in json.loads((DATA / "account" / "residuals.json").read_text(encoding="utf-8"))}
    supported = {dl["digest"] for dels in units.values() for dl in dels}
    left = collections.defaultdict(set)
    for j in judgment:
        left[j["digest"]].add(j["why"])
    out = []
    for f in doc["families"]:
        files = {migrate.rel_of(m["file"]) for m in f["members"]} - {None}
        if not whole and not files & core:
            continue
        s = standing.get(f["id"], {})
        status, why = s.get("status") or "not classified", s.get("why")
        lead = f.get("rank") == "lead"
        if f.get("digest") in supported:
            where = "supported"
        elif status in SETTLED or (status == "left by the engine" and left.get(f.get("digest")) == {KEPT}):
            where = "settled"
        elif lead and status in ("not examined", "left by the engine", "not classified"):
            where = "lead"
        elif status in WAITS:
            where = "waits"
        else:
            where = "blocked"
        out.append({"id": f["id"], "class": f["class"], "standing": status, "why": why, "where": where,
                    "members": [{"name": migrate.shown(m["name"]), "file": m["file"]} for m in f["members"][:6]],
                    "member_count": f["member_count"]})
    return out


def survey(T, seeds, whole, opts, identity, build=True):
    """What stands for the files asked for.  With `build`, the stages are brought up to date first, and the set
    grows by every file a supported merge of it would rewrite."""
    steps, notes = [], []
    seeds = set(seeds)
    results = {}
    for _ in range(6):
        core = set(T.g) if whole else T.dependents(seeds)
        affected = set(T.g) if whole else T.closure(core)
        if build:
            ensure(seeds, whole, opts, identity, steps)
        cov, states, rows, receipt, current = coverage(T, affected, identity)
        dump_index = tree.read_json(DATA / "dump" / "INDEX.json")
        results = {"build": "fresh" if current else ("missing" if not rows else "stale"),
                   "dump": ("missing" if not dump_index else
                            "fresh" if current and dump_index.get("build") == receipt else "stale"),
                   "families": families_state()}
        if results["dump"] != "fresh" and results["families"] == "fresh":
            results["families"] = "stale"
        # a dump that is current can still lack a file: the reader failed on it.  That file is in no family.
        cov["not_read_by_finder"] = not_read_by_finder(affected, states) if results["dump"] == "fresh" else []
        units, judgment, summary, fams = {}, [], {}, []
        if results["dump"] != "missing" and results["families"] != "missing":
            summary, units, judgment = engine_plan(core, whole)
            must("account.py", ["residuals"], "residuals", "the standing of the families")
            fams = family_rows(core, whole, units, judgment)
        grow = {rel for rel in T.dependents(set(units)) if rel in T.g} - core
        if not grow or whole or not build:
            if grow:
                notes.append(f"a supported merge would also rewrite {len(grow)} files outside the set asked for; "
                             "`apply` takes them in")
            break
        seeds |= set(units)
    else:
        raise Halt("tool-failure", "the affected set kept growing after six passes; run with --whole-tree")
    merges = [{"file": tree.TREE_PREFIX + rel, "delete": dl["old"], "kind": dl["kind"], "lines": dl["lines"],
               "survivor": dl["new"], "survivor_file": dl["survivor_file"],
               "callers_moved_in": sorted(tree.TREE_PREFIX + u for u in dl["users"] if u != rel)}
              for rel, dels in sorted(units.items()) for dl in dels]
    by_where = collections.Counter(f["where"] for f in fams)
    return {"seeds": sorted(seeds), "core": sorted(core), "affected": sorted(affected), "coverage": cov,
            "results": results, "steps": steps, "notes": notes, "engine": summary,
            "families": {"touching": len(fams), "by_class": dict(collections.Counter(f["class"] for f in fams)),
                         "by_standing": dict(by_where),
                         "unsettled": [f for f in fams if f["where"] in ("blocked", "waits")],
                         "leads_to_read": by_where.get("lead", 0)},
            "merges": merges, "would_rewrite": sorted(tree.TREE_PREFIX + rel for rel in T.dependents(set(units))),
            "plan_digest": tree.digest_obj(sorted((m["file"], m["delete"], m["survivor"]) for m in merges)),
            "states": states, "rows_ok": sorted(rel for rel in affected if states.get(rel) == "ok")}


def judge(sv, identity_problem=None):
    """The verdict of a survey, and the reasons in the order a reader needs them.  A failed check comes first.
    Results that are stale or missing come next, because nothing read from them can be relied on; then the merges
    the engine supports, since `apply` can act on them whatever else stands; then files that fail; then families
    nobody has settled."""
    cov, nc = sv["coverage"], sv["coverage"]["negative_controls"]
    counts = cov["counts"]
    failed_check, unread, failing = [], [], []
    if nc["compiled"]:
        failed_check.append(f"{len(nc['compiled'])} negative control(s) compile: " + ", ".join(nc["compiled"][:4]))
    if nc.get("not_in_tree"):
        failed_check.append(f"{len(nc['not_in_tree'])} negative control(s) are recorded and not in the tree, so the check "
                            "they make is not made: " + ", ".join(nc["not_in_tree"][:4]))
    for key, text in (("stale", "have a stale result"), ("missing", "have no result")):
        if counts.get(key):
            unread.append(f"{counts[key]} file(s) {text}")
    if cov.get("not_read_by_finder"):
        unread.append(f"{len(cov['not_read_by_finder'])} compiled file(s) the finder could not read, so their "
                      "declarations are in no family and compared with nothing")
    for name, state in sv["results"].items():
        if state != "fresh":
            unread.append(f"the {name} {'are' if name == 'families' else 'is'} {state}")
    if identity_problem:
        unread.append("the foundation build could not be identified here, so no result is known to be current")
    for key, text in (("failed", "fail"), ("blocked", "are blocked by a failing import"), ("cycle", "are in an import cycle")):
        if counts.get(key):
            failing.append(f"{counts[key]} file(s) {text}")
    if nc["failed_otherwise"]:
        failing.append(f"{len(nc['failed_otherwise'])} negative control(s) fail for another reason than the one recorded")
    failing += sv.get("not_refreshed", [])
    unsettled = sv["families"]["unsettled"]
    merges = ([f"{len(sv['merges'])} supported merge(s) in {len({m['file'] for m in sv['merges']})} file(s)"]
              if sv["merges"] else [])
    if failed_check:
        verdict, reasons = "stopped", failed_check + unread + merges + failing
    elif unread:
        verdict, reasons = "incomplete", unread + merges + failing
    elif merges:
        verdict, reasons = "actionable", merges + failing
    elif failing:
        verdict, reasons = "incomplete", failing
    elif unsettled:
        verdict, reasons = "blocked", []
    else:
        verdict = "clean"
    if unsettled:
        waits = sum(1 for f in unsettled if f["where"] == "waits")
        reasons.append(f"{len(unsettled)} family(ies) the engine cannot merge and no ledger has settled"
                       + (f" ({waits} wait on the foundation)" if waits else ""))
    if verdict == "clean":
        cw = cov["compared_with"]
        reasons = [f"{counts.get('ok', 0)} file(s) compile, nothing to merge, nothing unsettled"
                   + (f"; compared with {cw['compiled_here']} of {cw['tree_files']} tree files" if cw["partial"] else "")]
    return verdict, reasons + standing_notes(cov)


def standing_notes(cov):
    """What every verdict line says beside its reasons: expected failures, and what was declared and not compared."""
    nc, ex = cov["negative_controls"], cov["excluded_history"]
    notes = []
    if nc["failed_as_expected"]:
        notes.append(f"{len(nc['failed_as_expected'])} negative control(s) failing as expected")
    excluded = len(ex["failed"]) + len(ex["blocked_only_behind_them"])
    if excluded:
        notes.append(f"{excluded} file(s) excluded as declared history (not compared)")
    if ex["now_compile"]:
        notes.append(f"{len(ex['now_compile'])} declared history file(s) now compile: remove the exclusion")
    return notes


# -- recorded results: what was found for a target, and on which inputs

def spec_key(targets, whole):
    return tree.digest_obj(["whole"] if whole else sorted(targets))[:20]


def maintained_digest():
    """The maintained subjects' Lean, by path and content: a copy can appear there as well as in the tree."""
    import finder
    return tree.digest_obj(tree.source_hashes(tree.REPO, finder.maintained_files()))


def inputs_of(T, affected, identity):
    """What a recorded result rests on.  Beside the affected files: the dump as a whole and the maintained
    subjects (a file outside the set that gains a copy of one of its declarations changes the answer), the lists
    that cut the index, and everything that decides how the files are read."""
    return tree.digest_obj({"files": T.hashes(affected), "foundation": identity["build_id"], "tools": tool_digest(),
                            "controls": controls()[1], "ledgers": dir_digest(LEDGER),
                            "dump": dump_digest(), "maintained": maintained_digest(), "lists": side_digest(),
                            "settings": {"tree_root": tree.TREE_PREFIX, "pinned": list(tree.PINNED)}})


def unchanged(T, key, files, whole, identity):
    """The recorded clean result for this target, if its inputs are exactly what they were."""
    rec = tree.read_json(WORK / "results" / f"{key}.json")
    if not rec or rec.get("verdict") != "clean" or identity is None:
        return None
    seeds = set(rec.get("seeds", []))
    if not whole and (not set(files) <= seeds or not seeds <= set(T.g)):
        return None
    affected = set(T.g) if whole else T.closure(T.dependents(seeds))
    if sorted(affected) != rec.get("affected") or inputs_of(T, affected, identity) != rec.get("inputs"):
        return None
    return rec


def record(T, key, sv, verdict, identity, how, extra=None):
    out = WORK / "results"
    out.mkdir(parents=True, exist_ok=True)
    tree.write_json(out / f"{key}.json", {
        "schema": RESULT_SCHEMA, "verdict": verdict, "by": how, "at": now(), "seeds": sv["seeds"],
        "affected": sv["affected"], "inputs": inputs_of(T, sv["affected"], identity),
        "foundation": {"build_id": identity["build_id"], "kind": identity["kind"]},
        "notes": standing_notes(sv["coverage"]), "excluded_history": sv["coverage"]["excluded_history"],
        **(extra or {})})


def unchanged_doc(rec):
    """What a reused clean result still has to say: when it was found, and what it did not compare."""
    return {"unchanged": {"at": rec["at"], "by": rec["by"], "excluded_history": rec.get("excluded_history")},
            "verdict": "clean", "reasons": [f"unchanged since the clean result of {rec['at']}"] + rec.get("notes", [])}


# -- the report

def brief(sv):
    """The survey without the per-file tables a reader does not need twice."""
    return {k: v for k, v in sv.items() if k not in ("states", "rows_ok", "core", "affected", "seeds")} | {
        "affected_set": {"files_asked_for_and_their_dependents": len(sv["core"]), "with_what_they_import": len(sv["affected"]),
                         "files": sv["affected"] if len(sv["affected"]) <= 40 else sv["affected"][:40] + ["..."]}}


def text_report(doc):
    L = []
    t = doc.get("target") or {}
    if t:
        what = "the whole tree" if t.get("whole") else ", ".join(
            f"{r['target']} ({r['kind']}: {len(r['files'])} file(s)" + (f", found in {r['found_in']}" if r.get("found_in") else "") + ")"
            for r in t.get("resolved", []))
        L.append(f"Target: {what}")
    f = doc.get("foundation")
    if f:
        L.append(f"Foundation build: {f.get('build_id')} ({f.get('kind')})"
                 + ("" if f.get("kind") == ORDINARY else "; results of this build are kept apart from the live account and index"))
    if doc.get("unchanged"):
        u = doc["unchanged"]
        L.append(f"Unchanged since the clean result recorded {u['at']} by {u['by']}: the files, what they import, the "
                 "dump they were compared in, the maintained subjects, the foundation build, the tools, the settings, "
                 "the declared controls and history, the lists and the ledgers are the same.  Nothing was rebuilt.")
        L += history_lines(u.get("excluded_history"))
    sv = doc.get("survey")
    if sv:
        a = sv["affected_set"]
        L.append(f"Affected set: {a['files_asked_for_and_their_dependents']} file(s) asked for or importing them, "
                 f"{a['with_what_they_import']} with what they import.")
        for s in sv["steps"]:
            if s["stage"] == "build":
                L.append(f"  build: {s.get('modules')} modules, {s.get('compiled')} compiled now, {s.get('reused')} reused")
            elif s["stage"] == "dump":
                L.append(f"  dump: {s.get('units')} units, {s.get('read_now')} read now")
            else:
                L.append("  families: " + ("reused (same dump, same tools)" if s.get("reused") else "regrouped"))
        cov = sv["coverage"]
        nc = cov["negative_controls"]
        L.append("Coverage: " + (", ".join(f"{k} {v}" for k, v in cov["counts"].items()) or "no file")
                 + f"; negative controls: {len(nc['failed_as_expected'])} fail as expected, {len(nc['compiled'])} compile")
        if nc["failed_as_expected"]:
            L.append("  negative controls failing as expected: " + ", ".join(nc["failed_as_expected"]))
        cw = cov["compared_with"]
        if cw["partial"]:
            L.append(f"  Compared with {cw['compiled_here']} of {cw['tree_files']} tree files: {cw['not_built_here']} are "
                     "not built here, so a copy held only there is not seen (existing.py file PATH asks the stored "
                     "index; --whole-tree builds and compares everything).")
        for row in cov["failed"][:8]:
            L.append(f"  failed  {row['file']}:{row['line']}: {row['error']}")
        for row in cov["blocked"][:6]:
            L.append(f"  blocked {row['file']} by {', '.join(row.get('blocked_by') or [])}")
        for key in ("stale", "missing", "cycle"):
            if cov[key]:
                L.append(f"  {key}: " + ", ".join(cov[key][:6]) + (" ..." if len(cov[key]) > 6 else ""))
        L += history_lines(cov["excluded_history"])
        for rel in nc["compiled"]:
            L.append(f"  FAILED CHECK: negative control {rel} compiles; it is recorded as a file that must fail")
        for rel in nc.get("not_in_tree", []):
            L.append(f"  FAILED CHECK: negative control {rel} is recorded in negative_controls.json and is not in the "
                     "tree (renamed or removed?): restore it, or correct the record")
        for row in nc["not_read"]:
            L.append(f"  negative control {row['file']} could not be judged: its result is {row['state']}")
        for row in cov.get("not_read_by_finder", [])[:8]:
            L.append(f"  not read by the finder: {row['file']} ({row['unit']})" + (f": {row['error']}" if row["error"] else ""))
        for row in nc["failed_otherwise"]:
            L.append(f"  negative control {row['file']} fails, but not with `{row['expected']}`: {row['got'][:160]}")
        stale = [f"{k} {v}" for k, v in sv["results"].items() if v != "fresh"]
        if stale:
            L.append("Results not current: " + ", ".join(stale) + " (run without --no-build to bring them up to date)")
        fam = sv["families"]
        L.append(f"Families touching the set: {fam['touching']}"
                 + (" (" + ", ".join(f"{k} {v}" for k, v in sorted(fam["by_standing"].items())) + ")" if fam["touching"] else "")
                 + (f"; {fam['leads_to_read']} lead(s) to read, which establish nothing" if fam["leads_to_read"] else ""))
        if sv["merges"]:
            L.append(f"Supported merges: {len(sv['merges'])}.  `apply` would delete, and move the callers of:")
            for m in sv["merges"][:12]:
                L.append(f"  {m['delete']} ({m['kind']}, {m['file']}:{m['lines'][0]}) -> {m['survivor']} in {m['survivor_file']}"
                         + (f"; callers in {len(m['callers_moved_in'])} other file(s)" if m["callers_moved_in"] else ""))
            if len(sv["merges"]) > 12:
                L.append(f"  ... and {len(sv['merges']) - 12} more (--json lists all)")
            L.append(f"  It would rewrite at most {len(sv['would_rewrite'])} file(s), verify that every surviving "
                     "declaration keeps its digest, and rebuild them.")
        else:
            L.append("Supported merges: none.  `apply` would change no file.")
        blocked = [f for f in fam["unsettled"] if f["where"] == "blocked"]
        waiting = len(fam["unsettled"]) - len(blocked)
        for f in blocked[:10]:
            names = ", ".join(m["name"] for m in f["members"][:3]) + (" ..." if f["member_count"] > 3 else "")
            L.append(f"  not carried out: {f['id']} {f['class']} [{f['standing']}] {names}: {' '.join(str(f['why']).split())[:200]}")
        if len(blocked) > 10:
            L.append(f"  ... and {len(blocked) - 10} more families not carried out (--json lists all)")
        if waiting:
            L.append(f"  waiting on the foundation: {waiting} family(ies) merged on a foundation candidate that is not adopted, "
                     "or asked of the foundation; here the members still stand (--json lists them)")
        for note in sv["notes"]:
            L.append("Note: " + note)
    for line in doc.get("lines", []):
        L.append(line)
    L.append(verdict_line(doc))
    return "\n".join(L)


def history_lines(ex):
    """The declared history of a result, by name: what was left out, and that it was not compared."""
    if not ex:
        return []
    L = []
    if ex["failed"] or ex["blocked_only_behind_them"]:
        L.append(f"  Excluded as declared history, NOT COMPARED ({len(ex['failed']) + len(ex['blocked_only_behind_them'])} "
                 f"file(s); negative_controls.json, `history`): {len(ex['failed'])} listed and failing: "
                 + ", ".join(ex["failed"])
                 + (f"; {len(ex['blocked_only_behind_them'])} blocked only behind them: "
                    + ", ".join(ex["blocked_only_behind_them"]) if ex["blocked_only_behind_them"] else ""))
    for rel in ex["now_compile"]:
        L.append(f"  NOTICE: {rel} is declared history and now compiles: remove the exclusion (it is compared like any file)")
    for rel in ex["not_in_tree"]:
        L.append(f"  declared history {rel} is not in the tree")
    return L


def verdict_line(doc):
    return f"VERDICT {doc['verdict']} (exit {doc['exit']}): " + "; ".join(doc.get("reasons") or ["no reason recorded"])


def finish(doc, as_json, save=True):
    doc.setdefault("schema", RESULT_SCHEMA)
    doc.setdefault("at", now())
    doc["exit"] = EXIT[doc["verdict"]]
    if save:
        try:
            WORK.mkdir(parents=True, exist_ok=True)
            tree.write_json(WORK / "last.json", doc)
        except OSError:
            pass
    print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False) if as_json else text_report(doc))
    return doc["exit"]


# -- plan

def cmd_plan(a):
    T = Tree()
    whole = a.whole_tree
    if not whole and not a.targets:
        raise Halt("usage", "name a file, directory, module or declaration of the tree, or pass --whole-tree")
    resolved, files = ([], set(T.g)) if whole else resolve(a.targets, T)
    identity, problem = identity_of(a.expect_build)
    doc = {"action": "plan", "target": {"whole": whole, "resolved": resolved},
           "foundation": {k: identity[k] for k in ("build_id", "kind")} if identity else None}
    key = spec_key(a.targets, whole)
    if identity is None and not a.no_build:
        raise Halt("tool-failure", "there is no Lean environment here, so nothing can be built or checked",
                   ["  " + problem, "  Run it with the Lab's python_script in a research workspace: script",
                    "  CascadeMemory/consolidation/consolidate.py, args [\"plan\", ...].  With --no-build it reports from",
                    "  the results already in the workspace and says what is stale."])
    rec = None if a.fresh or a.no_build else unchanged(T, key, files, whole, identity)
    if rec:
        doc.update(unchanged_doc(rec))
        return finish(doc, a.json)
    sv = survey(T, files, whole, a, identity, build=not a.no_build)
    verdict, reasons = judge(sv, problem if identity is None else None)
    if verdict == "clean" and not a.no_build:
        record(T, key, sv, verdict, identity, "plan")
    doc.update(survey=brief(sv), verdict=verdict, reasons=reasons)
    return finish(doc, a.json)


# -- apply: the working revision, its checkpoint, the rounds

def git_state():
    """None where git does not speak for the tree (no repository holds it, as in a Lab job, or the repository
    ignores it); else what is uncommitted under the tree root and the ledgers, and the last commit that changed
    the tree.  Where a repository is there and git cannot answer (a damaged repository, one git will not read),
    the working revision is in an unknown state and the run is refused: that is never taken for "no git".  The
    tree is asked of the repository that holds it, which need not be the one that holds the tools (a Lean
    repository checked out inside this checkout answers for itself); the ledgers are asked of the tools'
    repository."""
    def refuse(what, detail):
        tail = [ln for ln in str(detail).strip().splitlines() if ln.strip()][-3:]
        raise Halt("refused", f"a git repository holds the tree and git cannot say {what}",
                   ["  " + ln[:300] for ln in tail] +
                   ["  The routine edits only a working revision whose state it can tell.  Repair the repository (or",
                    "  the permission git complains of) and run again."])

    def git(where, *args):
        try:
            return subprocess.run(["git", "-C", str(where), *args], capture_output=True, text=True)
        except OSError as exc:
            refuse("anything: git could not be run", exc)

    def held(where):
        """Whether a repository's metadata is at or above `where`."""
        where = pathlib.Path(where).resolve()
        return any((d / ".git").exists() for d in (where, *where.parents))

    def tracked(where, what):
        """Whether git speaks for `where`: inside a work tree and not ignored by it."""
        p = git(where, "rev-parse", "--is-inside-work-tree")
        if p.returncode or p.stdout.strip() != "true":
            refuse(what, p.stderr or p.stdout)
        ignored = git(where, "check-ignore", "-q", str(where))
        if ignored.returncode not in (0, 1):
            refuse(what, ignored.stderr)
        return ignored.returncode == 1

    def dirty(where, what):
        p = git(where, "status", "--porcelain", "--", str(where))
        if p.returncode:
            refuse(what, p.stderr)
        return [ln for ln in p.stdout.splitlines() if ln.strip()]

    if not held(tree.ROOT) or not tracked(tree.ROOT, "what state the tree is in"):
        return None
    tree_dirty = dirty(tree.ROOT, "what is uncommitted in the tree")
    ledgers = []
    if LEDGER.is_dir() and held(LEDGER) and tracked(LEDGER, "what state the ledgers are in"):
        ledgers = dirty(LEDGER, "what is uncommitted among the ledgers")
    last = git(tree.ROOT, "log", "-1", "--format=%H", "--", str(tree.ROOT)).stdout.strip()   # (none before a first commit)
    return {"dirty": tree_dirty + ledgers, "tree_dirty": bool(tree_dirty),
            "revision": last if COMMIT.fullmatch(last) else None}


class Checkpoint:
    def __init__(self, label):
        self.label = label
        self.dir = WORK / "apply" / label
        self.path = self.dir / "state.json"

    def load(self):
        state = tree.read_json(self.path)
        return state if state.get("schema") == CHECKPOINT_SCHEMA else None

    def save(self, state):
        self.dir.mkdir(parents=True, exist_ok=True)
        state["updated_at"] = now()
        tree.write_json(self.path, state)

    def round_dir(self, n):
        return self.dir / "rounds" / f"r{n}"

    def mark(self, state, T=None):
        """Record the tree and the ledgers as this checkpoint leaves them (file by file, beside the state)."""
        T = T or Tree()
        state["tree"] = {"digest": T.digest()}
        state["ledgers"] = dir_digest(LEDGER)
        self.dir.mkdir(parents=True, exist_ok=True)
        tree.write_json(self.dir / "tree.json", T.hashes(T.files))
        self.save(state)

    def changed_since(self, T):
        """Tree files that are not as the checkpoint left them."""
        then, here = tree.read_json(self.dir / "tree.json"), T.hashes(T.files)
        return sorted(rel for rel in set(then) | set(here) if then.get(rel) != here.get(rel))


def snapshot_sources(dest, rels):
    """The files a round's engine can rewrite, copied aside with their digests: what the round is rolled back to."""
    hashes = {}
    for rel in sorted(rels):
        target = dest / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(tree.ROOT / rel, target)
        hashes[rel] = tree.file_sha(target)
    return hashes


def restore_sources(rdir, hashes):
    """Put back the files a round's engine could rewrite, as `snapshot_sources` found them, and nothing else: no
    file is removed (the engine creates none), and no other file is read or written.  A file that is put back and
    is not as the round's start had it has its present text copied to `overwritten/` in the round's directory
    first, so that a hand edit made since is never lost.  Returns the files put back."""
    touched = []
    for rel, sha in sorted(hashes.items()):
        path = tree.ROOT / rel
        if path.is_file() and tree.file_sha(path) == sha:
            continue
        if path.is_file():
            aside = rdir / "overwritten" / rel
            aside.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, aside)
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(rdir / "pre" / rel, path)
        touched.append(rel)
    return touched


def changed_elsewhere(rdir, hashes):
    """Tree files that are not as the round's start had them and that the round's engine could not have
    rewritten: changed by hand, added, or removed.  They are reported and left as they are."""
    then = tree.read_json(rdir / "tree-before.json")
    if not then:
        return []
    here = {rel: tree.file_sha(tree.ROOT / rel) for rel in tree.files()}
    return sorted(rel for rel in set(then) | set(here) if rel not in hashes and then.get(rel) != here.get(rel))


def snapshot_dump(dest):
    """The dump as it stands, by hard links (a dump file is never rewritten): the `before` of `migrate.py verify`."""
    src = DATA / "dump"
    index = json.loads((src / "INDEX.json").read_text(encoding="utf-8"))
    shutil.rmtree(dest, ignore_errors=True)
    dest.mkdir(parents=True)
    shutil.copyfile(src / "INDEX.json", dest / "INDEX.json")
    for row in index["units"].values():
        if row.get("state") == "ok" and row.get("dump"):
            target = dest / row["dump"]
            target.parent.mkdir(parents=True, exist_ok=True)
            try:
                os.link(src / row["dump"], target)
            except OSError:
                shutil.copyfile(src / row["dump"], target)


def names_in_dump():
    """(file, shown name) of every declaration the present dump holds for the tree."""
    import migrate
    out = set()
    for uid, row in research_units():
        with open(DATA / "dump" / row["dump"], encoding="utf-8") as lines:
            for line in lines:
                d = json.loads(line)
                out.add((row["file"], migrate.shown(d["name"])))
    return out


def still_there(deleted, importers_before):
    """Deleted names that are still declared in their file, or still written in a file that could see them."""
    import migrate
    present = names_in_dump()
    anywhere = {name for _, name in present}
    found = []
    cleaned = {}
    for d in deleted:
        if (d["file"], d["name"]) in present:
            found.append(f"{d['name']} is still declared in {d['file']}")
            continue
        if d["name"] == d["survivor"] or d["name"] in anywhere:
            continue            # the survivor, or another file's own declaration, has this very name
        rel = migrate.rel_of(d["file"])
        for user in sorted({rel} | importers_before.get(rel, set())):
            path = tree.ROOT / user
            if not path.is_file():
                continue
            if user not in cleaned:
                cleaned[user] = tree.clean(path.read_text(encoding="utf-8"))
            for n, line in enumerate(cleaned[user].split("\n"), 1):
                if d["name"] in line and any(tok == d["name"] or tok.startswith(d["name"] + ".")
                                             for tok in migrate.IDENT.findall(line)):
                    found.append(f"{d['name']} is still written in {tree.TREE_PREFIX}{user}:{n}")
                    break
    return found


def roll_back(cp, state, why, retry=False):
    """Undo the round in progress: the files its engine could rewrite as they were before it, its ledger moved
    into the checkpoint.  `retry` says the round did not fail a check (it was interrupted, or a tool could not
    run), so the same plan may be tried again.  Returns the lines that say what was done."""
    rnd = state.get("in_progress")
    if not rnd:
        return []
    rdir = cp.round_dir(rnd["n"])
    touched = restore_sources(rdir, rnd["pre_hashes"])
    elsewhere = changed_elsewhere(rdir, rnd["pre_hashes"])
    ledger = LEDGER / f"{rnd['label']}.json"
    if ledger.is_file():
        shutil.move(str(ledger), str(rdir / f"ledger.{rnd['label']}.not-applied.json"))
        if LEDGER.is_dir() and not any(LEDGER.iterdir()) and rnd.get("ledger_dir_created"):
            LEDGER.rmdir()
    state["rounds"].append({"n": rnd["n"], "label": rnd["label"], "status": "rolled-back", "why": why,
                            "retry": retry, "circumstances": rnd["circumstances"], "files_restored": touched,
                            "changed_elsewhere": elsewhere[:200], "text_replaced": shown(rdir / "overwritten") if touched else None,
                            "started_at": rnd["started_at"], "finished_at": now()})
    state["in_progress"] = None
    cp.mark(state)
    lines = [f"  Round {rnd['n']} was rolled back: {len(touched)} file(s) put back as they were before it"
             + (": " + ", ".join(touched[:6]) + (" ..." if len(touched) > 6 else "") if touched else "") + "."]
    if touched:
        lines.append(f"  The text they had (the round's edits, and any made by hand since) is kept in {shown(rdir / 'overwritten')}.")
    if elsewhere:
        lines.append(f"  {len(elsewhere)} other file(s) changed since the round began and are left as they are (the round's "
                     "engine could not have written them): " + ", ".join(elsewhere[:6]) + (" ..." if len(elsewhere) > 6 else ""))
    return lines


def interrupted_elsewhere(label):
    """Labels other than this one whose round was interrupted: their unverified edits are in the tree."""
    out = []
    for path in sorted((WORK / "apply").glob("*/state.json")):
        other = tree.read_json(path)
        if other.get("schema") == CHECKPOINT_SCHEMA and other.get("label") != label and other.get("in_progress"):
            out.append(other)
    return out


def resume_command(a, state, *more):
    words = ["consolidate.py", "apply", "--label", a.label, "--commission", state.get("commission") or a.commission,
             "--resume", *more]
    return " ".join(words) + '   (python_script args: ' + json.dumps(words[1:]) + ")"


def live_directories():
    """The committed index and account, and whatever the settings name as the index when no candidate is selected:
    what only the adopted ordinary build may write."""
    ordinary = tree.settings(candidate=None, environment=False)["index"]
    return {(HERE / "index").resolve(), (tree.REPO / ordinary).resolve(), HERE.resolve()}


def destination(identity, out=None):
    """Where a run's account and index go.  Only the adopted ordinary build writes the live ones.  A candidate
    foundation writes the index directory `tree` gives it (the candidate's own); any other identity writes under
    the scratch directory, named by its build id.  A build that is not the ordinary one is refused the live
    directories whatever --out says."""
    kind = identity["kind"]
    if kind == ORDINARY and not out:
        return {"live": True, "index": tree.INDEX, "account": HERE}
    if out:
        base = pathlib.Path(out).resolve()
        dest = {"live": False, "index": base / "index", "account": base / "account"}
    elif kind == CANDIDATE:
        dest = {"live": False, "index": tree.INDEX, "account": tree.INDEX.parent / "account"}
    else:
        base = DATA / "candidates" / re.sub(r"[^A-Za-z0-9._+-]", "_", identity["build_id"])
        dest = {"live": False, "index": base / "index", "account": base / "account"}
    if kind != ORDINARY:
        live = live_directories() | (set() if kind == CANDIDATE else {tree.INDEX.resolve()})
        paths = [pathlib.Path(d).resolve() for d in (dest["index"], dest["account"])]
        if any(path == o or o in path.parents for path in paths for o in live):
            raise Halt("refused", f"{shown(dest['index'].parent)} is, or is inside, the live index or account; a {kind} build never writes there",
                       ["  The live index describes the adopted ordinary build.  Name another directory with --out, or",
                        "  leave --out out: results go to a directory of this build's own."])
    return dest


def revision_for(a, git):
    """(the commit the index will name, the note that says what the tree is beside it) or (None, why not)."""
    if a.source_revision:
        if git is None:
            return a.source_revision, ("named by whoever ran the routine as the workspace's base; the tree is that "
                                       "revision with the routine's edits, if it made any, and is identified by "
                                       "content below")
        if git["revision"] == a.source_revision and not git["tree_dirty"]:
            return a.source_revision, None
        return a.source_revision, ("named by whoever ran the routine; git has the tree at "
                                   f"{git['revision']}{' with uncommitted edits' if git['tree_dirty'] else ''}, and the "
                                   "tree is identified by content below")
    if git is None:
        return None, "there is no git here to name the tree's revision: pass --source-revision <the workspace's base commit>"
    if not git["revision"]:
        return None, "the tree is not committed yet, so no revision names it: pass --source-revision, or commit and run again"
    if git["tree_dirty"]:
        return git["revision"], ("this commit with edits not yet committed; the tree is identified by content below, "
                                 "and a run after the commit names the new revision")
    return git["revision"], None


def index_sound(IX, directory):
    try:
        return not IX.problems(directory, data=DATA)[1]
    except (SystemExit, OSError, ValueError, KeyError, TypeError):
        return False


def circumstances(sv, T, identity):
    """What a round's outcome depends on: the plan, the tree, the tools, the ledgers, the controls, the build."""
    return tree.digest_obj([sv["plan_digest"], T.digest(), tool_digest(), dir_digest(LEDGER), controls()[1],
                            identity["build_id"]])


def refresh_settings(a, identity):
    """Where this call's index goes and how it is cut: a recorded refresh answers only for the same."""
    return {"index": shown(destination(identity, a.out)["index"]), "include_unpublished": bool(a.include_unpublished),
            "workspace": a.workspace}


def refresh(a, identity, T, state, sv, whole, git, complete, git_problem=None):
    """The account and the index, for the build they were made on.  Returns the lines to report, what could not
    be refreshed, and where the results are."""
    lines, missing = [], []
    dest = destination(identity, a.out)
    settings = refresh_settings(a, identity)
    where = "the live account and index" if dest["live"] else f"{shown(dest['index'].parent)} (kept apart: {identity['kind']} build)"
    index_meta = tree.read_json(dest["index"] / "META.json")
    import index as IX
    same_tree = bool(index_meta) and index_meta.get("source", {}).get("tree_sources") == IX.tree_sources()
    if not complete:
        known = sum(1 for rel in T.files if sv["states"].get(rel) in ("ok", "failed", "blocked", "cycle"))
        lines.append(f"Account and index: left as they are.  This build holds {known} of {len(T.files)} tree files, and "
                     "an index describes the whole tree.")
        if not same_tree and (index_meta or state["edited"]):
            missing.append(f"the account and index were not refreshed (the build holds {known} of {len(T.files)} tree "
                           "files) and do not describe the tree as it is now")
            lines.append("  To build the rest and refresh them:  " + resume_command(a, state, "--whole-tree"))
        return lines, missing, None
    revision, note = (None, "git could not say what revision the tree is at: " + git_problem) if git_problem \
        else revision_for(a, git)
    if not revision:
        missing.append("the index was not refreshed: " + note)
        lines.append("Account and index: not refreshed, " + note)
        return lines, missing, None
    baseline = HERE / "baseline.declarations.json"
    stamp = {"dump": dump_digest(), "ledgers": dir_digest(LEDGER), "tools": tool_digest(), "tree": T.digest(),
             "revision": revision, "note": note, "index": str(dest["index"]), "controls": controls()[1],
             "baseline": tree.file_sha(baseline) if baseline.is_file() else None,
             "lists": side_digest(), "settings": settings}
    stamp_path = WORK / "refresh" / (tree.digest(str(dest["index"]))[:16] + ".json")
    if index_meta and tree.read_json(stamp_path) == stamp and index_sound(IX, dest["index"]):
        lines.append(f"Account and index: current in {where} (same inputs as when they were written; nothing rewritten).")
        return lines, missing, {**settings, "account": shown(dest["account"]), "revision": revision,
                                "note": note, "rewritten": False}
    expect = ["--expect-build", identity["build_id"]]
    if not whole:                                   # the whole tree, as the index describes it
        must("tree.py", ["build", "-j", a.jobs, "--quiet", *expect], "refresh-build", "the whole-tree build")
        must("finder.py", ["dump", "-j", min(int(a.jobs), 3), *expect], "refresh-dump", "the finder's dump")
        if families_state() != "fresh":
            regroup()
        sv = survey(Tree(), set(T.g), True, a, identity, build=False)
    if (HERE / "population.json").is_file():
        must("finder.py", ["coverage"], "refresh-coverage", "the coverage report")
    else:
        lines.append("  coverage report: not made (no population.json beside the tools)")
    # Only what this refresh makes is the account of this tree on this build.  The scratch directory is shared by
    # every build of the workspace, so a file an earlier run left there is neither copied nor given to the index.
    must("account.py", ["residuals"], "refresh-residuals", "the standing of the families")
    made = list(RESIDUAL_FILES)
    if baseline.is_file() and (HERE / "baseline.build.json").is_file():
        stats = next((p for p in (pathlib.Path(a.base_stats) if a.base_stats else None, HERE / "baseline.stats.json",
                                  DATA / "base-stats.json") if p and p.is_file()), None)
        if git is None and not stats:
            missing.append("the before/after account was not refreshed: without git it needs the saved baseline "
                           "figures (--base-stats FILE, made once by account.py base-stats in a git clone)")
        else:
            must("account.py", ["report", "--before", baseline, *(["--base-stats", stats] if stats else [])],
                 "refresh-account", "the before/after account")
            made += REPORT_FILES
    else:
        lines.append("  before/after account: not made (no baseline.declarations.json beside the tools)")
    if not set(REPORT_FILES) <= set(made):
        aside = DATA / "account" / "not-current"
        for name in REPORT_FILES:
            if (DATA / "account" / name).is_file():
                aside.mkdir(parents=True, exist_ok=True)
                shutil.move(str(DATA / "account" / name), str(aside / name))
        old = [name for name in REPORT_FILES if (dest["account"] / name).is_file()]
        if old:
            lines.append(f"  {', '.join(old)} in {shown(dest['account'])} were not made again by this run.")
            if not any("before/after account" in m for m in missing):
                missing.append(f"the before/after account in {shown(dest['account'])} was not made again (no baseline "
                               "beside the tools) and describes an earlier tree")
    cov, nc = sv["coverage"], sv["coverage"]["negative_controls"]
    kept = [r for r in state["rounds"] if r["status"] == "completed"]
    routine = {"routine": "consolidate.py apply", "label": a.label, "commission": a.commission,
               "verdict": judge(sv)[0], "rounds": len(kept), "declarations_deleted": len(state["deleted"]),
               "coverage": cov["counts"],
               "negative_controls": {"failed_as_expected": len(nc["failed_as_expected"]), "compiled": len(nc["compiled"])},
               "excluded_history": len(cov["excluded_history"]["failed"]) + len(cov["excluded_history"]["blocked_only_behind_them"]),
               "supported_merges_remaining": len(sv["merges"]), "families_blocked": len(sv["families"]["unsettled"]),
               "foundation": identity["build_id"], "finished_at": now()}
    dest["index"].parent.mkdir(parents=True, exist_ok=True)
    result_file = WORK / "refresh" / "routine-result.json"
    result_file.parent.mkdir(parents=True, exist_ok=True)
    tree.write_json(result_file, routine)
    args = ["build", "--source-revision", revision, "--out", dest["index"], "--routine-result", result_file]
    if note:
        args += ["--revision-note", note]
    if a.workspace:
        args += ["--workspace", a.workspace]
    if a.include_unpublished:
        args += ["--include-unpublished"]
    must("index.py", args, "refresh-index", "the index")
    code, text = run_tool("index.py", ["check", "--index", dest["index"]], "refresh-index-check")
    if code:
        raise Halt("stopped", "the index that was just written does not pass index.py check",
                   ["  " + ln[:300] for ln in text.strip().splitlines()[-4:]])
    copied = []
    dest["account"].mkdir(parents=True, exist_ok=True)
    for name in made:
        src = DATA / "account" / name
        if src.is_file() and (not (dest["account"] / name).is_file() or src.read_bytes() != (dest["account"] / name).read_bytes()):
            shutil.copyfile(src, dest["account"] / name)
            copied.append(name)
    stamp["dump"] = dump_digest()
    tree.write_json(stamp_path, stamp)
    lines.append(f"Account and index: refreshed in {where}; index.py check passes; revision named {revision[:12]}"
                 + (" (with a note: the tree has edits not yet committed)" if note else "") + ".")
    if not dest["live"]:
        lines.append("  The live account and index were not touched: they describe the adopted ordinary build.")
    return lines, missing, {**settings, "account": shown(dest["account"]), "revision": revision,
                            "note": note, "rewritten": True, "account_files": copied, "account_files_made": made}


def rounds(a, cp, state, seeds, whole, identity):
    """Survey, then one round of the engine on what the survey supports, until it supports nothing.  Returns the
    last survey and the tree it was made on.  It ends early only by raising."""
    done = 0
    while True:
        T = Tree()
        sv = survey(T, seeds, whole, a, identity)
        seeds = set(sv["seeds"])
        state.update(affected=len(sv["affected"]), controls=controls()[1])
        cp.mark(state, T)
        nc = sv["coverage"]["negative_controls"]
        if nc["compiled"] or nc["not_in_tree"]:
            raise Halt("stopped", ("a negative control compiles: " + ", ".join(nc["compiled"][:4]) if nc["compiled"] else
                                   "a negative control is recorded and not in the tree: " + ", ".join(nc["not_in_tree"][:4])),
                       ["  negative_controls.json records it as a file that must fail.  No edit was made in this round.",
                        "  Restore the control, or correct the record, then:  " + resume_command(a, state)])
        if not sv["merges"]:
            return sv, T
        if done >= a.max_rounds:
            raise Halt("stopped", f"--max-rounds {a.max_rounds} reached with {len(sv['merges'])} supported merge(s) left",
                       ["  Every finished round is verified and kept.  Continue:  " + resume_command(a, state)])
        same = circumstances(sv, T, identity)
        earlier = [r for r in state["rounds"] if r.get("circumstances") == same and r["status"] != "completed"
                   and not r.get("retry")]
        if earlier:
            raise Halt("stopped", f"no progress: round {earlier[-1]['n']} had this same plan on this same tree, with "
                       f"the same tools and ledgers, and ended {earlier[-1]['status']}",
                       ["  " + str(earlier[-1].get("why") or "it deleted nothing"),
                        "  The merges need a hand, or a recorded decision (a hand ledger, or ledger/kept.json).",
                        "  After that:  " + resume_command(a, state)])
        done += 1
        one_round(a, cp, state, T, sv, identity, whole)


def cmd_apply(a):
    if not a.label or not LABEL.fullmatch(a.label):
        raise Halt("usage", "apply needs --label NAME (letters, digits, dot, dash, underscore): it names the ledgers and the checkpoint")
    if a.source_revision and not COMMIT.fullmatch(a.source_revision):
        raise Halt("usage", "--source-revision takes a full 40-character commit")
    cp = Checkpoint(a.label)
    state = cp.load()
    commission = a.commission or (state or {}).get("commission") if a.resume else a.commission
    if not commission:
        raise Halt("refused", "apply changes Lean sources and deletes declarations: name the commission that authorizes it",
                   ["  consolidate.py apply --label " + a.label + " --commission <ID> ...",
                    "  The routine confers no authority.  It records the commission in the ledger and the checkpoint;",
                    "  whoever runs it holds the authority to change these sources under that commission."])
    a.commission = commission
    hold_apply()                                    # one apply at a time; an engine still at work holds this too
    state = cp.load()
    T = Tree()
    identity, problem = identity_of(a.expect_build)
    if identity is None:
        raise Halt("tool-failure", "there is no Lean environment here, so nothing can be built or verified", ["  " + problem])
    destination(identity, a.out)                    # refuse a wrong --out before anything is edited
    others = interrupted_elsewhere(a.label)
    if others:
        o = others[0]
        raise Halt("refused", f"round {o['in_progress']['n']} of label {o['label']} was interrupted and its edits are in the tree",
                   ["  They were not verified, and a run of another label over them could not be told apart from them.",
                    f"  Finish that label first:  consolidate.py apply --label {o['label']} --resume"])
    if a.resume and not state:
        raise Halt("refused", f"there is no checkpoint for label {a.label} to resume", ["  Start it without --resume."])
    if state and state["foundation"]["build_id"] != identity["build_id"]:
        raise Halt("refused", f"the checkpoint of label {a.label} was made on another foundation build",
                   [f"  then {state['foundation']['build_id']}, now {identity['build_id']}.  A label's rounds and ledgers",
                    "  belong to one build: start another label for this one.  Nothing was changed."])
    git = git_state()                               # (refused here if a repository is there and cannot answer)
    lines = []
    if state and state.get("in_progress"):
        if not a.resume:
            raise Halt("refused", f"round {state['in_progress']['n']} of label {a.label} was interrupted",
                       ["  Its edits are in the tree and were not verified.  --resume puts the files it could rewrite back",
                        "  as they were before it (keeping a copy of what it replaces) and continues:  " + resume_command(a, state)])
        n = state["in_progress"]["n"]
        lines.append(f"Round {n} had been interrupted before its checks finished.")
        lines += roll_back(cp, state, "interrupted before its checks finished", retry=True)
        T = Tree()
    if a.resume and (state["tree"]["digest"] != T.digest() or state.get("ledgers") != dir_digest(LEDGER)):
        differs = cp.changed_since(T)               # a hand fix after a stop is expected; it is said, not refused
        lines.append(f"Since the checkpoint, {len(differs)} tree file(s) changed"
                     + (" and the ledgers changed" if state.get("ledgers") != dir_digest(LEDGER) else "")
                     + (": " + ", ".join(differs[:6]) + (" ..." if len(differs) > 6 else "") if differs else "")
                     + ".  The run continues from the tree as it is now.")
        state.setdefault("changed_between_runs", []).append({"at": now(), "files": differs[:200]})
    if git is not None and git["dirty"] and not a.resume:
        raise Halt("refused", "there are uncommitted changes under the tree root or the ledgers",
                   ["  " + ln for ln in git["dirty"][:6]] +
                   ["  Commit or discard them first, so that what this run changes can be told apart.  To continue a",
                    "  run of this label from its checkpoint instead:  consolidate.py apply --label " + a.label + " --resume"])
    if git is None and state and not a.resume and (state["tree"]["digest"] != T.digest()
                                                   or state.get("ledgers") != dir_digest(LEDGER)):
        differs = cp.changed_since(T)               # no git to say what changed: the checkpoint is the only witness
        raise Halt("refused", f"label {a.label} has a checkpoint, and the tree or the ledgers are not as it left them",
                   ["  " + ", ".join(differs[:6]) + (" ..." if len(differs) > 6 else "")] * bool(differs) +
                   ["  There is no git here to say what changed.  --resume continues from the tree as it is and says",
                    "  which files changed:  " + resume_command(a, state),
                    "  For another piece of work, start another label."])
    whole = a.whole_tree or bool(a.resume and state and state["target"]["whole"] and not a.targets)
    targets = [] if whole else a.targets or (state["target"]["targets"] if a.resume and state else [])
    if not whole and not targets:
        raise Halt("usage", "name a file, directory, module or declaration of the tree, or pass --whole-tree")
    if a.resume and state and whole and not state["target"]["whole"]:
        lines.append("The label's target is widened to the whole tree.")       # a target may grow, never change
        state["target"] = {"whole": True, "targets": []}
    if a.resume and state and (whole != state["target"]["whole"] or sorted(targets) != sorted(state["target"]["targets"])):
        raise Halt("refused", "--resume continues the checkpoint's own target (or widens it with --whole-tree); "
                   "start another label for another target")
    resolved, files = ([], set(T.g)) if whole else resolve(targets, T)
    key = spec_key(targets, whole)
    states0 = row_states(T, identity)[0]            # what the build holds before this run builds anything
    doc = {"action": "apply", "label": a.label, "commission": a.commission,
           "target": {"whole": whole, "resolved": resolved},
           "foundation": {k: identity[k] for k in ("build_id", "kind")}, "checkpoint": shown(cp.path)}
    if state and not a.resume and (whole != state["target"]["whole"] or sorted(targets) != sorted(state["target"]["targets"])):
        state.setdefault("earlier_targets", []).append(dict(state["target"], until=now()))   # a new run of the label
        state["target"] = {"whole": whole, "targets": sorted(targets)}
    if not state:
        state = {"schema": CHECKPOINT_SCHEMA, "label": a.label, "commission": a.commission,
                 "participant": a.participant, "started_at": now(), "target": {"whole": whole, "targets": sorted(targets)},
                 "foundation": identity, "tools": tool_digest(), "git": git is not None,
                 "start": {"tree_digest": T.digest(), "revision": (git or {}).get("revision") or a.source_revision},
                 "tree": {"digest": T.digest()}, "ledgers": dir_digest(LEDGER), "rounds": [], "in_progress": None,
                 "deleted": [], "edited": False, "status": "running"}
    state.update(status="running", tools=tool_digest(), commission=a.commission)
    rec = None if a.fresh else unchanged(T, key, files, whole, identity)
    if rec and rec.get("by", "").startswith("apply") and rec.get("refresh_ok"):
        was = rec.get("refresh")        # the index it left must be this call's: same place, same cut, same revision
        if was and (was.get("revision"), was.get("note")) == revision_for(a, git) \
                and all(was.get(k) == v for k, v in refresh_settings(a, identity).items()):
            doc.update(unchanged_doc(rec), lines=lines + ["No file was edited; the account and the index were not rewritten."])
            state.update(status="clean")
            cp.mark(state, T)
            return finish(doc, a.json)
    seeds = set(files)
    a.run_id = f"{now()}-{os.getpid()}"

    def stand(halt):
        """What a run that ends early leaves: the round in progress undone, the checkpoint saying why, and lines
        that say how many rounds are kept and what the tree holds."""
        if state.get("in_progress"):
            halt.lines += roll_back(cp, state, halt.reason, retry=halt.verdict == "tool-failure")
        kept = [r for r in state["rounds"] if r["status"] == "completed"]
        state.update(status=halt.verdict, stop={"reason": halt.reason, "at": now()})
        cp.save(state)
        halt.lines.append(f"  Kept: {len(kept)} verified round(s), {len(state['deleted'])} declaration(s) deleted.  "
                          + ("Their edits are in the working tree, uncommitted; nothing else of this label is."
                             if kept else "The tree holds no edit of this label.")
                          + f"  Checkpoint: {shown(cp.path)}")
        if not any("--resume" in ln for ln in halt.lines):
            halt.lines.append("  When the cause is dealt with:  " + resume_command(a, state))
        halt.extra.update(doc, lines=lines + halt.lines, rounds=[{k: v for k, v in r.items() if k != "deleted"}
                                                                 for r in state["rounds"]])

    def unexpected(exc, where):
        """An error of the routine itself: kept in the log, and turned into a stop like any other."""
        log = WORK / "logs" / f"error-{a.label}.log"
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text("".join(traceback.format_exception(type(exc), exc, exc.__traceback__)), encoding="utf-8")
        return Halt("stopped", f"{where}: an error the routine did not expect ({type(exc).__name__}: {str(exc)[:200]})",
                    [f"  The traceback is in {shown(log)}."])

    try:
        try:
            done = rounds(a, cp, state, seeds, whole, identity)
        except Halt:
            raise
        except Exception as exc:                    # noqa: BLE001 (whatever it is, the tree is put back and it is said)
            n = (state.get("in_progress") or {}).get("n")
            raise unexpected(exc, f"round {n}" if n else "between rounds") from exc
    except Halt as halt:
        if halt.verdict in ("stopped", "tool-failure"):
            stand(halt)
        raise
    sv, T = done
    # nothing supported is left: the verdict, then the account and the index
    verdict, reasons = judge(sv)
    kept = [r for r in state["rounds"] if r["status"] == "completed"]
    # The run built the affected set and can have changed nothing else: the build holds the whole tree when every
    # other file had a current row before it started.
    complete = whole or all(states0.get(rel) in ("ok", "failed", "blocked", "cycle")
                            for rel in T.files if rel not in set(sv["affected"]))
    try:
        try:
            git_now, git_problem = git_state(), None
        except Halt as halt:                        # git answered at the start and does not now: no revision is named
            git_now, git_problem = None, halt.reason
        try:
            more, missing, refreshed = refresh(a, identity, T, state, sv, whole, git_now, complete, git_problem)
        except Halt:
            raise
        except Exception as exc:                    # noqa: BLE001
            raise unexpected(exc, "the refresh of the account and the index") from exc
    except Halt as halt:
        if halt.verdict in ("stopped", "tool-failure"):
            halt.lines.append("  The rounds are verified and kept; only the refresh of the account and the index is outstanding.")
            stand(halt)
        raise
    if missing:
        sv["not_refreshed"] = missing
        verdict, reasons = judge(sv)
    made = [f"Round {r['n']} ({r['label']}): {r['declarations_deleted']} declaration(s) deleted, "
            f"{len(r['changed_files'])} file(s) rewritten, {len(r['removed_files'])} removed; verified; ledger {r['ledger']}"
            for r in kept if r.get("run") == a.run_id]
    lines += made or ["No file was edited."]
    lines += more
    if kept:
        lines.append(f"The edits of label {a.label} are in the working tree, uncommitted and unpublished: review them, "
                     "then commit them with their ledgers.")
    state.update(status=verdict, refresh=refreshed, stop=None)
    T = Tree()
    cp.mark(state, T)
    if verdict == "clean":
        record(T, key, sv, verdict, identity, f"apply {a.label}", {"refresh_ok": not missing, "refresh": refreshed})
    doc.update(survey=brief(sv), verdict=verdict, reasons=reasons, lines=lines,
               rounds=[{k: v for k, v in r.items() if k != "deleted"} for r in state["rounds"]], refresh=refreshed)
    return finish(doc, a.json)


def one_round(a, cp, state, T, sv, identity, whole):
    """One round of the engine on the present plan, and the checks that decide whether its edits stay."""
    import migrate
    n = 1 + max([r["n"] for r in state["rounds"]] + [0])
    label = f"{a.label}-r{n}"
    while (LEDGER / f"{label}.json").exists():
        n += 1
        label = f"{a.label}-r{n}"
    rdir = cp.round_dir(n)
    shutil.rmtree(rdir, ignore_errors=True)
    (rdir / "pre").mkdir(parents=True)
    # What the engine can rewrite: the files losing a declaration and every file that imports one of them (the
    # callers it moves, the imports of a file it empties).  Those are copied aside and are all a rollback restores.
    reach = {rel for rel in T.dependents({m["file"][len(tree.TREE_PREFIX):] for m in sv["merges"]})
             if not tree.outside(rel) and (tree.ROOT / rel).is_file()}
    tree_before = T.hashes(T.files)
    tree.write_json(rdir / "tree-before.json", tree_before)
    pre_hashes = snapshot_sources(rdir / "pre", reach)
    snapshot_dump(rdir / "dump-before")
    read_before = {migrate.rel_of(row.get("file", "")) for _, row in research_units(rdir / "dump-before")} - {None}
    controls_before = set(sv["coverage"]["negative_controls"]["failed_as_expected"])
    importers_before = {rel: T.dependents({rel}) - {rel} for rel in {migrate.rel_of(m["file"]) for m in sv["merges"]}}
    state["in_progress"] = {"n": n, "label": label, "circumstances": circumstances(sv, T, identity),
                            "pre_hashes": pre_hashes, "started_at": now(),
                            "ledger_dir_created": not LEDGER.is_dir(), "planned": len(sv["merges"])}
    cp.save(state)
    args = ["run", "--label", label, "-j", a.jobs, "--expect-build", identity["build_id"], "--dirty"]
    if not whole:
        args += ["--touching-file", WORK / "touching.txt"]
    code, text = run_tool("migrate.py", args, f"run-{label}")
    if code:
        tail = [ln for ln in text.strip().splitlines() if ln.strip()][-4:]
        raise Halt("stopped", f"round {n}: the engine did not complete (migrate.py run, exit {code})",
                   ["  " + ln[:300] for ln in tail] + [f"  full output: {shown(WORK / 'logs' / ('run-' + label + '.log'))}"])
    ledger_path = LEDGER / f"{label}.json"
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    result = ledger["result"]
    deleted = [{"name": d["name"], "file": d["file"], "survivor": f["survivor"]["name"], "survivor_file": f["survivor"]["file"]}
               for f in ledger["families"] for d in f["deleted"]]
    taken_back = [{"name": d["name"], "file": d["file"], "why": (d.get("why") or {}).get("error")}
                  for f in ledger["families"] for d in f["taken_back"]]
    if not deleted:
        why = "; ".join(sorted({str(t["why"])[:160] for t in taken_back})[:3]) or "the engine planned nothing it could keep"
        restore_sources(rdir, pre_hashes)
        shutil.move(str(ledger_path), str(rdir / f"ledger.{label}.no-deletion.json"))
        if state["in_progress"]["ledger_dir_created"] and LEDGER.is_dir() and not any(LEDGER.iterdir()):
            LEDGER.rmdir()
        state["rounds"].append({"n": n, "label": label, "status": "no-deletion", "why": why,
                                "circumstances": state["in_progress"]["circumstances"],
                                "taken_back": taken_back[:50], "started_at": state["in_progress"]["started_at"],
                                "finished_at": now()})
        state["in_progress"] = None
        cp.mark(state)
        raise Halt("stopped", f"no progress: round {n} deleted nothing; the engine took back all {len(taken_back)} merge(s)",
                   ["  " + why, f"  The tree is as it was.  The engine's account of the attempt: "
                    f"{shown(rdir / ('ledger.' + label + '.no-deletion.json'))}",
                    "  These merges need a hand, or a recorded decision.  After that:  " + resume_command(a, state)])
    # the checks that decide whether the round stays
    code, text = run_tool("migrate.py", ["verify", rdir / "dump-before", DATA / "dump"], f"verify-{label}")
    compared = last_json_block(text)
    if not isinstance(compared.get("changed"), int) or bool(code) != bool(compared["changed"]):
        tail = [ln for ln in text.strip().splitlines() if ln.strip()][-6:]
        raise Halt("tool-failure", f"round {n}: the comparison of the surviving declarations did not finish "
                   f"(migrate.py verify, exit {code}), so nothing says they are unchanged",
                   ["  " + ln[:300] for ln in tail] + [f"  full output: {shown(WORK / 'logs' / ('verify-' + label + '.log'))}"])
    if compared["changed"]:
        raise Halt("stopped", f"round {n}: {compared['changed']} surviving declaration(s) changed (migrate.py verify)",
                   ["  " + str(name)[:300] for name in compared.get("first", [])[:6]])
    T2 = Tree()
    states = row_states(T2, identity)[0]
    broken = sorted(rel for rel in sv["rows_ok"] if rel in T2.g and states.get(rel) != "ok")
    broken += [rel for rel in result.get("previously_ok_now_not", []) if rel not in broken]
    if broken:
        raise Halt("stopped", f"round {n}: {len(broken)} file(s) that compiled before it do not now",
                   ["  " + rel + " (" + str(states.get(rel)) + ")" for rel in broken[:8]])
    # the comparison above speaks only for what the reader read: every file it read before, and every file the
    # round could rewrite, must be read now
    unread = [row for row in not_read_by_finder({rel for rel in read_before | reach if rel in T2.g}, states)
              if row["file"] in T2.g]
    if unread:
        raise Halt("stopped", f"round {n}: the finder could not read {len(unread)} file(s) after the round, so nothing "
                   "says their declarations are unchanged",
                   ["  " + row["file"] + " (" + row["unit"] + ")" + (": " + row["error"] if row["error"] else "") for row in unread[:8]])
    nc = coverage(T2, {rel for rel in sv["affected"] if rel in T2.g}, identity)[0]["negative_controls"]
    lost = sorted(controls_before - set(nc["failed_as_expected"])) + nc["not_in_tree"]
    if lost:
        raise Halt("stopped", f"round {n}: {len(lost)} negative control(s) no longer fail as recorded: " + ", ".join(lost[:4]),
                   ["  A control is a file that must fail with its recorded error; the round changed that."])
    now_hashes = T2.hashes(T2.files)
    differing = sorted(rel for rel in set(tree_before) | set(now_hashes) if tree_before.get(rel) != now_hashes.get(rel))
    held = [rel for rel in differing if tree.pinned(rel)]
    if held:
        raise Halt("stopped", f"round {n}: pinned material of the tree was changed: " + ", ".join(held[:6]),
                   ["  Files named by the `pinned` setting are kept as they came; the engine is meant to leave them out."])
    beyond = [rel for rel in differing if rel not in pre_hashes]
    if beyond:
        raise Halt("stopped", f"round {n}: {len(beyond)} file(s) the round's merges could not have rewritten changed while "
                   "it ran: " + ", ".join(beyond[:6]),
                   ["  By hand, by another process, or by the engine beyond its plan: the round is not kept."])
    lingering = [f"{d['name']} is still declared in {d['file']}" for d in result.get("deleted_names_still_declared", [])]
    lingering += still_there(deleted, importers_before)
    if lingering:
        raise Halt("stopped", f"round {n}: {len(lingering)} deleted name(s) are still there",
                   ["  " + ln for ln in sorted(set(lingering))[:8]])
    # it stays: keep what is needed to undo it, record it, and say who authorized it
    changed = sorted(rel for rel in pre_hashes if rel in now_hashes and now_hashes[rel] != pre_hashes[rel])
    removed = sorted(rel for rel in pre_hashes if rel not in now_hashes)
    for rel in pre_hashes:
        if rel not in changed and rel not in removed:
            (rdir / "pre" / rel).unlink()
    shutil.rmtree(rdir / "dump-before", ignore_errors=True)
    ledger["authority"] = {"commission": a.commission, "participant": a.participant, "routine": "consolidate.py apply",
                           "label": a.label, "round": n,
                           "checks": ["migrate.py verify", "every file that compiled still compiles",
                                      "every file read before, and every file the round could rewrite, is read after",
                                      "every negative control still fails as recorded",
                                      "no pinned file and no file beyond the round's reach changed",
                                      "every deleted name is gone"]}
    ledger_path.write_text(json.dumps(ledger, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    state["rounds"].append({"n": n, "label": label, "status": "completed",
                            "circumstances": state["in_progress"]["circumstances"], "declarations_deleted": len(deleted),
                            "merges_taken_back": len(taken_back), "deleted": deleted, "changed_files": changed,
                            "removed_files": removed, "prior_text": shown(rdir / "pre"), "ledger": shown(ledger_path),
                            "run": a.run_id, "started_at": state["in_progress"]["started_at"],
                            "finished_at": now()})
    state["deleted"] += deleted
    state["edited"] = True
    state["in_progress"] = None
    cp.mark(state, T2)


# -- status

def cmd_status(a):
    last = tree.read_json(WORK / "last.json")
    labels = sorted(p.parent.name for p in (WORK / "apply").glob("*/state.json")) if (WORK / "apply").is_dir() else []
    if a.label:
        labels = [x for x in labels if x == a.label]
    states = [Checkpoint(x).load() for x in labels]
    doc = {"schema": RESULT_SCHEMA, "action": "status", "scratch": shown(WORK), "last_result": last or None,
           "checkpoints": [{k: s.get(k) for k in ("label", "commission", "status", "started_at", "updated_at", "target",
                                                   "stop", "refresh")}
                           | {"foundation": {k: s["foundation"].get(k) for k in ("build_id", "kind")},
                              "rounds": [{k: r.get(k) for k in ("n", "label", "status", "declarations_deleted", "why",
                                                                 "changed_files", "removed_files", "ledger", "prior_text")}
                                         for r in s["rounds"]],
                              "interrupted_round": (s.get("in_progress") or {}).get("n"),
                              "declarations_deleted": len(s.get("deleted", []))}
                           for s in states if s]}
    if a.json:
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
        return 0
    L = [f"Consolidation routine: results under {doc['scratch']} (scratch; nothing here is committed)."]
    if last:
        L.append(f"Last result ({last.get('action')}, {last.get('at')}):")
        L += ["  " + ln for ln in text_report(last).split("\n")]
    else:
        L.append("No plan or apply has been run in this workspace.")
    for s in doc["checkpoints"]:
        L.append(f"Checkpoint {s['label']} (commission {s['commission']}): {s['status']}; "
                 f"{s['declarations_deleted']} declaration(s) deleted over {sum(1 for r in s['rounds'] if r['status'] == 'completed')} "
                 f"verified round(s); foundation {s['foundation']['build_id']} ({s['foundation']['kind']}); updated {s['updated_at']}")
        for r in s["rounds"]:
            L.append(f"  round {r['n']} {r['status']}" + (f": {r['declarations_deleted']} deleted, ledger {r['ledger']}, prior text "
                     f"of {len(r['changed_files']) + len(r['removed_files'])} file(s) in {r['prior_text']}" if r["status"] == "completed"
                     else f": {r.get('why')}"))
        if s["interrupted_round"]:
            L.append(f"  round {s['interrupted_round']} was interrupted: apply --label {s['label']} --resume rolls it back and continues")
        if s.get("stop"):
            L.append(f"  stopped: {s['stop']['reason']}")
        if s.get("refresh"):
            L.append(f"  account and index: {s['refresh'].get('index')} at revision {str(s['refresh'].get('revision'))[:12]}")
    if a.label and not doc["checkpoints"]:
        L.append(f"No checkpoint for label {a.label}.")
    print("\n".join(L))
    return 0


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if not argv or argv[0] not in ("plan", "apply", "status", "-h", "--help"):
        argv = ["plan", *argv]                      # the default action is the read-only one
    ap = argparse.ArgumentParser(prog="consolidate.py", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("plan", "apply"):
        p = sub.add_parser(name, description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
        p.add_argument("targets", nargs="*", metavar="TARGET", help="a file or directory of the tree, a module name or prefix, or a declaration name")
        p.add_argument("--whole-tree", action="store_true", help="every file of the tree")
        p.add_argument("-j", "--jobs", default="4", help="parallel compiles (default 4)")
        p.add_argument("--expect-build", help="assert the workspace's exact foundation build id (needed for any build other than the adopted one)")
        p.add_argument("--fresh", action="store_true", help="do not reuse a recorded clean result")
        p.add_argument("--json", action="store_true", help="one JSON document instead of the report")
        if name == "plan":
            p.add_argument("--no-build", action="store_true", help="report from the results already there; build nothing")
        else:
            p.add_argument("--label", help="names this run's ledgers (LABEL-rN) and its checkpoint")
            p.add_argument("--commission", help="the commission that authorizes the change; recorded in the ledger and the checkpoint")
            p.add_argument("--participant", help="who runs it, for the record")
            p.add_argument("--max-rounds", type=int, default=8)
            p.add_argument("--resume", action="store_true", help="continue this label from its checkpoint")
            p.add_argument("--source-revision", help="the commit the tree is at, where git cannot say (a Lab workspace)")
            p.add_argument("--workspace", help="the Lab workspace, for the index's record")
            p.add_argument("--out", help="write the account and index under this directory instead")
            p.add_argument("--base-stats", help="saved baseline figures for the account, where there is no git")
            p.add_argument("--include-unpublished", action="store_true", help="passed to index.py build (see README: unpublished sources)")
    p = sub.add_parser("status", help="the last result and the checkpoints, read-only")
    p.add_argument("--label")
    p.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    try:
        return {"plan": cmd_plan, "apply": cmd_apply, "status": cmd_status}[a.cmd](a)
    except Halt as halt:
        doc = dict(halt.extra)
        doc.update(action=doc.get("action") or a.cmd, verdict=halt.verdict, reasons=[halt.reason])
        doc["lines"] = doc.get("lines") or halt.lines
        return finish(doc, getattr(a, "json", False), save=halt.verdict not in ("usage",))
    except SystemExit as exc:                       # a tool imported here refused: say it plainly
        if isinstance(exc.code, int) or exc.code is None:
            raise
        return finish({"action": a.cmd, "verdict": "tool-failure", "reasons": [str(exc.code)]}, getattr(a, "json", False))


if __name__ == "__main__":
    sys.exit(main())
