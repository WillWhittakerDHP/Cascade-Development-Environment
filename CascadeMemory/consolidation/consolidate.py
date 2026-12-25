#!/usr/bin/env python3
"""The consolidation routine: one call that says where a changed definition, file or module stands, and, in an
authorized working revision, carries out what the engine can carry out and proves it changed nothing but names.

    consolidate.py [plan] [TARGET ...] [--whole-tree] [--no-build] [--no-widen] [--fresh] [--json]
        Read-only (the default action; it never edits a tracked file).  TARGET is a file or directory of the
        tree, a module name or prefix, or a declaration name.  The affected set is the target's files, every
        file that imports one of them (directly or not) and what all of those import; and, unless --no-widen,
        the tree files outside it that the stored index names as holding copies of the target's declarations
        (asked with existing.py's own lookup).  The scratch build, the finder's dump and the families are
        brought up to date for that set (only what is missing or stale), then the report: coverage of the
        tree files and of the maintained files outside the tree, the families touching the set, the merges
        the engine supports, the ones an apply already tried here and took back, the ones the engine cannot
        carry out with the reason, and what `apply` would do.  `--no-build` reports from the results already
        there and marks what is stale or missing.

    consolidate.py apply --label LABEL --commission ID [TARGET ... | --whole-tree] [--max-rounds N] [--resume]
                         [--source-revision SHA] [--out DIR]
        Edits the working revision.  Each round: plan, `migrate.py run`, `migrate.py verify`, rebuild of what the
        round touched, then the checks: every file that compiled still compiles, every file the reader read is
        read again, every negative control still fails as recorded, no file beyond the round's
        reach changed, every deleted name is gone; then a checkpoint; until no supported merge is left.  A round
        that fails a check is undone file by file: only the files its engine could rewrite are put back, none is
        removed, and the text put back over is kept.  Then the index is refreshed.  It never
        commits or publishes: the edits stay in the working tree for the caller to review.  One apply runs in a
        workspace at a time, and a label is not started or resumed over another label's interrupted round.

    consolidate.py status [--label LABEL] [--json] [--expect-build ID]
        What is running now (since when, at which stage), the last finished result and the checkpoints,
        read-only.  A plan or an apply goes on when a client stops waiting for it; this says whether it is
        running, finished or interrupted.  With --expect-build, a place on another build says so and exits 3.

The report is short (the Lab returns the end of what a script prints): each list of names shows a few and how
many more there are, and `--json` lists all.

One verdict line ends every run, and the exit status is the verdict's:

    clean       0   every file of the affected set compiles (expected negative controls aside), nothing the engine
                    could merge, no family it was asked to merge and cannot
    actionable 10   the engine supports merges that `apply` would make
    incomplete 11   coverage is missing or stale, or a compiled file was not read by the finder, or a file of the
                    tree or of the maintained subjects fails or is blocked, or copies outside the built set could
                    not be looked for, or a result could not be refreshed
    blocked    12   a family needs a merge the engine cannot carry out, or every
                    merge the engine would plan was already tried on this same tree and taken back
    stopped    13   a failed check (a negative control compiles or is nowhere, a verification failed, a
                    file that compiled fails, a deleted name is still there), an error of the routine itself, no
                    progress, or --max-rounds: the checkpoint says what was kept and what was rolled back, and
                    the message gives the command that continues
    refused    14   the call did not start: another plan or apply at work in the workspace; for `apply` also no
                    commission named, a working tree in an unknown state (uncommitted
                    changes, a git that cannot answer, a checkpoint the tree no longer matches where there is no
                    git), an interrupted round of this label without --resume or of another label, another
                    apply at work, a checkpoint of another foundation build
    (2 a usage error, 3 a tool that could not run: no tree here, no Lean environment, a failing stage)

When several hold, the first of these is the verdict and the line names the rest: a failed check; stale or missing
results (what is read from them cannot be relied on); supported merges (`apply` can act whatever else stands);
failing or blocked files; families it cannot merge.  Only `clean` is a pass.  Nothing here runs on import or by itself, and nothing is implemented twice: the build is
`tree.py`, the reading and grouping `finder.py`, the merges and their proof `migrate.py`, the stored index `index.py`.  README.md beside this file is the manual.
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
RUNS = DATA / "migrate" / "runs"                 # what `migrate.py run` says it did, by label
CONTROLS = HERE / "negative_controls.json"
CONTROLS_SCHEMA = "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1"
RESULT_SCHEMA = "CASCADE-CONSOLIDATION-RESULT-1"
CHECKPOINT_SCHEMA = "CASCADE-CONSOLIDATION-CHECKPOINT-1"
TOOLS = ("consolidate.py", "tree.py", "finder.py", "Dump.lean", "families.py", "equivalences.py", "migrate.py",
         "index.py")
SIDE_INPUTS = ("withheld.json",)   # what the index is cut by
FAMILY_TOOLS = ("finder.py", "Dump.lean", "families.py", "equivalences.py")
EXIT = {"clean": 0, "actionable": 10, "incomplete": 11, "blocked": 12, "stopped": 13, "refused": 14,
        "usage": 2, "tool-failure": 3}
ORDINARY = "server-ordinary"                    # the one identity whose results are the live index
CANDIDATE = "server-candidate"                  # a candidate foundation (candidate.py): its own directories, given by tree
LABEL = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}")
COMMIT = re.compile(r"[0-9a-f]{40}")


class Halt(Exception):
    """The run ends here with this verdict; `lines` is the explanation a person reads."""

    def __init__(self, verdict, reason, lines=(), extra=None, save=True):
        super().__init__(reason)
        self.verdict, self.reason, self.lines, self.extra = verdict, reason, list(lines), dict(extra or {})
        self.save = save                        # False: said, and not recorded as this workspace's last result


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


SHOWN = 3                                       # names of a list the report writes out; --json has them all


def some(names, limit=SHOWN):
    """The first few of a list of names and how many more there are: the Lab returns the end of a report, so a
    report is kept short enough for its beginning to arrive."""
    names = [str(n) for n in names]
    more = len(names) - limit
    return ", ".join(names[:limit]) + (f" +{more} more (--json)" if more > 0 else "")


def shown(path):
    """A path as a person in the checkout would write it."""
    path = pathlib.Path(path)
    return path.relative_to(tree.REPO).as_posix() if path.is_relative_to(tree.REPO) else str(path)


def tool_digest(names=TOOLS):
    return tree.digest_obj({n: tree.file_sha(HERE / n) for n in names if (HERE / n).is_file()})


def side_digest():
    """The lists beside the tools that decide what an index holds: the population and what is withheld."""
    return {n: tree.file_sha(HERE / n) if (HERE / n).is_file() else None for n in SIDE_INPUTS}


# -- the other tools, each run as it is run by hand

HELD = []                                       # the open lock files of this run (see `hold_apply`, `hold_run`)
RUN_LOCK = WORK / "RUN.lock"                    # held, by flock, for as long as a plan or an apply is at work
RUN_MARK = WORK / "running.json"                # what that run is and where it has got to; removed when it ends
RUN = {"lock": None, "doc": None, "prefix": ""}
STAGES = {"build": "building the affected files (tree.py build)",
          "build-added": "building the files the stored index names as holding copies (tree.py build)",
          "dump": "reading the compiled files (finder.py dump)",
          "families": "grouping the declarations into families (finder.py families)",
          "plan": "the engine's plan (migrate.py plan)",
          "run": "the engine at work on the tree (migrate.py run)",
          "verify": "comparing the surviving declarations (migrate.py verify)",
          "refresh-build": "building the whole tree (tree.py build)",
          "refresh-dump": "reading the whole tree (finder.py dump)",
          "refresh-index": "writing the index (index.py build)",
          "refresh-index-check": "checking the index (index.py check)"}


def lock_held(path):
    """Whether some process holds the flock on `path` now.  Asked with a shared lock, never kept."""
    try:
        f = open(path, "r")
    except OSError:
        return False
    try:
        fcntl.flock(f, fcntl.LOCK_SH | fcntl.LOCK_NB)
    except BlockingIOError:
        return True
    else:
        fcntl.flock(f, fcntl.LOCK_UN)
        return False
    finally:
        f.close()


def run_state():
    """None when no plan or apply is recorded as under way here; else its marker, with `alive` true when a process
    still holds the run lock (the routine itself, or a tool it started) and false when none does: then the run
    ended without removing its marker, which is what an interruption leaves."""
    mark = tree.read_json(RUN_MARK)
    if not mark:
        return None
    alive = lock_held(RUN_LOCK)
    if not alive and not RUN_MARK.is_file():
        return None                             # it finished between the two looks
    return dict(mark, alive=alive)


def running_words(mark):
    label = f" --label {mark['label']}" if mark.get("label") else ""
    return (f"{mark.get('action')}{label} has been running since {mark.get('started_at')}; stage: {mark.get('stage')} "
            f"(since {mark.get('stage_at')})")


def hold_run(action, label=None, words=()):
    """One plan or apply at a time in a scratch directory: they share its build, dump and families.  The lock is an
    flock, inherited by every tool the run starts, so it is held exactly as long as something of the run is alive;
    the marker beside it says what the run is and which stage it has reached, for `status`."""
    WORK.mkdir(parents=True, exist_ok=True)
    lock = open(RUN_LOCK, "a")
    for attempt in range(10):                   # (a `status` looking at the lock holds it for an instant)
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            break
        except BlockingIOError:
            time.sleep(0.2)
    else:
        lock.close()
        mark = tree.read_json(RUN_MARK)
        raise Halt("refused", ("a run is at work in this workspace: " + running_words(mark)) if mark else
                   "a plan or an apply is at work in this workspace",
                   ["  Nothing was started or changed by this call.  A client that stopped waiting did not stop that",
                    "  run: it goes on, and `consolidate.py status` says when it has finished and shows its result."],
                   save=False)
    HELD.append(lock)
    RUN.update(lock=lock, prefix="", doc={"schema": "CASCADE-CONSOLIDATION-RUNNING-1", "action": action, "label": label,
                                          "args": list(words), "pid": os.getpid(), "started_at": now(),
                                          "stage": "starting", "stage_at": now()})
    tree.write_json(RUN_MARK, RUN["doc"])


def stage(text):
    """Say in the marker what the run is doing now."""
    if RUN["doc"] is None:
        return
    RUN["doc"].update(stage=RUN["prefix"] + text, stage_at=now())
    try:
        tree.write_json(RUN_MARK, RUN["doc"])
    except OSError:
        pass


def release_run():
    """The run has ended, with a result or a refusal: its marker goes, then the lock."""
    lock = RUN["lock"]
    if lock is None:
        return
    try:
        RUN_MARK.unlink()
    except OSError:
        pass
    HELD.remove(lock)
    lock.close()
    RUN.update(lock=None, doc=None, prefix="")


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
                    "  then run the command again.  `consolidate.py status` says what is running and at which stage."],
                   save=False) from None
    HELD.append(lock)


def run_tool(name, args, tag):
    """One existing tool as its own process, its output kept in the routine's log directory.  Returns
    (exit status, output); the caller decides what a failure means."""
    logs = WORK / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    stage(STAGES.get(tag) or STAGES.get(tag.split("-")[0]) or f"{name} {args[0]}")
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


def maintained_read(dump):
    """The maintained files a dump compiled and read."""
    return {row.get("file") for row in (tree.read_json(pathlib.Path(dump) / "INDEX.json").get("units") or {}).values()
            if row.get("tier") == "maintained" and row.get("state") == "ok" and row.get("dump")}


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
    whole = (receipt.get("state") == "complete" and receipt.get("rows") == tree.rows_digest(rows)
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


def repo_path(rel):
    """A file of the tree's graph as the repository names it (`Support/X.lean` is `CascadeMemory/Support/X.lean`)."""
    return os.path.normpath(tree.TREE_PREFIX + rel).replace(os.sep, "/")


def declared_as(rel):
    """The name `negative_controls.json` knows a file of the graph by: a tree file by its path under the tree, a
    maintained file a tree file imports by its path in the repository."""
    return repo_path(rel) if tree.outside(rel) else rel


def maintained_files():
    """The files of the maintained directories (`finder.MAINTAINED_DIRS`), by their paths in the repository.  The
    finder compiles every one of them at each dump, beside the tree's build, and reads them like tree files."""
    import finder
    return finder.maintained_files()


def controls():
    """What `negative_controls.json` declares: the negative controls (files that are meant to fail, each with the
    error it must fail with), the file's digest, and the declared history (snapshots that are not maintained and
    do not compile, each with the reason).  A tree file is named by its path under the tree (the tree's prefix
    may be written); a maintained file outside the tree (a bridge, an inherited copy) by its path in the
    repository."""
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
    failed = {rel for rel in T.g if declared_as(rel) in history and states.get(rel) == "failed"}
    memo = {}

    def only_behind(rel):
        if rel not in memo:
            memo[rel] = False                       # (an import cycle is never excluded)
            bad = [d for d in T.g.get(rel, ()) if states.get(d) != "ok"]
            memo[rel] = states.get(rel) == "blocked" and bool(bad) and all(d in failed or only_behind(d) for d in bad)
        return memo[rel]
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 10000))
    return failed, {rel for rel in T.g if only_behind(rel)}


def set_aside_path(name):
    """Where a control or a history file named in `negative_controls.json` lies when it is neither a file of the
    tree's graph nor a maintained file: set aside in the repository (`CascadeMemory/Controls/`, `History/`), or
    under the tree root in a directory its layout excludes.  None when it is not there at all."""
    for path in (tree.ROOT / name, tree.REPO / name, tree.REPO / (tree.TREE_PREFIX + name)):
        if path.is_file():
            return path
    return None


CONTROLS_BUILD = DATA / "controls-build"


def set_aside_digest():
    """The controls and history `negative_controls.json` names, by content, wherever they lie: a result that
    judged a control set apart outside the tree rests on its text."""
    listed, _, history = controls()
    out = {}
    for name in sorted(set(listed) | set(history)):
        path = set_aside_path(name)
        out[name] = tree.file_sha(path) if path else None
    return tree.digest_obj(out)


def set_aside_controls(T, states, names, identity, build=True):
    """Judge the negative controls kept outside the tree (`CascadeMemory/Controls/`): each is compiled on its own,
    outside the population (no dump reads it, no family holds it), against the tree's build, the maintained
    files' build and the foundation, and must fail with its recorded error.  The result is kept by the file's
    text, the oleans it imports and the foundation; without `build` a kept result is used and anything else is
    not judged.  A control whose tree imports are not built and current here cannot be judged: it is `not_read`,
    and that is never clean.  Returns name -> {"state", "errors"} (state: ok, failed or a reason it was not read)."""
    by_module = {tree.module_of(rel): rel for rel in T.g}
    old = tree.read_json(CONTROLS_BUILD / "STATUS.json")
    out, new = {}, dict(old)
    setup = None
    for name in sorted(names):
        path = set_aside_path(name)
        text = path.read_text(encoding="utf-8")
        imports = [n for _, _, n in tree.import_spans(text)]
        mine = [by_module[n] for n in imports if n in by_module]
        bad = [rel for rel in mine if states.get(rel) != "ok"]
        if bad:
            out[name] = {"state": "imports not built and current here: " + ", ".join(
                f"{rel} ({states.get(rel, 'missing')})" for rel in bad[:3])}
            continue
        olean_digests = []
        for n in imports:
            if n in by_module:
                olean_digests.append([n, tree.file_sha(tree.olean_of(tree.ROOT, tree.OUT, by_module[n]))])
            else:
                o = finder_build() / (pathlib.PurePosixPath(*tree.name_parts(n)).as_posix() + ".olean")
                olean_digests.append([n, tree.file_sha(o) if o.is_file() else None])
        key = tree.digest_obj([identity, tree.digest(text), olean_digests, tree.file_sha(__file__)])
        prev = old.get(name)
        if prev and prev.get("key") == key:
            out[name] = prev
            continue
        if not build:
            out[name] = {"state": "not compiled here (--no-build) and no kept result for its present inputs"}
            continue
        if setup is None:
            try:
                env, paths, _, _ = tree.lean_env()
            except (SystemExit, Exception) as exc:              # (no Lean here: said, and never clean)
                setup = ("none", str(exc)[:200])
            else:
                env = dict(env)
                import finder
                env["LEAN_PATH"] = os.pathsep.join([*map(str, finder.search_dirs()), *map(str, paths)])
                setup = ("lean", env)
        if setup[0] == "none":
            out[name] = {"state": "no Lean environment here: " + setup[1]}
            continue
        try:
            p = subprocess.run(["lean", "--json", str(path)], env=setup[1], capture_output=True, text=True, cwd=tree.REPO)
        except OSError as exc:
            out[name] = {"state": f"Lean could not be run here: {exc}"[:200]}
            continue
        errors = []
        for line in (p.stdout + p.stderr).splitlines():
            try:
                m = json.loads(line)
            except ValueError:
                if line.strip() and p.returncode:
                    errors.append({"data": line[:2000]})
                continue
            if isinstance(m, dict) and m.get("severity") == "error":
                errors.append({"data": str(m.get("data", ""))[:2000], "pos": m.get("pos")})
        row = {"key": key, "state": "ok" if p.returncode == 0 and not errors else "failed", "errors": errors[:8]}
        out[name] = new[name] = row
    if new != old:
        CONTROLS_BUILD.mkdir(parents=True, exist_ok=True)
        tree.write_json(CONTROLS_BUILD / "STATUS.json", new)
    return out


def finder_build():
    import finder
    return finder.MAINTAINED_BUILD


def coverage(T, affected, identity, build=True):
    states, rows, receipt, current = row_states(T, identity)
    listed, _, history = controls()
    known = {declared_as(rel) for rel in T.g} | set(maintained_files())     # what a declaration may name
    out = {"counts": collections.Counter(), "failed": [], "blocked": [], "stale": [], "missing": [], "cycle": [],
           "negative_controls": {"listed_here": 0, "failed_as_expected": [], "compiled": [], "failed_otherwise": [],
                                 "not_read": [], "set_aside": [],
                                 "not_in_tree": sorted(n for n in set(listed) - known if not set_aside_path(n))},
           "excluded_history": {"listed_here": 0, "failed": [], "blocked_only_behind_them": [], "now_compile": [],
                                "set_aside": [], "not_in_tree": [], "compared": False}}
    nc, ex = out["negative_controls"], out["excluded_history"]
    # controls kept outside the tree (CascadeMemory/Controls/) are compiled on their own and judged like any control
    apart = sorted(n for n in set(listed) - known if set_aside_path(n))
    for name, row in set_aside_controls(T, states, apart, identity, build).items():
        nc["listed_here"] += 1
        nc["set_aside"].append(name)
        errors = " ".join(str(e.get("data", "")) for e in row.get("errors") or [])
        if row["state"] == "ok":
            nc["compiled"].append(name)
        elif row["state"] == "failed" and listed[name]["expected_error"] and listed[name]["expected_error"] in errors:
            nc["failed_as_expected"].append(name)
        elif row["state"] == "failed":
            nc["failed_otherwise"].append({"file": name, "expected": listed[name]["expected_error"], "got": errors[:300]})
        else:
            nc["not_read"].append({"file": name, "state": row["state"]})
    hist_failed, hist_blocked = behind_history(T, states, history)
    for rel in sorted(affected):
        state, row = states.get(rel, "missing"), rows.get(rel) or {}
        name = declared_as(rel)
        if name in history:
            ex["listed_here"] += 1
            if state == "ok":
                ex["now_compile"].append(rel)           # a notice; it is compared like any file
        if rel in hist_failed or rel in hist_blocked:   # declared history: named, counted apart, not compared
            ex["failed" if rel in hist_failed else "blocked_only_behind_them"].append(rel)
            out["counts"]["excluded"] += 1
            continue
        if name in listed:
            nc["listed_here"] += 1
            errors = " ".join(str(e.get("data", "")) for e in row.get("errors") or [])
            if state == "ok":
                nc["compiled"].append(rel)
                continue
            if state == "failed" and listed[name]["expected_error"] and listed[name]["expected_error"] in errors:
                nc["failed_as_expected"].append(rel)
                continue
            if state == "failed":
                nc["failed_otherwise"].append({"file": rel, "expected": listed[name]["expected_error"],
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
    # declared history kept outside the tree (CascadeMemory/History/) is excluded as it is: present, not compiled,
    # not compared.  Only history that is nowhere is said to be missing.
    ex["set_aside"] = sorted(n for n in set(history) - known if set_aside_path(n))
    ex["not_in_tree"] = sorted(n for n in set(history) - known if not set_aside_path(n))
    out["counts"] = dict(sorted(out["counts"].items()))
    compiled = sum(1 for rel in T.files if states.get(rel) == "ok")
    built = sum(1 for rel in T.files if states.get(rel) in ("ok", "failed", "blocked", "cycle"))
    # `tree.py status` counts the files of the graph: the tree's own and the maintained files they import, which
    # the tree's build compiles with them.
    out["compared_with"] = {"tree_files": len(T.files), "compiled_here": compiled,
                            "not_built_here": len(T.files) - built, "partial": built < len(T.files),
                            "maintained_files_they_import": len(T.g) - len(T.files),
                            "files_tree_status_counts": len(T.g)}
    return out, states, rows, receipt, current


def maintained_coverage(T, states):
    """Every file of the maintained subjects, as the dump's own build of them left it.  They are not files of the
    tree (the few a tree file imports aside), and the dump compiles all of them whatever the target is, so they
    are counted and named here for every plan: one that fails, or is blocked behind one that fails, keeps the
    verdict from clean unless `negative_controls.json` declares it (as history, or as a control failing with its
    recorded error), exactly as for a tree file.  A bridge imports tree files; when those are not built here the
    bridge could not be compiled, which is said and is not held against it."""
    import finder
    listed, _, history = controls()
    # a maintained file is looked up by its path in the repository; negative_controls.json may name it by its path
    # under the tree root (in the destination layout the maintained directories lie under it)
    listed = {**{tree.TREE_PREFIX + k: v for k, v in listed.items()}, **listed}
    history = {**{tree.TREE_PREFIX + k: v for k, v in history.items()}, **history}
    units = {row.get("file"): row for row in (tree.read_json(DATA / "dump" / "INDEX.json").get("units") or {}).values()
             if row.get("tier") == "maintained"}
    built = tree.read_json(finder.MAINTAINED_BUILD / "STATUS.json")
    by_module = {tree.module_of(rel): rel for rel in T.files}
    hist_failed, hist_blocked = behind_history(T, states, history)
    out = {"files": 0, "counts": collections.Counter(), "failed": [], "blocked": [], "no_result": [],
           "tree_imports_not_built_here": [], "excluded_history": {"failed": [], "blocked_only_behind_them": [],
                                                                   "now_compile": []},
           "negative_controls": {"failed_as_expected": [], "compiled": [], "failed_otherwise": []}}
    ex, nc = out["excluded_history"], out["negative_controls"]
    memo = {}

    def tree_imports(rel):
        try:
            text = (tree.REPO / rel).read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError):
            return []
        names = (".".join(q if tree.IDENT.match(q) else f"«{q}»" for q in tree.name_parts(n))
                 for _, _, n in tree.import_spans(text))
        return sorted({by_module[n] for n in names if n in by_module})

    def kind(rel):
        """ok, failed, blocked, no-result, waiting (on tree files not built here), excluded, excluded-behind,
        control-ok, control-compiles, control-other."""
        if rel in memo:
            return memo[rel]
        memo[rel] = "blocked"                       # (an import cycle among them is a blocked file)
        row = units.get(rel) or {}
        state = row.get("state") or "not built"
        if state in ("ok", "read failed"):
            answer = "control-compiles" if rel in listed else "ok"
        elif state == "failed":
            imports = tree_imports(rel)
            errors = " ".join(str(e.get("data", "")) for e in (built.get(rel) or {}).get("errors") or []) \
                or str((row.get("first_error") or {}).get("text") or "")
            if rel in history:
                answer = "excluded"
            elif rel in listed:
                answer = "control-ok" if listed[rel]["expected_error"] and listed[rel]["expected_error"] in errors \
                    else "control-other"
            elif any(states.get(i) in ("missing", "stale") for i in imports):
                answer = "waiting"
            elif any(states.get(i) != "ok" for i in imports):
                bad = [i for i in imports if states.get(i) != "ok"]
                answer = "excluded-behind" if all(i in hist_failed or i in hist_blocked for i in bad) else "blocked"
            else:
                answer = "failed"
        elif state == "blocked":
            behind = [kind(b) for b in row.get("blocked_by") or []]
            if behind and all(k in ("excluded", "excluded-behind") for k in behind):
                answer = "excluded-behind"
            elif behind and all(k in ("excluded", "excluded-behind", "waiting") for k in behind):
                answer = "waiting"
            else:
                answer = "blocked"
        else:
            answer = "no-result"
        memo[rel] = answer
        return answer

    for rel in maintained_files():
        out["files"] += 1
        row = units.get(rel) or {}
        k = kind(rel)
        first = row.get("first_error") or {}
        if rel in history and k in ("ok", "control-compiles"):
            ex["now_compile"].append(rel)
        if k == "ok":
            out["counts"]["ok"] += 1
        elif k in ("excluded", "excluded-behind"):
            ex["failed" if k == "excluded" else "blocked_only_behind_them"].append(rel)
            out["counts"]["excluded"] += 1
        elif k == "control-ok":
            nc["failed_as_expected"].append(rel)
            out["counts"]["failing as expected"] += 1
        elif k == "control-compiles":
            nc["compiled"].append(rel)
            out["counts"]["ok"] += 1
        elif k == "waiting":
            waits = [tree.TREE_PREFIX + i for i in tree_imports(rel) if states.get(i) in ("missing", "stale")]
            out["tree_imports_not_built_here"].append({"file": rel, "imports": waits[:6] or row.get("blocked_by")})
            out["counts"]["not judged here"] += 1
        elif k == "no-result":
            out["no_result"].append(rel)
            out["counts"]["no result"] += 1
        elif k == "blocked":
            by = row.get("blocked_by") or [tree.TREE_PREFIX + i for i in tree_imports(rel) if states.get(i) != "ok"]
            out["blocked"].append({"file": rel, "blocked_by": by[:6]})
            out["counts"]["blocked"] += 1
        else:                                       # failed, or a control failing with another error
            if k == "control-other":
                nc["failed_otherwise"].append({"file": rel, "expected": listed[rel]["expected_error"],
                                               "got": str(first.get("text") or "")[:300]})
            out["failed"].append({"file": rel, "line": first.get("line"),
                                  "error": " ".join(str(first.get("text") or "").split())[:240]})
            out["counts"]["failed"] += 1
    out["counts"] = dict(sorted(out["counts"].items()))
    return out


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


def ensure(seeds, whole, opts, identity, steps, added=()):
    """The scratch build for the seeds, their dependents and what those import (or the whole tree), then the
    finder's dump and families: each stage does only what its inputs have made necessary.  `added` are files
    built beside those, with what they import and without their dependents: the files the stored index names as
    holding copies of the target's declarations."""
    expect = ["--expect-build", identity["build_id"]]
    args = ["build", "-j", opts.jobs, "--quiet", *expect]
    if not whole:
        args += ["--only", *sorted(seeds), "--dependents"]
    doc = last_json(must("tree.py", args, "build", "the build of the tree"))
    steps.append({"stage": "build", "modules": doc.get("modules"), "compiled": doc.get("compiled"),
                  "reused": doc.get("reused")})
    if added and not whole:
        doc = last_json(must("tree.py", ["build", "-j", opts.jobs, "--quiet", *expect, "--only", *sorted(added)],
                             "build-added", "the build of the files the stored index names"))
        steps.append({"stage": "build", "added": True, "modules": doc.get("modules"), "compiled": doc.get("compiled"),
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
    """Every family with a member in the files asked for, with where it stands and what the engine does with it."""
    import index as IX
    import migrate
    doc = json.loads((DATA / "families" / "families.json").read_text(encoding="utf-8"))
    supported = {dl["digest"] for dels in units.values() for dl in dels}
    left = collections.defaultdict(set)
    for j in judgment:
        left[j["digest"]].add(j["why"])
    out = []
    for f in doc["families"]:
        files = {migrate.rel_of(m["file"]) for m in f["members"]} - {None}
        if not whole and not files & core:
            continue
        reasons = left.get(f.get("digest"), set())
        status, why = IX.standing(f["members"]), "; ".join(sorted(reasons)) or None
        if f.get("digest") in supported:
            where = "supported"
        elif status == "foundation":
            where = "foundation"
        elif f.get("rank") == "lead":
            where = "lead"
        else:                           # equal and left by the engine for a reason, or proved equivalent: no merge of its
            where = "blocked" if reasons else "stands"
        out.append({"id": f["id"], "class": f["class"], "standing": status, "why": why, "where": where,
                    "members": [{"name": migrate.shown(m["name"]), "file": m["file"]} for m in f["members"][:6]],
                    "member_count": f["member_count"]})
    return out


def families_of(fams):
    """What a report says of the families: where each stands, and how many keep the verdict from `clean`."""
    by = collections.Counter(f["where"] for f in fams)
    return {"touching": len(fams), "by_class": dict(collections.Counter(f["class"] for f in fams)),
            "by_standing": dict(collections.Counter(f["standing"] for f in fams)),
            "standing": [{k: v for k, v in f.items() if k != "where"} for f in fams if f["where"] in ("blocked", "stands")],
            "cannot_merge": by["blocked"], "leads_to_read": by["lead"]}


def stored_index(identity):
    """(the stored index a lookup on this build may be made against, None), or (None, why there is none).  The
    index of this build's own results where the routine has written one, else the one in the checkout; it must be
    whole, made by the same digest tools, on this foundation build and for this tree."""
    import existing
    own = destination(identity)["index"]
    places = [own] + ([tree.INDEX] if tree.INDEX != own else [])
    path = next((d for d in places if (d / "META.json").is_file()), None)
    if path is None:
        return None, f"there is no stored index for this build ({shown(own)})"
    try:
        ix = existing.Index(path)
        bad = ix.stale()
        source = ix.meta["source"]
    except (SystemExit, OSError, ValueError, KeyError, TypeError) as exc:
        return None, f"the stored index at {shown(path)} cannot be read: {exc}"
    if bad:
        return None, f"digests computed here cannot be compared with the stored index at {shown(path)}: {bad[0]}"
    if source.get("foundation") != identity["build_id"]:
        return None, (f"the stored index at {shown(path)} was built on foundation build {source.get('foundation')}, "
                      f"and this is {identity['build_id']}")
    if str(source.get("tree_root") or "").rstrip("/") + "/" != tree.TREE_PREFIX:
        return None, (f"the stored index at {shown(path)} describes the tree at {source.get('tree_root')}, not "
                      f"{tree.TREE_PREFIX.rstrip('/')}")
    return ix, None


def index_sha(identity):
    """The digest of the stored index a lookup would be made against, or None: a recorded result rests on it."""
    try:
        own = destination(identity)["index"]
    except Halt:
        return None
    for d in (own, tree.INDEX):
        if (d / "META.json").is_file():
            return tree.file_sha(d / "META.json")
    return None


def copies_elsewhere(T, targets, affected, states, identity):
    """Ask the stored index, with `existing.py`'s own lookup, whether declarations of the target files have a copy
    in a tree file outside the set being built.  A build of part of the tree compares the target only with what
    it builds; the index was made from the whole tree and knows the rest.  Returns {"made": False, "why": ...}
    when the question could not be put (no index for this build or tree, a target that does not compile, a
    reader that failed): that is said in the report and never stops a plan."""
    ix, why = stored_index(identity)
    if ix is None:
        return {"made": False, "why": why}
    entries = sorted(rel for rel in targets if rel in T.g and not tree.outside(rel) and states.get(rel) == "ok")
    if not entries:                                 # nothing to ask about: the failure itself is what is reported
        return {"made": False, "asked": False,
                "why": "no file of the target compiles here, so it has no declaration to look up"}
    stage("looking the target's declarations up in the stored index (existing.py)")
    dump = WORK / "lookup"
    try:
        import existing
        import finder
        import index as IX
        env, paths, foundation, _ = finder.lean_setup(expect_build=identity["build_id"])
        exe, tool_key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(tree.OUT), *paths])
        units = []
        for rel in sorted(T.closure(entries)):
            olean = tree.olean_of(tree.ROOT, tree.OUT, rel)
            if states.get(rel) != "ok" or not olean.is_file():
                continue
            far = tree.outside(rel)
            mod = repo_path(rel)[:-5] if far else rel[:-5]
            units.append({"id": "lookup:" + mod, "tier": "maintained" if far else "research", "modpath": mod,
                          "module": mod.replace("/", ".") if far else tree.module_of(rel), "olean": str(olean),
                          "file": repo_path(rel), "state": "ok", "entry": rel in entries})
        found, read, _ = existing.look_up(ix, units, env, exe, tool_key, foundation, dump)
        kept = {row.get("dump") for row in (tree.read_json(dump / "INDEX.json").get("units") or {}).values()}
        for old in dump.rglob("*.jsonl"):           # what an earlier lookup read and this one does not use
            if old.relative_to(dump).as_posix() not in kept and ".lists" not in old.parts:
                old.unlink()
        same_tree = IX.tree_sources() == ix.meta["source"].get("tree_sources")
    except (SystemExit, OSError, ValueError, KeyError, TypeError, IndexError, AttributeError,
            subprocess.SubprocessError) as exc:
        return {"made": False, "why": "the lookup in the stored index did not finish: "
                + " ".join(str(exc).split())[:300]}
    files = {}
    for row in found:
        for how, copies in (("exact", row.get("already_exists_as") or []), ("loose", row.get("loose_copies") or [])):
            for c in copies:
                rel = c["file"][len(tree.TREE_PREFIX):] if c.get("tier") == "research" \
                    and c["file"].startswith(tree.TREE_PREFIX) else None
                if rel is None or rel not in T.g or rel in affected:
                    continue
                at = files.setdefault(rel, {"exact": 0, "loose": 0, "of": []})
                at[how] += 1
                if row["name"] not in at["of"]:
                    at["of"].append(row["name"])
    header = ix.header()
    return {"made": True, "index": {"at": shown(ix.path), "revision": header.get("revision"),
                                    "generated_at": header.get("generated_at"), "not_indexed": header.get("not_indexed"),
                                    "tree_is_as_indexed": same_tree},
            "target_files": [tree.TREE_PREFIX + rel for rel in entries],
            "target_files_not_compiling": sorted(tree.TREE_PREFIX + rel for rel in targets
                                                 if rel in T.g and states.get(rel) != "ok"),
            "declarations_read": read,
            "files": {rel: files[rel] for rel in sorted(files)}}


def survey(T, seeds, whole, opts, identity, build=True, carried=None):
    """What stands for the files asked for.  With `build`, the stages are brought up to date first, and the set
    grows by every file a supported merge of it would rewrite; unless --no-widen, it also grows, once, by the tree
    files outside it that the stored index names as holding copies of the target's declarations.  `carried` is
    the lookup of an earlier survey of the same run, which is then not made again."""
    steps, notes = [], []
    targets = set(seeds)
    seeds = set(seeds)
    results = {}
    lookup = carried
    if lookup is None and (whole or not build or getattr(opts, "no_widen", False)):
        lookup = {"made": False, "asked": False,
                  "why": "the whole tree is built and compared" if whole else
                  "--no-widen" if getattr(opts, "no_widen", False) else "--no-build"}
    added = set(rel for rel in (lookup or {}).get("added", []) if rel in T.g)
    for _ in range(8):
        core = set(T.g) if whole else T.dependents(seeds)
        affected = set(T.g) if whole else T.closure(core | added)
        if build:
            ensure(seeds, whole, opts, identity, steps, added)
        cov, states, rows, receipt, current = coverage(T, affected, identity, build)
        if lookup is None and not cov["compared_with"]["partial"]:
            lookup = {"made": False, "asked": False, "why": "every tree file is built here and compared"}
        if lookup is None:
            lookup = {"asked": True, **copies_elsewhere(T, targets, affected, states, identity)}
            lookup["added"] = sorted(lookup.get("files", {}))
            if lookup["added"]:
                added |= set(lookup["added"])
                continue                            # build them, read them, and compare again
        dump_index = tree.read_json(DATA / "dump" / "INDEX.json")
        results = {"build": "fresh" if current else ("missing" if not rows else "stale"),
                   "dump": ("missing" if not dump_index else
                            "fresh" if current and dump_index.get("build") == receipt
                            and dump_index.get("maintained_sources") == maintained_digest() else "stale"),
                   "families": families_state()}
        if results["dump"] != "fresh" and results["families"] == "fresh":
            results["families"] = "stale"
        # a dump that is current can still lack a file: the reader failed on it.  That file is in no family.
        cov["not_read_by_finder"] = not_read_by_finder(affected, states) if results["dump"] == "fresh" else []
        # the maintained subjects' files are compiled by the dump: what it says of them holds while it is current
        cov["maintained"] = maintained_coverage(T, states) if results["dump"] == "fresh" else None
        units, judgment, summary, fams = {}, [], {}, []
        if results["dump"] != "missing" and results["families"] != "missing":
            summary, units, judgment = engine_plan(core, whole)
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
    return {"seeds": sorted(seeds), "core": sorted(core), "affected": sorted(affected), "coverage": cov,
            "lookup": lookup, "added": sorted(added), "widen": not (whole or getattr(opts, "no_widen", False)),
            "results": results, "steps": steps, "notes": notes, "engine": summary,
            "families": families_of(fams),
            "merges": merges,
            # copies whose proofs rest on significantly different constants from their survivors' (migrate.py,
            # LEAD_MIN_DIFFERENT and LEAD_DISTANCE): independent arguments possibly worth keeping, not blockers
            "proof_leads": [dict(dl["proof_lead"], file=tree.TREE_PREFIX + rel, delete=dl["old"], survivor=dl["new"])
                            for rel, dels in sorted(units.items()) for dl in dels if dl.get("proof_lead")],
            "would_rewrite": sorted(tree.TREE_PREFIX + rel for rel in T.dependents(set(units))),
            "plan_digest": tree.digest_obj(sorted((m["file"], m["delete"], m["survivor"]) for m in merges)),
            "states": states, "rows_ok": sorted(rel for rel in affected if states.get(rel) == "ok")}


def judge(sv, identity_problem=None):
    """The verdict of a survey, and the reasons in the order a reader needs them.  A failed check comes first.
    Results that are stale or missing come next, because nothing read from them can be relied on; then the merges
    the engine supports, since `apply` can act on them whatever else stands; then files that fail; then families
    the engine cannot merge."""
    cov, nc = sv["coverage"], sv["coverage"]["negative_controls"]
    counts = cov["counts"]
    mt = cov.get("maintained") or {}
    failed_check, unread, failing = [], [], []
    if nc["compiled"]:
        failed_check.append(f"{len(nc['compiled'])} negative control(s) compile: " + ", ".join(nc["compiled"][:4]))
    if mt and mt["negative_controls"]["compiled"]:
        failed_check.append(f"{len(mt['negative_controls']['compiled'])} negative control(s) among the maintained "
                            "files compile: " + ", ".join(mt["negative_controls"]["compiled"][:4]))
    if mt.get("no_result"):
        unread.append(f"{len(mt['no_result'])} maintained file(s) have no result: " + ", ".join(mt["no_result"][:4]))
    if nc.get("not_in_tree"):
        failed_check.append(f"{len(nc['not_in_tree'])} negative control(s) are recorded and not in the tree, so the check "
                            "they make is not made: " + ", ".join(nc["not_in_tree"][:4]))
    for key, text in (("stale", "have a stale result"), ("missing", "have no result")):
        if counts.get(key):
            unread.append(f"{counts[key]} file(s) {text}")
    if nc.get("not_read"):
        unread.append(f"{len(nc['not_read'])} negative control(s) could not be judged here: "
                      + ", ".join(r["file"] for r in nc["not_read"][:4]))
    if cov.get("not_read_by_finder"):
        unread.append(f"{len(cov['not_read_by_finder'])} compiled file(s) the finder could not read, so their "
                      "declarations are in no family and compared with nothing")
    for name, state in sv["results"].items():
        if state != "fresh":
            unread.append(f"the {name} {'are' if name == 'families' else 'is'} {state}")
    if identity_problem:
        unread.append("the foundation build could not be identified here, so no result is known to be current")
    lk, cw = sv.get("lookup") or {}, cov["compared_with"]
    for key, text in (("failed", "fail"), ("blocked", "are blocked by a failing import"), ("cycle", "are in an import cycle")):
        if counts.get(key):
            failing.append(f"{counts[key]} file(s) {text}")
    if nc["failed_otherwise"]:
        failing.append(f"{len(nc['failed_otherwise'])} negative control(s) fail for another reason than the one recorded")
    for key, text in (("failed", "fail"), ("blocked", "are blocked by a failing import")):
        if mt.get(key):
            failing.append(f"{len(mt[key])} maintained file(s) outside the tree {text}: "
                           + ", ".join(row["file"] for row in mt[key][:4]) + (" ..." if len(mt[key]) > 4 else ""))
    if lk.get("asked") and not lk.get("made") and cw["partial"]:
        # what was compared stands; what is missing is the rest of the tree, so this never yields to `clean`
        failing.append(f"copies in the {cw['not_built_here']} tree file(s) not built here were not looked for: "
                       f"{lk.get('why')} (--whole-tree builds and compares everything; --no-widen accepts the "
                       "narrower comparison)")
    failing += sv.get("not_refreshed", [])
    cannot = sv["families"]["cannot_merge"]
    tried = sv.get("tried") or []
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
    elif cannot or tried:
        verdict, reasons = "blocked", []
    else:
        verdict = "clean"
    if tried:
        where = sorted({(m["tried"]["label"], m["tried"]["round"], m["tried"]["checkpoint"]) for m in tried})
        reasons.append(f"{len(tried)} merge(s) the engine already tried on this same tree, with the same tools, "
                       "and took back (" + ", ".join(f"{label} round {n}" for label, n, _ in where[:3])
                       + f"; checkpoint {where[0][2]}): they need a hand merge")
    if cannot:
        reasons.append(f"{cannot} family(ies) the engine cannot merge")
    if verdict == "clean":
        looked = ("; the stored index names no copy of the target's declarations in the others" if lk.get("made") else
                  f"; copies in the others were not looked for ({lk.get('why')})")
        reasons = [f"{counts.get('ok', 0)} file(s) compile, nothing the engine would merge"
                   + (f"; compared with {cw['compiled_here']} of {cw['tree_files']} tree files" + looked
                      if cw["partial"] else "")]
    return verdict, reasons + standing_notes(sv)


def standing_notes(sv):
    """What every verdict line says beside its reasons: the families that still stand, expected failures, and what was
    declared and not compared."""
    cov, stand = sv["coverage"], sv["families"]["standing"]
    nc, ex = cov["negative_controls"], cov["excluded_history"]
    mt = cov.get("maintained") or {}
    mx = mt.get("excluded_history") or {"failed": [], "blocked_only_behind_them": [], "now_compile": []}
    notes = []
    if stand:
        notes.append(f"{len(stand)} family(ies) not consolidated: " + some([f"{f['id']} ({f['class']})" for f in stand]))
    expected = len(nc["failed_as_expected"]) + len((mt.get("negative_controls") or {}).get("failed_as_expected", []))
    if expected:
        notes.append(f"{expected} negative control(s) failing as expected")
    excluded = len(ex["failed"]) + len(ex["blocked_only_behind_them"])
    outside = len(mx["failed"]) + len(mx["blocked_only_behind_them"])
    if excluded or outside:
        notes.append(f"{excluded + outside} file(s) excluded as declared history (not compared)"
                     + (f", {outside} of them maintained files outside the tree" if outside else ""))
    if ex["now_compile"] or mx["now_compile"]:
        notes.append(f"{len(ex['now_compile']) + len(mx['now_compile'])} declared history file(s) now compile: remove the exclusion")
    if mt.get("tree_imports_not_built_here"):
        notes.append(f"{len(mt['tree_imports_not_built_here'])} maintained file(s) not judged: they import tree files "
                     "not built here")
    return notes


# -- recorded results: what was found for a target, and on which inputs

def spec_key(targets, whole):
    return tree.digest_obj(["whole"] if whole else sorted(targets))[:20]


def maintained_digest():
    """The maintained subjects' Lean, by path and content: a copy can appear there as well as in the tree."""
    import finder
    return tree.digest_obj(tree.source_hashes(tree.REPO, finder.maintained_files()))


def inputs_of(T, affected, identity, widen=True):
    """What a recorded result rests on.  Beside the affected files: the dump as a whole and the maintained
    subjects (a file outside the set that gains a copy of one of its declarations changes the answer), the lists
    that cut the index, everything that decides how the files are read, and the stored index that was asked
    about copies outside the set (or that it was not asked)."""
    return tree.digest_obj({"files": T.hashes(affected), "foundation": identity["build_id"], "tools": tool_digest(),
                            "controls": controls()[1], "set_aside": set_aside_digest(),
                            "dump": dump_digest(), "maintained": maintained_digest(), "lists": side_digest(),
                            "settings": {"tree_root": tree.TREE_PREFIX},
                            "lookup": index_sha(identity) if widen else "not asked"})


def unchanged(T, key, files, whole, identity, widen=True):
    """The recorded clean result for this target, if its inputs are exactly what they were."""
    rec = tree.read_json(WORK / "results" / f"{key}.json")
    if not rec or rec.get("verdict") != "clean" or identity is None:
        return None
    seeds = set(rec.get("seeds", []))
    if not whole and (not set(files) <= seeds or not seeds <= set(T.g)):
        return None
    affected = set(T.g) if whole else T.closure(T.dependents(seeds) | set(rec.get("added", [])))
    if sorted(affected) != rec.get("affected") or inputs_of(T, affected, identity, widen) != rec.get("inputs"):
        return None
    return rec


def record(T, key, sv, verdict, identity, how, extra=None):
    out = WORK / "results"
    out.mkdir(parents=True, exist_ok=True)
    tree.write_json(out / f"{key}.json", {
        "schema": RESULT_SCHEMA, "verdict": verdict, "by": how, "at": now(), "seeds": sv["seeds"],
        "affected": sv["affected"], "added": sv.get("added", []),
        "inputs": inputs_of(T, sv["affected"], identity, sv.get("widen", True)),
        "foundation": {"build_id": identity["build_id"], "kind": identity["kind"]},
        "notes": standing_notes(sv), "excluded_history": all_excluded(sv["coverage"]),
        **(extra or {})})


def all_excluded(cov):
    """The declared history of a result, tree files and maintained files together."""
    ex = {k: (list(v) if isinstance(v, list) else v) for k, v in cov["excluded_history"].items()}
    mx = (cov.get("maintained") or {}).get("excluded_history") or {}
    for key in ("failed", "blocked_only_behind_them", "now_compile"):
        ex[key] = ex[key] + list(mx.get(key, []))
    return ex


def unchanged_doc(rec):
    """What a reused clean result still has to say: when it was found, and what it did not compare."""
    return {"unchanged": {"at": rec["at"], "by": rec["by"], "excluded_history": rec.get("excluded_history")},
            "verdict": "clean", "reasons": [f"unchanged since the clean result of {rec['at']}"] + rec.get("notes", [])}


# -- the report

def brief(sv):
    """The survey without the per-file tables a reader does not need twice."""
    return {k: v for k, v in sv.items() if k not in ("states", "rows_ok", "core", "affected", "seeds", "widen")} | {
        "affected_set": {"files_asked_for_and_their_dependents": len(sv["core"]), "with_what_they_import": len(sv["affected"]),
                         "files": sv["affected"] if len(sv["affected"]) <= 40 else sv["affected"][:40] + ["..."]}}


def cut(text, n=110):
    """One line of at most `n` characters."""
    text = " ".join(str(text or "").split())
    return text if len(text) <= n else text[:n - 1] + "…"


def rows(items, line, limit=2):
    """The first few of a list as lines, and how many more there are."""
    L = ["  " + line(x) for x in items[:limit]]
    if len(items) > limit:
        L[-1] += f"  [+{len(items) - limit} more (--json)]"
    return L


def text_report(doc):
    """The report a person reads.  It is kept short (a whole-tree result in well under 3000 characters): the Lab
    returns the end of what a script prints, so a long report loses its beginning.  Every list of names shows a
    few and says how many more there are; `--json` (and `status --json`) has all of them.  The verdict is last."""
    L = []
    t = doc.get("target") or {}
    if t:
        what = "the whole tree" if t.get("whole") else some(
            [f"{r['target']} ({r['kind']}: {len(r['files'])} file(s)" + (f", found in {r['found_in']}" if r.get("found_in") else "") + ")"
             for r in t.get("resolved", [])])
        L.append(f"Target: {what}")
    f = doc.get("foundation")
    if f:
        L.append(f"Foundation build: {f.get('build_id')} ({f.get('kind')})"
                 + ("" if f.get("kind") == ORDINARY else "; its results are kept apart from the live index"))
    if doc.get("unchanged"):
        u = doc["unchanged"]
        L.append(f"Unchanged since the clean result recorded {u['at']} by {u['by']}: the files, what they import, the "
                 "dump, the maintained subjects, the foundation build, the tools, the settings, the declared controls "
                 "and history, the lists and the stored index are the same.  Nothing was rebuilt.")
        L += history_lines(u.get("excluded_history"))
    sv = doc.get("survey")
    if sv:
        a = sv["affected_set"]
        L.append(f"Affected set: {a['files_asked_for_and_their_dependents']} file(s) asked for or importing them, "
                 f"{a['with_what_they_import']} with what they import.")
        steps = []
        for s in sv["steps"][-4:]:
            if s["stage"] == "build":
                steps.append(f"build{' of the files the index names' if s.get('added') else ''} {s.get('modules')} modules "
                             f"({s.get('compiled')} compiled now)")
            elif s["stage"] == "dump":
                steps.append(f"dump {s.get('units')} units ({s.get('read_now')} read now)")
            else:
                steps.append("families " + ("reused" if s.get("reused") else "regrouped"))
        if steps:
            L.append("  stages: " + "; ".join(steps))
        cov = sv["coverage"]
        nc = cov["negative_controls"]
        cw = cov["compared_with"]
        L += lookup_lines(sv.get("lookup"), cw)
        L.append("Coverage of the affected set: " + (", ".join(f"{k} {v}" for k, v in cov["counts"].items()) or "no file")
                 + f"; negative controls: {len(nc['failed_as_expected'])} fail as expected, {len(nc['compiled'])} compile")
        m = cw.get("maintained_files_they_import")
        L.append(f"  Tree: {cw['tree_files']} files"
                 + (f" (`tree.py status` counts {cw['files_tree_status_counts']}: with the {m} maintained file(s) they import)"
                    if m else "")
                 + (f"; compared with {cw['compiled_here']} of them, {cw['not_built_here']} are not built here "
                    "(--whole-tree builds all)" if cw["partial"] else ""))
        L += maintained_lines(cov.get("maintained"), "maintained" in cov)
        L += rows(cov["failed"], lambda r: f"failed  {r['file']}:{r['line']}: {cut(r['error'], 90)}")
        L += rows(cov["blocked"], lambda r: f"blocked {r['file']} by {some(r.get('blocked_by') or [], 1)}", 1)
        for key in ("stale", "missing", "cycle"):
            if cov[key]:
                L.append(f"  {key} ({len(cov[key])}): " + some(cov[key], 1 if len(cov[key]) > 6 else 2))
        L += history_lines(cov["excluded_history"])
        for rel in nc["compiled"][:SHOWN]:
            L.append(f"  FAILED CHECK: negative control {rel} compiles; it is recorded as a file that must fail")
        for rel in nc.get("not_in_tree", [])[:SHOWN]:
            L.append(f"  FAILED CHECK: negative control {rel} is recorded and is neither in the tree, a maintained "
                     "file nor set apart (Controls/): renamed or removed?  Restore it, or correct negative_controls.json")
        L += rows(nc["not_read"], lambda r: f"negative control {r['file']} could not be judged: its result is {r['state']}", 1)
        L += rows(cov.get("not_read_by_finder") or [],
                  lambda r: f"not read by the finder: {r['file']} ({r['unit']})" + (f": {cut(r['error'], 60)}" if r["error"] else ""), 1)
        L += rows(nc["failed_otherwise"],
                  lambda r: f"negative control {r['file']} fails, but not with `{r['expected']}`: {cut(r['got'], 80)}", 1)
        stale = [f"{k} {v}" for k, v in sv["results"].items() if v != "fresh"]
        if stale:
            L.append("Results not current: " + ", ".join(stale) + " (run without --no-build to bring them up to date)")
        fam = sv["families"]
        L.append(f"Families touching the set: {fam['touching']}"
                 + (" (" + ", ".join(f"{k} {v}" for k, v in sorted(fam["by_standing"].items()) if v) + ")" if fam["touching"] else "")
                 + (f"; {fam['leads_to_read']} lead(s) to read, which establish nothing" if fam["leads_to_read"] else ""))
        if sv["merges"]:
            L.append(f"Supported merges: {len(sv['merges'])}.  `apply` would delete, and move the callers of:")
            L += rows(sv["merges"], lambda m: f"{m['delete']} ({m['kind']}, {m['file']}:{m['lines'][0]}) -> {m['survivor']} "
                      f"in {m['survivor_file']}" + (f"; callers in {len(m['callers_moved_in'])} other file(s)"
                                                    if m["callers_moved_in"] else ""), SHOWN)
            L.append(f"  It would rewrite at most {len(sv['would_rewrite'])} file(s), verify that every surviving "
                     "declaration keeps its digest, and rebuild them.")
        else:
            L.append("Supported merges: none" + (" that has not been tried" if sv.get("tried") else "")
                     + ".  `apply` would change no file.")
        if sv.get("proof_leads"):
            L.append(f"Proof leads: {len(sv['proof_leads'])} copy(ies) whose proof rests on significantly different "
                     "constants from the survivor's.  Each may be an independent argument worth keeping (a theorem "
                     "beside the survivor, or a note); the merge does not wait for it:")
            L += rows(sv["proof_leads"], lambda m: f"{m['delete']} -> {m['survivor']}: distance {m['distance']}; only the "
                      f"copy uses {', '.join(m['only_copy'][:3]) or 'nothing else'}; only the survivor uses "
                      f"{', '.join(m['only_survivor'][:3]) or 'nothing else'}", SHOWN)
        tried = sv.get("tried") or []
        if tried:
            L.append(f"Tried and taken back: {len(tried)} merge(s) the engine would plan again are NOT counted as "
                     "supported: an apply attempted them on this same tree, with the same tools, and kept none.")
            L += rows(tried, lambda m: f"{m['delete']} ({m['file']}:{m['lines'][0]}) -> {m['survivor']}: tried in "
                      f"{m['tried']['label']} round {m['tried']['round']} and taken back: {cut(m['tried']['why'], 120)}")
            L.append("  Each needs a hand merge (checkpoint "
                     + some(sorted({m["tried"]["checkpoint"] for m in tried}), 2)
                     + ").  A change to a Lean file of the tree or the tools makes them count as supported again.")
        stand = fam["standing"]
        L += rows(stand, lambda f: f"{f['standing']}: {f['id']} {f['class']} "
                  + ", ".join(m["name"] for m in f["members"][:2]) + (" ..." if f["member_count"] > 2 else "")
                  + (f": {cut(f['why'], 90)}" if f["why"] else ""), 2 if len(stand) <= 2 else 1)
        for note in sv["notes"][:SHOWN]:
            L.append("Note: " + note)
    for line in doc.get("lines", []):
        L.append(line)
    L.append(verdict_line(doc))
    return "\n".join(L)


def lookup_lines(lk, cw):
    """What the stored index was asked about copies outside the built set, and what it answered."""
    if not lk:
        return []
    if not lk.get("made"):
        if not cw.get("partial"):
            return []
        return [f"Copies in the {cw['not_built_here']} tree file(s) not built here: "
                + (f"the lookup in the stored index was NOT MADE: {lk.get('why')}" if lk.get("asked")
                   else f"NOT LOOKED FOR ({lk.get('why')})") + ".  A copy held only there is not seen."]
    ix = lk["index"]
    head = (f"Copies outside the built set: {lk['declarations_read']} declaration(s) of the target looked up in the "
            f"stored index ({ix['at']}, revision {str(ix.get('revision'))[:12]})")
    asides = (["the tree has changed since that index was made, and a copy written since in a file not built here is "
               "not in it"] if not ix.get("tree_is_as_indexed") else []) \
        + ([f"{len(lk['target_files_not_compiling'])} target file(s) do not compile and were not looked up"]
           if lk.get("target_files_not_compiling") else []) \
        + (["the index leaves out units that came only from unpublished workspaces"] if ix.get("not_indexed") else [])
    if not lk["added"]:
        return [head + ": it names no copy of them in a tree file outside the set."
                + (("  (" + "; ".join(asides) + ")") if asides else "")]
    L = [head + "."]
    L.append(f"  Added {len(lk['added'])} file(s) that the stored index says hold copies of the target's declarations "
             "(built with what they import, read and compared like the rest):")
    L += ["  " + ln for ln in rows(lk["added"], lambda rel: f"{tree.TREE_PREFIX}{rel}: "
                                   f"{(lk['files'].get(rel) or {}).get('exact', 0)} with the same digest, "
                                   f"{(lk['files'].get(rel) or {}).get('loose', 0)} loose; of "
                                   + some((lk["files"].get(rel) or {}).get("of") or [], 2))]
    if asides:
        L.append("  (" + "; ".join(asides) + ")")
    return L


def maintained_lines(mt, asked):
    """The maintained subjects' files, counted and named like the tree's."""
    if not mt:
        return ["  Maintained subjects (outside the tree): NOT JUDGED, the dump that compiles them is not current."] \
            if asked else []
    L = [f"  Maintained subjects (outside the tree, compiled by every dump): {mt['files']} file(s): "
         + (", ".join(f"{k} {v}" for k, v in mt["counts"].items()) or "none")]
    L += rows(mt["failed"], lambda r: f"maintained failed  {r['file']}:{r['line']}: {cut(r['error'], 70)}")
    L += rows(mt["blocked"], lambda r: f"maintained blocked {r['file']} by {some(r.get('blocked_by') or [], 1)}", 1)
    if mt["failed"] or mt["blocked"]:
        L[-1] += "  (if kept as it came: negative_controls.json `history`)"
    if mt["no_result"]:
        L.append(f"  maintained files with no result ({len(mt['no_result'])}): " + some(mt["no_result"], 2))
    L += rows(mt["tree_imports_not_built_here"],
              lambda r: f"maintained file not judged here: {r['file']} imports tree files not built here ("
              + some(r.get("imports") or [], 1) + "); --whole-tree judges it", 1)
    nc = mt["negative_controls"]
    for rel in nc["compiled"][:SHOWN]:
        L.append(f"  FAILED CHECK: negative control {rel} compiles; it is recorded as a file that must fail")
    if nc["failed_as_expected"]:
        L.append("  maintained negative controls failing as expected: " + some(nc["failed_as_expected"], 2))
    L += rows(nc["failed_otherwise"],
              lambda r: f"negative control {r['file']} fails, but not with `{r['expected']}`: {cut(r['got'], 80)}", 1)
    L += history_lines(dict(mt["excluded_history"], not_in_tree=[]))
    return L


def history_lines(ex):
    """The declared history of a result, by name: what was left out, and that it was not compared."""
    if not ex:
        return []
    L = []
    if ex["failed"] or ex["blocked_only_behind_them"]:
        L.append(f"  Excluded as declared history, NOT COMPARED ({len(ex['failed']) + len(ex['blocked_only_behind_them'])} "
                 f"file(s); negative_controls.json, `history`): {len(ex['failed'])} listed and failing: "
                 + some(ex["failed"], 2)
                 + (f"; {len(ex['blocked_only_behind_them'])} blocked only behind them: "
                    + some(ex["blocked_only_behind_them"], 1) if ex["blocked_only_behind_them"] else ""))
    if ex["now_compile"]:
        L.append(f"  NOTICE: {len(ex['now_compile'])} declared history file(s) now compile and are compared like any "
                 "file; remove the exclusion: " + some(ex["now_compile"], 2))
    if ex.get("set_aside"):
        L.append(f"  Excluded as declared history, kept apart outside the tree, NOT COMPILED OR COMPARED "
                 f"({len(ex['set_aside'])}): " + some(ex["set_aside"], 2))
    if ex["not_in_tree"]:
        L.append(f"  declared history that is nowhere in the repository ({len(ex['not_in_tree'])}): "
                 + some(ex["not_in_tree"], 2))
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
    hold_run("plan", words=sys.argv[1:])
    stage("reading the target and the foundation build")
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
    rec = None if a.fresh or a.no_build else unchanged(T, key, files, whole, identity, not (whole or a.no_widen))
    if rec:
        doc.update(unchanged_doc(rec))
        return finish(doc, a.json)
    sv = survey(T, files, whole, a, identity, build=not a.no_build)
    if identity is not None and sv["merges"]:
        set_tried_aside(sv, tried_before(T, identity["build_id"]))
    verdict, reasons = judge(sv, problem if identity is None else None)
    if verdict == "clean" and not a.no_build:
        record(T, key, sv, verdict, identity, "plan")
    doc.update(survey=brief(sv), verdict=verdict, reasons=reasons)
    return finish(doc, a.json)


# -- apply: the working revision, its checkpoint, the rounds

def edits_committed():
    """Whether the label's kept edits are committed, as git says it: True when the tree is clean,
    False when anything under it is uncommitted, None where no repository speaks for the tree (a Lab job) or git
    cannot say.  The checkpoint records that rounds were kept, not whether someone has committed them since."""
    try:
        g = git_state()
    except Halt:
        return None
    return None if g is None else not g["dirty"]

def git_state():
    """None where git does not speak for the tree (no repository holds it, as in a Lab job, or the repository
    ignores it); else what is uncommitted under the tree root, and the last commit that changed
    the tree.  Where a repository is there and git cannot answer (a damaged repository, one git will not read),
    the working revision is in an unknown state and the run is refused: that is never taken for "no git".  The
    tree is asked of the repository that holds it, which need not be the one that holds the tools (a Lean
    repository checked out inside this checkout answers for itself)."""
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
    last = git(tree.ROOT, "log", "-1", "--format=%H", "--", str(tree.ROOT)).stdout.strip()   # (none before a first commit)
    return {"dirty": tree_dirty, "tree_dirty": bool(tree_dirty),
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
        """Record the tree as this checkpoint leaves it (file by file, beside the state)."""
        T = T or Tree()
        state["tree"] = {"digest": T.digest()}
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
    # `then` also holds the files outside the population that the tree imports (Inherited/, Tooling/)
    here = {rel: tree.file_sha(tree.ROOT / rel) for rel in {*tree.files(), *then} if (tree.ROOT / rel).is_file()}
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
    """Undo the round in progress: the files its engine could rewrite as they were before it, its record moved
    into the checkpoint.  `retry` says the round did not fail a check (it was interrupted, or a tool could not
    run), so the same plan may be tried again.  Returns the lines that say what was done."""
    rnd = state.get("in_progress")
    if not rnd:
        return []
    rdir = cp.round_dir(rnd["n"])
    touched = restore_sources(rdir, rnd["pre_hashes"])
    elsewhere = changed_elsewhere(rdir, rnd["pre_hashes"])
    made = RUNS / f"{rnd['label']}.json"
    if made.is_file():
        shutil.move(str(made), str(rdir / f"run.{rnd['label']}.not-applied.json"))
    state["rounds"].append({"n": rnd["n"], "label": rnd["label"], "status": "rolled-back", "why": why,
                            "retry": retry, "circumstances": rnd["circumstances"], "files_restored": touched,
                            # a round that failed a check: its merges were tried and none is kept
                            "tried_on": None if retry else rnd.get("tried_on"),
                            "tried": [] if retry else [dict(m, why="its round was rolled back: " + str(why))
                                                       for m in rnd.get("merges", [])],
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
    """The committed index, and whatever the settings name as the index when no candidate is selected:
    what only the adopted ordinary build may write."""
    ordinary = tree.settings(candidate=None, environment=False)["index"]
    return {(HERE / "index").resolve(), (tree.REPO / ordinary).resolve(), HERE.resolve()}


def destination(identity, out=None):
    """Where a run's index goes.  Only the adopted ordinary build writes the live one.  A candidate
    foundation writes the index directory `tree` gives it (the candidate's own); any other identity writes under
    the scratch directory, named by its build id.  A build that is not the ordinary one is refused the live
    directories whatever --out says."""
    kind = identity["kind"]
    if kind == ORDINARY and not out:
        return {"live": True, "index": tree.INDEX}
    if out:
        base = pathlib.Path(out).resolve()
        dest = {"live": False, "index": base / "index"}
    elif kind == CANDIDATE:
        dest = {"live": False, "index": tree.INDEX}
    else:
        base = DATA / "candidates" / re.sub(r"[^A-Za-z0-9._+-]", "_", identity["build_id"])
        dest = {"live": False, "index": base / "index"}
    if kind != ORDINARY:
        live = live_directories() | (set() if kind == CANDIDATE else {tree.INDEX.resolve()})
        path = pathlib.Path(dest["index"]).resolve()
        if any(path == o or o in path.parents for o in live):
            raise Halt("refused", f"{shown(dest['index'].parent)} is, or is inside, the live index; a {kind} build never writes there",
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


def note_words(note):
    """The note beside an index's revision, in the few words that say which note it is."""
    return str(note).split(";")[0].strip()


def index_sound(IX, directory):
    try:
        return not IX.problems(directory, data=DATA)[1]
    except (SystemExit, OSError, ValueError, KeyError, TypeError):
        return False


def standing(T, build_id):
    """What the outcome of an attempt at a merge rests on, beside the merge itself: every Lean file of the tree, the
    tools, the declared controls and the foundation build.  While this is the same, trying the same
    merge again gives the same result."""
    return tree.digest_obj([T.digest(), tool_digest(), controls()[1], build_id])


def tried_before(T, build_id):
    """Merges an apply of any label already attempted with everything as it is now, and did not keep: the engine
    took them back, or the round they were in failed a check.  (file, deleted name, survivor) -> where and why."""
    here, out = standing(T, build_id), {}
    for path in sorted((WORK / "apply").glob("*/state.json")):
        state = tree.read_json(path)
        if state.get("schema") != CHECKPOINT_SCHEMA:
            continue
        for r in state.get("rounds", []):
            if r.get("status") == "completed" or r.get("retry") or r.get("tried_on") != here:
                continue
            for t in r.get("tried", []):
                out[(t["file"], t["delete"], t["survivor"])] = {
                    "label": state.get("label"), "round": r["n"], "checkpoint": shown(path),
                    "why": " ".join(str(t.get("why") or r.get("why") or "the engine took it back").split())[:300]}
    # withdrawals with their relevant inputs, from every round, kept edits or not: one whose basis is
    # unchanged would fail the same way; a change in what it rests on, the engine or the build reopens it
    for w, where in withdrawals():
        if (w["file"], w["name"], w.get("survivor")) not in out and basis_unchanged(w, build_id):
            out[(w["file"], w["name"], w.get("survivor"))] = dict(
                where, by="basis", why=" ".join(str((w.get("why") or {}).get("error") or "the engine took it back").split())[:300],
                kind=(w.get("why") or {}).get("kind"), declaration=(w.get("why") or {}).get("declaration"),
                predecessor=(w.get("why") or {}).get("predecessor"))
    return out


def withdrawals():
    """Every recorded withdrawal with a basis, in every checkpoint here: (row, where)."""
    out = []
    for path in sorted((WORK / "apply").glob("*/state.json")):
        state = tree.read_json(path)
        if state.get("schema") != CHECKPOINT_SCHEMA:
            continue
        for r in state.get("rounds", []):
            if r.get("retry"):
                continue
            for w in r.get("withdrawn", []):
                if (w.get("basis") or {}).get("digest"):
                    out.append((w, {"label": state.get("label"), "round": r["n"], "checkpoint": shown(path)}))
    return out


_FACTS = {}


def basis_unchanged(w, build_id):
    import migrate
    dump = DATA / "dump"
    key = tree.read_json(dump / "INDEX.json").get("build") if (dump / "INDEX.json").is_file() else None
    if _FACTS.get("key") != (key, str(dump)):
        _FACTS.clear()
        _FACTS.update(key=(key, str(dump)), facts=migrate.facts(dump))
    tools = {n: tree.file_sha(HERE / n) for n in ("migrate.py", "tree.py", "families.py", "finder.py")}
    b = w["basis"]
    return b["digest"] == migrate.basis_digest(_FACTS["facts"], [tuple(x) for x in b.get("names", [])], tools,
                                               build_id)


def set_tried_aside(sv, tried):
    """Move the planned merges that were already tried, with everything as it is now, out of the supported ones."""
    sv["tried"] = [dict(m, tried=tried[(m["file"], m["delete"], m["survivor"])]) for m in sv["merges"]
                   if (m["file"], m["delete"], m["survivor"]) in tried]
    sv["merges"] = [m for m in sv["merges"] if (m["file"], m["delete"], m["survivor"]) not in tried]
    return sv


def circumstances(sv, T, identity):
    """What a round's outcome depends on: the plan, the tree, the tools, the controls, the build."""
    return tree.digest_obj([sv["plan_digest"], T.digest(), tool_digest(), controls()[1],
                            identity["build_id"]])


def refresh_settings(a, identity):
    """Where this call's index goes and how it is cut: a recorded refresh answers only for the same."""
    return {"index": shown(destination(identity, a.out)["index"]), "include_unpublished": bool(a.include_unpublished),
            "workspace": a.workspace}


def refresh(a, identity, T, state, sv, whole, git, complete, git_problem=None):
    """The index, for the build it was made on.  Returns the lines to report, what could not
    be refreshed, and where the results are."""
    lines, missing = [], []
    dest = destination(identity, a.out)
    settings = refresh_settings(a, identity)
    where = "the live index" if dest["live"] else f"{shown(dest['index'].parent)} (kept apart: {identity['kind']} build)"
    index_meta = tree.read_json(dest["index"] / "META.json")
    import index as IX
    same_tree = bool(index_meta) and index_meta.get("source", {}).get("tree_sources") == IX.tree_sources()
    if not complete:
        known = sum(1 for rel in T.files if sv["states"].get(rel) in ("ok", "failed", "blocked", "cycle"))
        lines.append(f"Index: left as it is.  This build holds {known} of {len(T.files)} tree files, and "
                     "an index describes the whole tree.")
        if not same_tree and (index_meta or state["edited"]):
            missing.append(f"the index was not refreshed (the build holds {known} of {len(T.files)} tree "
                           "files) and does not describe the tree as it is now")
            lines.append("  To build the rest and refresh it:  " + resume_command(a, state, "--whole-tree"))
        return lines, missing, None
    revision, note = (None, "git could not say what revision the tree is at: " + git_problem) if git_problem \
        else revision_for(a, git)
    if not revision:
        missing.append("the index was not refreshed: " + note)
        lines.append("Index: not refreshed, " + note)
        return lines, missing, None
    stamp = {"dump": dump_digest(), "tools": tool_digest(), "tree": T.digest(),
             "revision": revision, "note": note, "index": str(dest["index"]), "controls": controls()[1],
             "lists": side_digest(), "settings": settings}
    stamp_path = WORK / "refresh" / (tree.digest(str(dest["index"]))[:16] + ".json")
    if index_meta and tree.read_json(stamp_path) == stamp and index_sound(IX, dest["index"]):
        lines.append(f"Index: current in {where} (same inputs as when it was written; nothing rewritten).")
        return lines, missing, {**settings, "revision": revision,
                                "note": note, "rewritten": False}
    expect = ["--expect-build", identity["build_id"]]
    if not whole:                                   # the whole tree, as the index describes it
        must("tree.py", ["build", "-j", a.jobs, "--quiet", *expect], "refresh-build", "the whole-tree build")
        must("finder.py", ["dump", "-j", min(int(a.jobs), 3), *expect], "refresh-dump", "the finder's dump")
        if families_state() != "fresh":
            regroup()
        sv = survey(Tree(), set(T.g), True, a, identity, build=False)
    dest["index"].parent.mkdir(parents=True, exist_ok=True)
    args = ["build", "--source-revision", revision, "--out", dest["index"]]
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
    stamp["dump"] = dump_digest()
    stamp_path.parent.mkdir(parents=True, exist_ok=True)
    tree.write_json(stamp_path, stamp)
    lines.append(f"Index: refreshed in {where}; index.py check passes; revision named {revision[:12]}"
                 + (f" (noted in the index as: {note_words(note)})" if note else "") + ".")
    if not dest["live"]:
        lines.append("  The live index was not touched: it describes the adopted ordinary build.")
    return lines, missing, {**settings, "revision": revision, "note": note, "rewritten": True}


def rewritten_files(state):
    """The tree files the kept rounds of a label rewrote, and the ones they removed."""
    kept = [r for r in state["rounds"] if r["status"] == "completed"]
    return (sorted({tree.TREE_PREFIX + f for r in kept for f in r.get("changed_files", [])}),
            sorted({tree.TREE_PREFIX + f for r in kept for f in r.get("removed_files", [])}))


def rewritten_lines(state):
    """Which files the kept rounds rewrote, and what in them nobody has read since."""
    changed, removed = rewritten_files(state)
    if not changed and not removed:
        return []
    under = len(tree.TREE_PREFIX)
    L = [f"  Files the kept rounds of this label rewrote ({len(changed)}, under {tree.TREE_PREFIX}): "
         + some([rel[under:] for rel in changed], 2)
         + (f"; removed ({len(removed)}): " + some([rel[under:] for rel in removed], 2) if removed else "")]
    L.append("  Their prose and headers were NOT edited and should be read: a docstring or a module header can still "
             "describe a declaration that is gone.")
    return L


def not_refreshed_lines(a, state, command=True):
    """After an apply that kept deletions and did not refresh the stored index."""
    whole = state["target"]["whole"]
    behind = len(state["deleted"]) - state.get("refreshed_deleted", 0)
    L = [f"  The stored index was NOT refreshed by this run.  It describes the tree before the "
         f"{'last ' if state.get('refreshed_deleted') else ''}{behind} deletion(s) this label has kept, so `existing.py "
         "name` still shows those names as live declarations, until an apply over the whole tree runs to its end (it "
         "refreshes it whatever its verdict; a stop does not)."]
    if command:
        L.append("  That is:  " + resume_command(a, state, *([] if whole else ["--whole-tree"])))
    return L


def rounds(a, cp, state, seeds, whole, identity):
    """Survey, then one round of the engine on what the survey supports, until it supports nothing.  Returns the
    last survey and the tree it was made on.  It ends early only by raising."""
    done = 0
    carried = None
    while True:
        T = Tree()
        RUN["prefix"] = f"the survey before round {1 + max([r['n'] for r in state['rounds']] + [0])}: "
        sv = survey(T, seeds, whole, a, identity, carried=carried)
        if sv["merges"]:                            # no second attempt when what a withdrawal rested on is unchanged
            # (only withdrawals with their basis: a round rolled back by a failed check or an engine that did not
            # complete is not a finding about its merges, and stops as before when nothing changed)
            set_tried_aside(sv, {k: v for k, v in tried_before(T, identity["build_id"]).items() if v.get("by") == "basis"})
        carried = sv["lookup"]                      # the stored index is asked once in a run
        RUN["prefix"] = ""
        seeds = set(sv["seeds"])
        state.update(affected=len(sv["affected"]), controls=controls()[1])
        cp.mark(state, T)
        nc = sv["coverage"]["negative_controls"]
        compiling = nc["compiled"] + ((sv["coverage"].get("maintained") or {}).get("negative_controls") or {}).get("compiled", [])
        if compiling or nc["not_in_tree"]:
            raise Halt("stopped", ("a negative control compiles: " + ", ".join(compiling[:4]) if compiling else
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
                       f"the same tools, and ended {earlier[-1]['status']}",
                       ["  " + str(earlier[-1].get("why") or "it deleted nothing"),
                        "  The merges need a hand.",
                        "  After that:  " + resume_command(a, state)])
        done += 1
        one_round(a, cp, state, T, sv, identity, whole)


def cmd_apply(a):
    if not a.label or not LABEL.fullmatch(a.label):
        raise Halt("usage", "apply needs --label NAME (letters, digits, dot, dash, underscore): it names the checkpoint")
    if a.source_revision and not COMMIT.fullmatch(a.source_revision):
        raise Halt("usage", "--source-revision takes a full 40-character commit")
    cp = Checkpoint(a.label)
    state = cp.load()
    commission = a.commission or (state or {}).get("commission") if a.resume else a.commission
    if not commission:
        raise Halt("refused", "apply changes Lean sources and deletes declarations: name the commission that authorizes it",
                   ["  consolidate.py apply --label " + a.label + " --commission <ID> ...",
                    "  The routine confers no authority.  It records the commission in the checkpoint;",
                    "  whoever runs it holds the authority to change these sources under that commission."])
    a.commission = commission
    hold_apply()                                    # one apply at a time; an engine still at work holds this too
    hold_run("apply", a.label, sys.argv[1:])        # and no plan beside it: they share the build and the dump
    stage("reading the checkpoint, the tree and the foundation build")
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
                   [f"  then {state['foundation']['build_id']}, now {identity['build_id']}.  A label's rounds",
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
    if a.resume and state["tree"]["digest"] != T.digest():
        differs = cp.changed_since(T)               # a hand fix after a stop is expected; it is said, not refused
        lines.append(f"Since the checkpoint, {len(differs)} tree file(s) changed"
                     + (": " + ", ".join(differs[:6]) + (" ..." if len(differs) > 6 else "") if differs else "")
                     + ".  The run continues from the tree as it is now.")
        state.setdefault("changed_between_runs", []).append({"at": now(), "files": differs[:200]})
    if git is not None and git["dirty"] and not a.resume:
        raise Halt("refused", "there are uncommitted changes under the tree root",
                   ["  " + ln for ln in git["dirty"][:6]] +
                   ["  Commit or discard them first, so that what this run changes can be told apart.  To continue a",
                    "  run of this label from its checkpoint instead:  consolidate.py apply --label " + a.label + " --resume"])
    if git is None and state and not a.resume and state["tree"]["digest"] != T.digest():
        differs = cp.changed_since(T)               # no git to say what changed: the checkpoint is the only witness
        raise Halt("refused", f"label {a.label} has a checkpoint, and the tree is not as it left it",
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
                 "tree": {"digest": T.digest()}, "rounds": [], "in_progress": None,
                 "deleted": [], "edited": False, "status": "running"}
    state.update(status="running", tools=tool_digest(), commission=a.commission)
    rec = None if a.fresh else unchanged(T, key, files, whole, identity, not (whole or a.no_widen))
    if rec and rec.get("by", "").startswith("apply") and rec.get("refresh_ok"):
        was = rec.get("refresh")        # the index it left must be this call's: same place, same cut, same revision
        if was and (was.get("revision"), was.get("note")) == revision_for(a, git) \
                and all(was.get(k) == v for k, v in refresh_settings(a, identity).items()):
            doc.update(unchanged_doc(rec), lines=lines + ["No file was edited; the index was not rewritten."])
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
                          + (("Their edits are committed; nothing else of this label is in the tree."
                              if edits_committed() else
                              "Their edits are in the working tree, uncommitted; nothing else of this label is."
                              if edits_committed() is False else
                              "Their edits are in the working tree (no repository here says whether they are "
                              "committed); nothing else of this label is.")
                             if kept else "The tree holds no edit of this label.")
                          + f"  Checkpoint: {shown(cp.path)}")
        if not any("--resume" in ln for ln in halt.lines):
            halt.lines.append("  When the cause is dealt with:  " + resume_command(a, state))
        if kept:                                    # a stop refreshes nothing: say what that leaves, and what to read
            behind = len(state["deleted"]) > state.get("refreshed_deleted", 0)
            halt.lines += (not_refreshed_lines(a, state, command=False) if behind else []) + rewritten_lines(state)
            halt.extra.update(index_refreshed=not behind, rewritten_files=rewritten_files(state)[0])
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
    # nothing supported is left: the verdict, then the index
    verdict, reasons = judge(sv)
    kept = [r for r in state["rounds"] if r["status"] == "completed"]
    # The run built the affected set and can have changed nothing else: the build holds the whole tree when every
    # other file had a current row before it started.
    complete = whole or all(states0.get(rel) in ("ok", "failed", "blocked", "cycle")
                            for rel in T.files if rel not in set(sv["affected"]))
    RUN["prefix"] = "the refresh of the index: "
    stage("starting")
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
            raise unexpected(exc, "the refresh of the index") from exc
    except Halt as halt:
        if halt.verdict in ("stopped", "tool-failure"):
            halt.lines.append("  The rounds are verified and kept; only the refresh of the index is outstanding.")
            stand(halt)
        raise
    if missing:
        sv["not_refreshed"] = missing
        verdict, reasons = judge(sv)
    mine = [r for r in kept if r.get("run") == a.run_id]
    made = ([f"Rounds kept in this run: {len(mine)}, {sum(r['declarations_deleted'] for r in mine)} declaration(s) "
             f"deleted in all (status --label {a.label} --json lists every round); the last:"] if len(mine) > 2 else []) \
        + [f"Round {r['n']} ({r['label']}): {r['declarations_deleted']} declaration(s) deleted, "
           f"{len(r['changed_files'])} file(s) rewritten, {len(r['removed_files'])} removed; verified"
           for r in (mine[-1:] if len(mine) > 2 else mine)]
    lines += made or ["No file was edited."]
    lines += more
    if kept and refreshed is None and len(state["deleted"]) > state.get("refreshed_deleted", 0):
        lines += not_refreshed_lines(a, state, command=not any("--whole-tree" in ln for ln in more))
    if kept:
        committed = edits_committed()
        lines.append(f"The edits of label {a.label} are committed, not published." if committed else
                     f"The edits of label {a.label} are in the working tree, uncommitted and unpublished: review them, "
                     "then commit them." if committed is False else
                     f"The edits of label {a.label} are in the working tree and unpublished (no repository here says "
                     "whether they are committed): review them, then commit them.")
        lines += rewritten_lines(state)
        doc.update(index_refreshed=refreshed is not None, rewritten_files=rewritten_files(state)[0])
    state.update(status=verdict, refresh=refreshed, stop=None)
    if refreshed is not None:
        state["refreshed_deleted"] = len(state["deleted"])      # the index now knows these deletions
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
    while (RUNS / f"{label}.json").exists():
        n += 1
        label = f"{a.label}-r{n}"
    rdir = cp.round_dir(n)
    RUN["prefix"] = f"round {n}: "
    stage("copying aside the files the engine can rewrite")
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
    maintained_before = maintained_read(rdir / "dump-before")
    controls_before = set(sv["coverage"]["negative_controls"]["failed_as_expected"])
    importers_before = {rel: T.dependents({rel}) - {rel} for rel in {migrate.rel_of(m["file"]) for m in sv["merges"]}}
    state["in_progress"] = {"n": n, "label": label, "circumstances": circumstances(sv, T, identity),
                            "pre_hashes": pre_hashes, "started_at": now(),
                            "planned": len(sv["merges"]),
                            "tried_on": standing(T, identity["build_id"]),
                            "merges": [{"file": m["file"], "delete": m["delete"], "survivor": m["survivor"]}
                                       for m in sv["merges"]]}
    cp.save(state)
    args = ["run", "--label", label, "-j", a.jobs, "--expect-build", identity["build_id"], "--dirty"]
    earlier = [w for w, _ in withdrawals()]
    if earlier:
        tree.write_json(WORK / f"tried-{label}.json", earlier)
        args += ["--tried", WORK / f"tried-{label}.json"]
    if not whole:
        args += ["--touching-file", WORK / "touching.txt"]
    code, text = run_tool("migrate.py", args, f"run-{label}")
    if code:
        tail = [ln for ln in text.strip().splitlines() if ln.strip()][-4:]
        raise Halt("stopped", f"round {n}: the engine did not complete (migrate.py run, exit {code})",
                   ["  " + ln[:300] for ln in tail] + [f"  full output: {shown(WORK / 'logs' / ('run-' + label + '.log'))}"])
    run_path = RUNS / f"{label}.json"
    run = json.loads(run_path.read_text(encoding="utf-8"))
    result = run["result"]
    deleted = [{"name": d["name"], "file": d["file"], "survivor": f["survivor"]["name"], "survivor_file": f["survivor"]["file"]}
               for f in run["families"] for d in f["deleted"]]
    taken_back = [{"name": d["name"], "file": d["file"], "why": (d.get("why") or {}).get("error")}
                  for f in run["families"] for d in f["taken_back"]]
    withdrawn = [dict(d, label=label) for f in run["families"] for d in f["taken_back"]]
    if not deleted:
        why = "; ".join(sorted({str(t["why"])[:160] for t in taken_back})[:3]) or "the engine planned nothing it could keep"
        restore_sources(rdir, pre_hashes)
        shutil.move(str(run_path), str(rdir / f"run.{label}.no-deletion.json"))
        said = {(t["file"], t["name"]): t["why"] for t in taken_back}
        state["rounds"].append({"n": n, "label": label, "status": "no-deletion", "why": why,
                                "circumstances": state["in_progress"]["circumstances"],
                                "tried_on": state["in_progress"]["tried_on"],
                                "tried": [dict(m, why=said.get((m["file"], m["delete"])))
                                          for m in state["in_progress"]["merges"]
                                          if not any(w["file"] == m["file"] and w["name"] == m["delete"]
                                                     and (w.get("basis") or {}).get("digest") for w in withdrawn)],
                                "withdrawn": withdrawn,
                                "taken_back": taken_back[:50], "started_at": state["in_progress"]["started_at"],
                                "finished_at": now()})
        state["in_progress"] = None
        cp.mark(state)
        # not a stop.  The withdrawals are recorded with what they rest on; the next survey sets them
        # aside, and the run ends `blocked` with them counted, unless something they rest on has changed.
        stage(f"deleted nothing; the engine withdrew {len(taken_back)} merge(s), recorded with their reasons "
            f"in {shown(rdir / ('run.' + label + '.no-deletion.json'))}")
        RUN["prefix"] = ""
        return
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
    stage("the checks that decide whether the round stays")
    T2 = Tree()
    states = row_states(T2, identity)[0]
    broken = sorted(rel for rel in sv["rows_ok"] if rel in T2.g and states.get(rel) != "ok")
    broken += [rel for rel in result.get("previously_ok_now_not", []) if rel not in broken]
    if broken:
        raise Halt("stopped", f"round {n}: {len(broken)} file(s) that compiled before it do not now",
                   ["  " + rel + " (" + str(states.get(rel)) + ")" for rel in broken[:8]])
    # a bridge or a corpus file outside the tree can name what the round deleted: it is no file of the tree's
    # build, so it is asked of the dump, which compiles the maintained subjects
    declared = set(controls()[2]) | set(controls()[0])      # (declared history may stop compiling: that is its point)
    lost = sorted(maintained_before - maintained_read(DATA / "dump") - declared)
    if lost:
        raise Halt("stopped", f"round {n}: {len(lost)} maintained file(s) outside the tree that compiled and were read "
                   "before it are not now: " + ", ".join(lost[:4]),
                   ["  " + rel for rel in lost[:8]] +
                   ["  A file kept as it came (a bridge to inherited names) that is meant to stop compiling is declared",
                    "  first in negative_controls.json (`history`); any other is a caller the merge has to move by hand."])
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
    # the declaration sets against the intended changes: every declaration read before the round
    # is read after it, or is one of the deletions the engine names.  Survivors that compile with unchanged digests
    # do not excuse a declaration that disappeared without a merge accounting for it.
    stage("checking the declaration sets against the intended deletions")
    intended = {(d["file"], migrate.shown(d["name"])) for d in deleted}
    before_keys = {(f, migrate.shown(nm)) for f, nm in migrate.digests(rdir / "dump-before")}
    after_keys = {(f, migrate.shown(nm)) for f, nm in migrate.digests(DATA / "dump")}
    unaccounted = sorted(before_keys - after_keys - intended)
    if unaccounted:
        raise Halt("stopped", f"round {n}: {len(unaccounted)} declaration(s) disappeared that no merge of the round "
                   "accounts for", ["  " + f"{nm} ({f})" for f, nm in unaccounted[:8]]
                   + ["  The survivors may all compile unchanged; an unaccounted deletion is refused all the same."])
    # the merges under σ: each deleted copy maps to its survivor, generated children follow their parents,
    # and the comparison engine certifies the dumps before and after under that σ.  A digest check cannot see a
    # reference that now reaches a different constant of the same structure (a shadowing alias, a substituted
    # survivor); σ can: under it the reference should reach σ of what it reached before.
    stage("certifying the round's merges under σ (compare.py)")
    history = {row.get("module") for row in (tree.read_json(rdir / "dump-before" / "INDEX.json").get("units") or {}).values()
               if row.get("file") in declared or (row.get("file") or "").removeprefix(tree.TREE_PREFIX) in declared}
    cert = migrate.certify(rdir / "dump-before", DATA / "dump", run, skip_modules=history - {None})
    tree.write_json(rdir / "certificate.json", cert)
    if not cert["certified"]:
        raise Halt("stopped", f"round {n}: the comparison under σ does not certify the round's merges "
                   f"({cert.get('problem_count', 0)} problem(s))",
                   ["  " + k + ": " + ", ".join(v[:4]) for k, v in list(cert["problems"].items())[:6]]
                   + [f"  certificate: {shown(rdir / 'certificate.json')}"])
    # it stays: keep what is needed to undo it
    changed = sorted(rel for rel in pre_hashes if rel in now_hashes and now_hashes[rel] != pre_hashes[rel])
    removed = sorted(rel for rel in pre_hashes if rel not in now_hashes)
    for rel in pre_hashes:
        if rel not in changed and rel not in removed:
            (rdir / "pre" / rel).unlink()
    shutil.rmtree(rdir / "dump-before", ignore_errors=True)
    state["rounds"].append({"n": n, "label": label, "status": "completed",
                            "circumstances": state["in_progress"]["circumstances"], "declarations_deleted": len(deleted),
                            "merges_taken_back": len(taken_back), "withdrawn": withdrawn,
                            "deleted": deleted, "changed_files": changed,
                            "removed_files": removed, "prior_text": shown(rdir / "pre"),
                            "run": a.run_id, "started_at": state["in_progress"]["started_at"],
                            "finished_at": now()})
    state["deleted"] += deleted
    state["edited"] = True
    state["in_progress"] = None
    cp.mark(state, T2)
    RUN["prefix"] = ""


# -- status

def cmd_status(a):
    """What is running, the last finished result and the checkpoints.  It builds nothing and writes nothing.  Exit 0
    when it read the place it was asked about; with --expect-build, a place on another foundation build (or with
    no Lean environment to tell) is said in words and exits 3, and none of its results is shown."""
    expected = None
    if a.expect_build:
        identity, problem = identity_of(a.expect_build)
        if identity is None:
            doc = {"schema": RESULT_SCHEMA, "action": "status", "scratch": shown(WORK), "expected_build": a.expect_build,
                   "mismatch": problem}
            if a.json:
                print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
            else:
                print(f"Consolidation routine: status was asked for foundation build {a.expect_build}, and this place "
                      f"cannot be shown to be on it:\n  {problem}\nNothing under {shown(WORK)} is reported: it would be "
                      "another build's results.  Ask in the workspace (or with the candidate) that is on that build, "
                      "or without --expect-build for whatever this place holds.")
            return EXIT["tool-failure"]
        expected = {k: identity[k] for k in ("build_id", "kind")}
    run = run_state()                               # before the last result: a run that ends meanwhile is then read
    applying = lock_held(WORK / "apply" / "LOCK")
    last = tree.read_json(WORK / "last.json")
    labels = sorted(p.parent.name for p in (WORK / "apply").glob("*/state.json")) if (WORK / "apply").is_dir() else []
    if a.label:
        labels = [x for x in labels if x == a.label]
    states = [Checkpoint(x).load() for x in labels]
    doc = {"schema": RESULT_SCHEMA, "action": "status", "scratch": shown(WORK), "last_result": last or None,
           "foundation": expected,
           "running": {k: run.get(k) for k in ("action", "label", "args", "started_at", "stage", "stage_at")}
           if run and run["alive"] else None,
           "interrupted": {k: run.get(k) for k in ("action", "label", "args", "started_at", "stage", "stage_at")}
           if run and not run["alive"] else None,
           "checkpoints": [{k: s.get(k) for k in ("label", "commission", "status", "started_at", "updated_at", "target",
                                                   "stop", "refresh")}
                           | {"foundation": {k: s["foundation"].get(k) for k in ("build_id", "kind")},
                              "rounds": [{k: r.get(k) for k in ("n", "label", "status", "declarations_deleted", "why",
                                                                 "changed_files", "removed_files", "prior_text")}
                                         for r in s["rounds"]],
                              "round_in_progress": (s.get("in_progress") or {}).get("n"),
                              "round_running": bool(s.get("in_progress")) and applying,
                              "interrupted_round": None if applying else (s.get("in_progress") or {}).get("n"),
                              "declarations_deleted": len(s.get("deleted", []))}
                           for s in states if s]}
    if a.json:
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False))
        return 0
    # The Lab returns the end of what a script prints, so what matters most comes last: the checkpoints first (one
    # line each, the most recent in full), then the last finished result with its verdict line, then, when a run
    # is under way or was interrupted, that.
    L = [f"Consolidation routine: results under {doc['scratch']} (scratch; nothing here is committed)."]
    if expected:
        L.append(f"Foundation build: {expected['build_id']} ({expected['kind']}), as asked for.")
    points = sorted(doc["checkpoints"], key=lambda c: str(c.get("updated_at") or ""))
    if len(points) > SHOWN + 1:
        L.append(f"Checkpoints: {len(points)}; the {SHOWN + 1} last updated are shown (--json lists all, --label L shows one).")
        points = points[-(SHOWN + 1):]
    for s in points:
        full = s is points[-1] or s["round_running"] or s["interrupted_round"]
        L.append(f"Checkpoint {s['label']} (commission {s['commission']}): {s['status']}; "
                 f"{s['declarations_deleted']} declaration(s) deleted over {sum(1 for r in s['rounds'] if r['status'] == 'completed')} "
                 f"verified round(s); updated {s['updated_at']}"
                 + (f"; foundation {s['foundation']['build_id']} ({s['foundation']['kind']})" if full else ""))
        if not full:
            continue
        if len(s["rounds"]) > 2:
            L.append(f"  ({len(s['rounds']) - 2} earlier round(s) not shown; --json lists them)")
        for r in s["rounds"][-2:]:
            L.append(f"  round {r['n']} {r['status']}" + (f": {r['declarations_deleted']} deleted, prior text "
                     f"of {len(r['changed_files']) + len(r['removed_files'])} file(s) in {r['prior_text']}" if r["status"] == "completed"
                     else f": {cut(r.get('why'), 200)}"))
        if s["round_running"]:
            L.append(f"  round {s['round_in_progress']} is running now (its engine or its checks): its edits are in the tree and "
                     "are kept or undone when it ends")
        elif s["interrupted_round"]:
            L.append(f"  round {s['interrupted_round']} was interrupted: apply --label {s['label']} --resume rolls it back and continues")
        if s.get("stop") and not s["round_running"]:
            L.append(f"  stopped: {cut(s['stop']['reason'], 200)}")
        if s.get("refresh"):
            L.append(f"  index: {s['refresh'].get('index')} at revision {str(s['refresh'].get('revision'))[:12]}")
    if a.label and not doc["checkpoints"]:
        L.append(f"No checkpoint for label {a.label}.")
    if last:
        L.append(f"Last {'finished ' if doc['running'] or doc['interrupted'] else ''}result ({last.get('action')}, {last.get('at')}):")
        L += ["  " + ln for ln in text_report(last).split("\n")]
    elif doc["running"]:
        L.append("No plan or apply has finished in this workspace yet.")
    elif not doc["interrupted"]:
        L.append("No plan or apply has been run in this workspace.")
    else:
        L.append("No plan or apply has finished in this workspace.")
    if doc["running"]:
        L.append("RUNNING: " + running_words(run) + ".")
        L.append("  A client that stopped waiting did not stop it.  Ask `status` again for its result; a second plan or "
                 "apply is refused until it ends.")
    elif doc["interrupted"]:
        r = doc["interrupted"]
        L.append(f"INTERRUPTED: the {r['action']}{' --label ' + r['label'] if r.get('label') else ''} started "
                 f"{r['started_at']} ended without a result, at stage: {r['stage']} (no process of it is alive).")
        L.append("  What it built is kept and reused.  " + ("Run the plan again." if r["action"] == "plan" else
                 f"Continue with: consolidate.py apply --label {r.get('label')} --resume"))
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
        p.add_argument("--no-widen", action="store_true",
                       help="do not ask the stored index for copies of the target's declarations in tree files outside "
                            "the built set, and add none: compare only with what the target's own set builds")
        p.add_argument("--json", action="store_true", help="one JSON document instead of the report")
        if name == "plan":
            p.add_argument("--no-build", action="store_true", help="report from the results already there; build nothing")
        else:
            p.add_argument("--label", help="names this run's checkpoint")
            p.add_argument("--commission", help="the commission that authorizes the change; recorded in the checkpoint")
            p.add_argument("--participant", help="who runs it, for the record")
            p.add_argument("--max-rounds", type=int, default=8)
            p.add_argument("--resume", action="store_true", help="continue this label from its checkpoint")
            p.add_argument("--source-revision", help="the commit the tree is at, where git cannot say (a Lab workspace)")
            p.add_argument("--workspace", help="the Lab workspace, for the index's record")
            p.add_argument("--out", help="write the index under this directory instead")
            p.add_argument("--include-unpublished", action="store_true", help="passed to index.py build (see README: unpublished sources)")
    p = sub.add_parser("status", help="what is running, the last result and the checkpoints, read-only")
    p.add_argument("--label")
    p.add_argument("--json", action="store_true")
    p.add_argument("--expect-build", help="assert the foundation build whose results are asked for; a place on another "
                                          "build says so and shows nothing")
    a = ap.parse_args(argv)
    try:
        return {"plan": cmd_plan, "apply": cmd_apply, "status": cmd_status}[a.cmd](a)
    except Halt as halt:
        doc = dict(halt.extra)
        doc.update(action=doc.get("action") or a.cmd, verdict=halt.verdict, reasons=[halt.reason])
        doc["lines"] = doc.get("lines") or halt.lines
        return finish(doc, getattr(a, "json", False), save=halt.save and halt.verdict not in ("usage",))
    except SystemExit as exc:                       # a tool imported here refused: say it plainly
        if isinstance(exc.code, int) or exc.code is None:
            raise
        return finish({"action": a.cmd, "verdict": "tool-failure", "reasons": [str(exc.code)]}, getattr(a, "json", False))
    finally:
        release_run()


if __name__ == "__main__":
    sys.exit(main())
