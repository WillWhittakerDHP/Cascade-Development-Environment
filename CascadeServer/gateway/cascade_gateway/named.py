"""Searching a workspace or a revision by name.

    search_theorems(…, population="workspace:<name>")     the Lean that workspace has written or changed, as it is now
    search_theorems(…, population="revision:<commit>")    the corpus at that commit when its edition is kept, else the
                                                          Lean that commit has written or changed

Each is made into a population directory (population.py) and searched by the same code as the current one, beside the
adopted foundation. The rest of the corpus is not in it. A name gives no access: a workspace is read by its own
commission, a commit by one bound to it (present.py), and a commission on one corpus revision names only its own (trials.py). Corpus files are read by CascadeMemory/consolidation/sync.py in the workspace's sandbox; other research files
by expindex.py's extractor, under content keys, so nothing is compiled twice.
"""
from __future__ import annotations

import asyncio
import contextvars
import hashlib
import json
import re
import shutil
from pathlib import Path

from . import core as C, edition as ED, expindex as EX

ROOT = C.STATE / "populations"
FORM = re.compile(r"(workspace):([A-Za-z0-9._-]{1,120})|(revision):([0-9a-f]{7,40})")
MOST_FILES, KEEP = 40, 20
TOOLS = "CascadeMemory/consolidation/"
AT: contextvars.ContextVar = contextvars.ContextVar("named_population", default=None)     # (name, directory, stamp)


def parse(name):
    m = FORM.fullmatch(name) if isinstance(name, str) else None
    return (m[1] or m[3], m[2] or m[4]) if m else (None, None)


def _edition(rev):
    """The kept edition made from this revision, or one whose corpus is the same."""
    for d in sorted((ED.home() / "editions").glob("*/EDITION.json")):
        doc = ED._read(d) or {}
        if str(doc.get("revision") or "").startswith(rev) and (d.parent / "population/POPULATION.json").is_file():
            return d.parent, doc
    return None, None


def _lean(names):
    return sorted({n for n in names if n.endswith(".lean") and not n.startswith(TOOLS)})


def _workspace(ws):
    from . import inspect as I
    m = C.get_ws(ws)
    if m.get("system") or (m.get("kind") or "research") != "research":
        raise C.GatewayError(f"{ws} is not a research workspace")
    head = C.git(ws, "rev-parse", "HEAD").strip()
    base = C.main_base(ws, head) or m.get("head_at_creation") or head
    names = C.git(ws, "diff", "--name-only", "--diff-filter=d", "--no-renames", "-z", base).split("\0")
    names += C.git(ws, "ls-files", "--others", "--exclude-standard", "-z").split("\0")
    every = set(_lean(names + C.git(ws, "ls-files", "-z").split("\0")))
    return {"files": _lean(names), "all": every, "read": lambda p: C.read_file(ws, p).encode(), "ws": ws, "revision": head, "base": base,
            "job_ws": ws, "allowed": I.allowed_experimental_file}


def _revision(rev):
    from . import inspect as I
    commit, url, git = I.pinned_git("exp:" + rev, "")
    for main in ("refs/heads/main", "refs/remotes/origin/main"):
        try:
            base = git("merge-base", commit, main).decode().strip()
            break
        except C.NotFound:
            base = None
    if not base:
        raise C.GatewayError(f"what {commit[:12]} wrote cannot be told: it shares no history with main here")
    names = [p.decode() for p in git("diff", "--name-only", "--diff-filter=d", "--no-renames", "-z", base, commit).split(b"\0")]
    every = {p.decode() for p in git("ls-tree", "-rz", "--name-only", commit).split(b"\0") if p.endswith(b".lean")}
    return {"files": _lean(names), "all": every, "read": lambda p: I.pinned_blob(git, commit, p, url + p), "ws": None,
            "revision": commit, "base": base, "job_ws": None, "allowed": I.readable(commit, git)}


async def _trace(ident, src, path, body, ext):
    """(records, None) or (None, why) for one research file outside the corpus."""
    from . import inspect as I
    paths = {p for p in src["all"] if src["allowed"](p)}
    try:
        sources = await asyncio.to_thread(I.import_closure, path, paths, src["read"])
    except (C.GatewayError, UnicodeDecodeError) as e:
        return None, str(e)[:300]
    key = EX.unit_key(ident["build_id"], ext, sources)
    f = EX.UNITS / f"{key}.json"
    if f.exists():
        unit = json.loads(f.read_text())
        return (unit["records"], None) if unit.get("ok") else (None, unit.get("error") or "did not compile")
    ws = src["job_ws"] or await asyncio.to_thread(EX.ensure_ws, ident)
    job, out, err = await C.run_job(ws, "elab", ["trace-pinned"], timeout=1800,
                                    stdin=json.dumps({"target": path, "sources": sources, "body": body}, ensure_ascii=False))
    rep = C.parse_json_tail(out)
    if not isinstance(rep, dict) or not rep.get("ok") or job["exit"]:
        return None, str((rep or {}).get("error") or err[-300:] or "did not compile")[-300:]
    return rep.get("records") or [], None


async def _corpus(src, files):
    """(rows, left out) for files of the corpus, read in the workspace that holds them."""
    if not src["ws"]:
        return [], [{"file": f, "state": "not read", "why": "no edition of the corpus is kept for this revision; open it in a workspace and name that"}
                    for f in files]
    rec, out, err = await C.run_job(src["ws"], "sync", ["trace", "--files", *files], timeout=3600)
    line = next((x for x in reversed(out.splitlines()) if x.startswith("SYNC-RESULT ")), None)
    doc = json.loads(line.removeprefix("SYNC-RESULT ")) if line else {"stopped": (out + err)[-300:] or "no answer"}
    if "stopped" in doc:
        return [], [{"file": f, "state": "not read", "why": doc["stopped"][:300]} for f in files]
    raw = await asyncio.to_thread(C.read_file, src["ws"], doc["rows"], 120_000_000)
    return [json.loads(x) for x in raw.splitlines()], doc["left_out"]


async def _make(name, ident, src, d):
    corpus = [f for f in src["files"] if f.startswith("CascadeMemory/")]
    others = [f for f in src["files"] if f not in corpus and src["allowed"](f)]
    left = [{"file": f, "state": "not read", "why": "not a place research Lean is read from"} for f in src["files"] if f not in corpus and f not in others]
    left += [{"file": f, "state": "not read", "why": f"only the first {MOST_FILES} files are read"} for f in others[MOST_FILES:]]
    body, ext = await asyncio.to_thread(EX.extractor)
    rows = []
    for f in others[:MOST_FILES]:
        got, why = await _trace(ident, src, f, body, ext)
        if why:
            left.append({"file": f, "state": "failed", "why": "did not compile", "first_error": why})
            continue
        rows += [{**{k: r[k] for k in EX.KEEP if k in r}, "file": f, "unit": f"{name}:{f}", "tier": name} for r in got if "stree" in r]
    if corpus:
        got, missed = await _corpus(src, corpus)
        rows += [{**r, "tier": name} for r in got]
        left += missed
    raw = "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rows)
    tmp = d.with_name(d.name + ".new")
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    (tmp / "structure.jsonl").write_text(raw, encoding="utf-8")
    read = len(src["files"]) - len(left)
    C.atomic_json(tmp / "POPULATION.json", {
        "schema": "CASCADE-POPULATION-1", "population": name, "revision": src["revision"], "base": src["base"], "foundation": ident["build_id"],
        "describes": f"the Lean {name} has written or changed since {src['base'][:12]}, beside the adopted foundation; the rest of the "
                     "corpus is not in it", "generated_at": C.now(),
        "structure": {"file": "structure.jsonl", "sha256": hashlib.sha256(raw.encode()).hexdigest(), "records": len(rows), "by_tier": {name: len(rows)}},
        "coverage": {"units": read, "by_tier": {name: read}, "left_out": left, "left_out_count": len(left)}})
    shutil.rmtree(d, ignore_errors=True)
    tmp.rename(d)
    for old in sorted((p for p in ROOT.iterdir() if p.is_dir() and p != d), key=lambda p: p.stat().st_mtime, reverse=True)[KEEP:]:
        shutil.rmtree(old, ignore_errors=True)
    return {}


async def use(principal, name, build):
    """Make the named population what this call searches. None when it is ready, else what to answer meanwhile."""
    from . import inspect as I
    kind, what = parse(name)
    if build:
        raise C.GatewayError("a named population is read against the ordinary build; leave build out")
    C.require(principal, "lean" if kind == "workspace" else "inspect")
    _, ident = I.resolve_build(None, None)
    if kind == "revision":
        d, doc = await asyncio.to_thread(_edition, what)
        if d is not None:
            AT.set((name, d / "population", {"state": "served", "current": False, "why": f"the corpus at {doc['revision'][:12]}, as asked"}))
            return None
    src = await asyncio.to_thread(_workspace if kind == "workspace" else _revision, what)
    if not src["files"]:
        raise C.GatewayError(f"{name} has written no Lean since {src['base'][:12]}, so there is nothing of its own to search")
    stamp = C.lean_tree_stamp(what) if kind == "workspace" else src["revision"]
    d = ROOT / hashlib.sha256(json.dumps([name, stamp, src["base"], ident["build_id"], EX.extractor()[1]]).encode()).hexdigest()[:32]
    if not (d / "POPULATION.json").is_file():
        ROOT.mkdir(parents=True, exist_ok=True)
        got = await I._long_poll(("population", d.name), lambda: _make(name, ident, src, d), {"population": name})
        if got["state"] != "complete":
            return got
    AT.set((name, d, {"state": "served", "current": False, "why": f"{name} as it stood when this was read, not the corpus"}))
    return None
