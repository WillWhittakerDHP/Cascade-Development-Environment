"""What a finished check or a publication says about the corpus.

A check that accepts files also looks their new and changed declarations up in the served edition (sandbox/elab.py,
from the modules it just compiled). This module turns that into a short notice: what is already there under another
name, what nearly is, what is the same once abbreviations are written out, and sweep leads on the declarations touched. The best few are
shown and the rest counted; `existing(workspace=…, files=…)` gives everything.

A recipient (the participant of a commission, or a connection outside one) is told each thing once, whichever of the
two calls comes first; it comes back when the declaration, or what matches it, changes. That record is about delivery
and nothing else: nobody owes a notice anything. A participant with a first reading open
gets none, and nothing is looked up for them.
"""
from __future__ import annotations

import hashlib
import json
import re

from . import candidates as CA, core as C, edition as ED

SHOWN = 5
ROOT = C.STATE / "point-of-use"
KEPT = 4000                                   # notices remembered for one recipient
RANK = ("same", "nearly", "unfolded", "sweep")


def _file(kind, name):
    return ROOT / kind / (re.sub(r"[^A-Za-z0-9._-]", "_", name)[:80] + "-" + hashlib.sha256(name.encode()).hexdigest()[:12] + ".json")


def _read(path, default):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def _write(path, doc):
    path.parent.mkdir(parents=True, exist_ok=True)
    C.atomic_json(path, doc)


def recipient(principal):
    com, part = (C.CALL.get() or (None, None, None))[2], C.CALL_PARTICIPANT.get()
    return f"{com}--{part or 'lead'}" if com else f"connection--{principal.name}"


def edition():
    """The edition a check should look things up in, or None when none that can answer is served."""
    d, _ = ED.served()
    return d.name if d and (d / "reader/TOOL").is_file() else None


def _items(rows, changed):
    out = []
    for r in rows:
        for kind in ("same", "nearly", "unfolded"):
            if r.get(kind):
                out.append((kind, r["name"], [r["digest"], r[kind]], r))
    for c in CA.for_names(changed, limit=20):
        out.append(("sweep", c["members"][0], [c["fingerprint"]], c))
    out.sort(key=lambda x: RANK.index(x[0]))
    return out


def _line(kind, r):
    if kind == "sweep":
        return f"sweep lead ({r['kind']}): " + ", ".join(r["members"][:3])
    at = f"{r['name']} ({r['file']}:{r['line']})"
    names = lambda pairs: ", ".join(n for n, _ in pairs[:3]) + (f" and {len(pairs) - 3} more" if len(pairs) > 3 else "")  # noqa: E731
    if kind == "same":
        return f"{at} is already in the corpus as {names(r['same'])}"
    if kind == "unfolded":
        return f"{at} is the same as {names(r['unfolded'])} once abbreviations are written out"
    return f"{at} is nearly {names(r['nearly'])} (equal up to binders or argument order)"


def _notice(principal, rows, changed, files, workspace, more=None):
    path = _file("told", recipient(principal))
    told = _read(path, [])
    new = []
    reuse = False
    for kind, name, what, r in _items(rows, changed):
        key = hashlib.sha256(json.dumps([kind, name, what], sort_keys=True).encode()).hexdigest()[:20]
        if key not in told:
            if len(new) < SHOWN and kind in ("same", "unfolded"):
                reuse = True
            new.append((key, _line(kind, r)))
    if new:                                     # everything found now is counted, so all of it has been told
        _write(path, (told + [k for k, _ in new])[-KEPT:])
    out = {**({"leads": [x for _, x in new[:SHOWN]]} if new else {}),
           **({"more": len(new) - SHOWN} if len(new) > SHOWN else {}), **(more or {})}
    if not out:
        return None
    if new:
        out["all"] = f"existing(workspace={workspace!r}, files={files[:4]!r}); matches to read, nothing is owed on them"
    stamp = ED.stamp()
    if reuse and stamp.get("current"):
        out["reuse"] = ("Consider reusing the matching construction. Inspect existing(name=…, callers=true) "
                        "and plan any justified merge with migrate(action='consolidate', targets=[…]).")
    return {**out, "from": {k: stamp[k] for k in ("revision", "current", "why") if k in stamp}}


def after_check(principal, workspace, files, report):
    """Take the lookup out of a check's report, remember it for the publication, and return the notice or None."""
    raw = report.pop("corpus", None) if isinstance(report, dict) else None
    if not raw or not report.get("ok"):
        return None
    sha = {r["path"]: r["sha256"] for m in report.get("modules", ()) for r in m["rows"] if r.get("path") and r.get("sha256")}
    path, rows, changed, why = _file("checked", workspace), [], [], set()
    had = _read(path, {})
    for f, res in raw["entry_points"].items():
        if "rows" not in res:
            why.add(res.get("unavailable") or res.get("refused") or "no answer")
            continue
        rows += res["rows"]
        changed += res["changed"]
        had[f] = {"sha256": sha.get(f), "edition": raw["edition"], "rows": res["rows"], "changed": res["changed"]}
    _write(path, dict(list(had.items())[-500:]))
    return _notice(principal, rows, changed, files, workspace,
                   {"not_looked_up": "; ".join(sorted(why))[:600]} if why else None)


def after_publish(principal, workspace, published):
    """The same for the Lean files of a commit, from the last check of exactly their present content."""
    lean = [f for f in published if f.endswith(".lean")]
    if not lean or edition() is None:
        return None
    had, rows, changed, unseen = _read(_file("checked", workspace), {}), [], [], 0
    for f in lean:
        try:
            now = hashlib.sha256((C.WS_ROOT / workspace / "repo" / f).read_bytes()).hexdigest()
        except OSError:
            continue                            # deleted in this commit
        h = had.get(f)
        if not h or h["sha256"] != now or h["edition"] != edition():
            unseen += 1
            continue
        rows += h["rows"]
        changed += h["changed"]
    return _notice(principal, rows, changed, lean, workspace, {
        "not_looked_up": f"{unseen} of {len(lean)} Lean files: not checked in this form against the served corpus"} if unseen else None)
