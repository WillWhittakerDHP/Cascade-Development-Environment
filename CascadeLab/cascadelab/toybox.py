"""The Toy Box: small instruments for developing mathematical understanding (CE-24).

Scratch work needs no paperwork: run any Lab instrument (`sql run`, `history`, `relational`, a `python_script`, a
`toy determine`) and throw the output away.  Two things are added here:

  toy determine SPEC.json   which situations are consistent with some evidence, and what that evidence does or does
                            not determine about a target (now, or after updates); also finds a witness acceptable to
                            a caller-supplied check, or certifies there is none, or says it stopped.
  toy witness RESULT --compare NAME   isolate the first disagreement of a saved `sql run` comparison, with the raw
                            rows on both sides, the situation and the steps that led there.
  toy keep / reinterpret / show       retain a run that supports a claim: the inputs (verbatim, with digests), the
                            raw result (which carries access, steps, versions, observations, errors and comparisons)
                            and, separately, interpretations.  Another reader adds a different interpretation of the
                            same saved behaviour without touching it.

CASCADELAB-TOY-DETERMINE-1:
  {"schema": ..., "rows": [[v, ...], ...]  (the possible rows; a situation is any subset)
                  | "sorts": [[v, ...], ...] (rows = their product),
   "observed": [[...], ...] | {"situation": PATH, "relation": R},     the situation the evidence was read from
   "evidence": READ,                         what was read from it (situations are kept that give the same value)
   "targets": {name: READ, ...},
   "find": {"check": "file.py:function" | READ-equals, "value"?: V}?  find a situation S with check(S) true
                                                                     (READ form: READ(S) == value)
   "budget": n?}                              stop after examining n situations (reported as stopped)
  READ: {"rows": true} | {"all": [READ, ...]} (each, as a list) | {"counts_by": i} (sorted [[v, n], ...], n > 0) | {"project": [i, ...]} (sorted distinct)
        | {"after": [["delete" | "insert", v, ...], ...], "then": READ} | {"custom": "file.py:function"}
"""
import datetime
import hashlib
import importlib.util
import itertools
import json
import os
import platform
from collections import Counter
from pathlib import Path

from . import LAB_ID, outcomes

DETERMINE_SCHEMA = "CASCADELAB-TOY-DETERMINE-1"
KEPT_SCHEMA = "CASCADELAB-TOY-KEPT-1"
WITNESS_SCHEMA = "CASCADELAB-TOY-WITNESS-1"
# The bank's own data files: never kept, never committed (the same markers workspace_publish refuses).
PROTECTED_MARKERS = (b"CASCADELAB-READER-PACKET-1", b"CASCADELAB-BANK-SNAPSHOT-1", b"Cascade_Gen9_Case_Bank_Companion")

ENTRANCE = {
    "toy_box": "toys and tools for developing mathematical understanding; scratch work needs no paperwork",
    "try": ["cascadelab sql run CascadeLab/examples/sql/halves_delete.json --situation "
            "CascadeLab/examples/sql/crossed.json --out /tmp/crossed.json   (a small database)",
            "cascadelab toy determine CascadeLab/examples/toybox/counts_after_delete.json   (what evidence determines)",
            "cascadelab toy determine CascadeLab/examples/toybox/find_consistent.json   (a witness, by your check)",
            "python_script / `cascadelab history`, `relational`, `observability`   (functions and generators)"],
    "isolate": "cascadelab toy witness RESULT.json --compare NAME   (first disagreement, raw rows on both sides)",
    "retain": ["cascadelab toy keep FILE... --name N --claim TEXT [--interpretation TEXT --by WHO]  "
               "(to Research/Toys/N/)",
               "cascadelab toy reinterpret Research/Toys/N --by WHO --text TEXT   (another reading, same behaviour)"],
    "to_trials": "a toy witness can become a regression of an implementation trial: `cascadelab trial regress`; "
                 "a trial's witness (`cascadelab trial witness RUN`) is itself a toy-sized input",
    "guide": "CascadeLab/docs/TOYBOX_AND_TRIALS.md",
}


class ToyError(ValueError):
    pass


def _mod(path):
    spec = importlib.util.spec_from_file_location(f"toy_{Path(path).stem}", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def _custom(base, ref):
    f, fn = ref.split(":")
    return getattr(_mod(Path(base) / f), fn)


def read(base, r, rows):
    """Evaluate a READ on a situation given as a list of rows."""
    if r.get("rows"):
        return sorted(map(list, rows))
    if "all" in r:
        return [read(base, q, rows) for q in r["all"]]
    if "counts_by" in r:
        c = Counter(row[r["counts_by"]] for row in rows)
        return sorted([k, n] for k, n in c.items() if n > 0)
    if "project" in r:
        return sorted(list(x) for x in {tuple(row[i] for i in r["project"]) for row in rows})
    if "after" in r:
        cur = [list(x) for x in rows]
        for op in r["after"]:
            row = list(op[1:])
            if op[0] == "delete":
                cur = [x for x in cur if x != row]
            elif op[0] == "insert":
                if row not in cur:
                    cur.append(row)
            else:
                raise ToyError(f"unknown update {op[0]!r}")
        return read(base, r["then"], cur)
    if "custom" in r:
        return _custom(base, r["custom"])(rows)
    raise ToyError(f"unknown READ {r!r}")


def determine(path, budget=None):
    p = Path(path)
    x = json.loads(p.read_text())
    if x.get("schema") != DETERMINE_SCHEMA:
        raise ToyError(f"schema must be {DETERMINE_SCHEMA}")
    base = p.parent
    universe = x.get("rows") or [list(t) for t in itertools.product(*x["sorts"])]
    obs = x.get("observed")
    fixture = None
    if isinstance(obs, dict):
        sp = (base / obs["situation"]).resolve()
        obs_rows = json.loads(sp.read_text())["relations"][obs.get("relation", "G")]["rows"]
        fixture = {"path": obs["situation"], "sha256": hashlib.sha256(sp.read_bytes()).hexdigest()}
    else:
        obs_rows = obs
    if "evidence" in x and obs_rows is None:
        raise ToyError("evidence needs the observed situation it was read from (`observed`)")
    budget = budget if budget is not None else x.get("budget")
    domain = 2 ** len(universe)
    ev_val = read(base, x["evidence"], obs_rows) if obs_rows is not None and "evidence" in x else None
    find = x.get("find")
    check = None
    if find:
        check = (_custom(base, find["check"]) if isinstance(find.get("check"), str)
                 else (lambda s, r=find["check"], v=find.get("value"): outcomes.canon(read(base, r, s)) ==
                       outcomes.canon(v)))
    consistent, searched, found = [], 0, None
    stopped = False
    for k in range(len(universe) + 1):
        for combo in itertools.combinations(universe, k):
            if budget is not None and searched >= budget:
                stopped = True
                break
            searched += 1
            s = [list(r) for r in combo]
            if ev_val is not None and outcomes.canon(read(base, x["evidence"], s)) != outcomes.canon(ev_val):
                continue
            consistent.append(s)
            if check and found is None and check(s):
                found = s
        if stopped:
            break
    out = {"schema": DETERMINE_SCHEMA + "-RESULT", "spec": {"path": str(p), "sha256": hashlib.sha256(
        p.read_bytes()).hexdigest()}, "fixture": fixture, "lab": LAB_ID, "python": platform.python_version(),
           "universe_rows": len(universe), "domain": domain, "searched": searched, "budget": budget}
    if ev_val is not None:
        out["evidence"] = {"read": x["evidence"], "value": ev_val, "observed": obs_rows,
                           "consistent_situations": consistent if not stopped else None,
                           "consistent_count": len(consistent) if not stopped else None}
    out["targets"] = {}
    if ev_val is not None and not stopped and not consistent:
        out["evidence"]["inconsistent"] = ("no situation over the declared rows gives this evidence (is the observed "
                                           "situation outside them?): nothing is determined")
        for name in x.get("targets") or {}:
            out["targets"][name] = {"kind": "error", "why": "the evidence is inconsistent with the declared rows"}
        out["exit"] = 1
        return out
    for name, r in (x.get("targets") or {}).items():
        if stopped:
            out["targets"][name] = {"kind": "stopped", "reason": "budget", "searched": searched, "domain": domain,
                                    "note": "not every situation consistent with the evidence was examined: this "
                                            "says nothing about whether the target is determined"}
            continue
        vals = {}
        for s in consistent:
            vals.setdefault(outcomes.canon(read(base, r, s)), s)
        if len(vals) == 1:
            (v, s), = vals.items()
            out["targets"][name] = {"kind": "determination", "value": json.loads(v),
                                    "over": len(consistent), "note": "every situation consistent with the "
                                                                     "evidence gives this value"}
        else:
            out["targets"][name] = {"kind": "alternatives", "values": [json.loads(v) for v in vals],
                                    "witnesses": [{"value": json.loads(v), "situation": s} for v, s in vals.items()],
                                    "note": "the evidence leaves exactly these values open; each has a witness "
                                            "situation consistent with the evidence"}
    if find:
        if found is not None:
            out["find"] = {"kind": "witness", "value": found, "note": "one acceptable situation; others may be "
                                                                     "acceptable too"}
        elif stopped:
            out["find"] = {"kind": "stopped", "reason": "budget", "searched": searched, "domain": domain,
                           "note": "the search stopped before covering the domain: NOT an obstruction"}
        else:
            out["find"] = {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": searched,
                                                                  "domain": domain,
                                                                  "method": "every subset of the declared rows"}}
    out["exit"] = 0
    return out


# ------------------------------------------------------------------------------------------------ witness

def witness(result_path, compare):
    """The first checkpoint where a saved `sql run` comparison disagrees, with the raw rows on both sides."""
    r = json.loads(Path(result_path).read_text())
    if r.get("schema") != "CASCADELAB-SQL-RESULT-1":
        raise ToyError("toy witness reads a saved `sql run --out` result")
    c = (r.get("compare") or {}).get(compare)
    if not c:
        raise ToyError(f"no comparison {compare!r}; the result has: {', '.join(r.get('compare') or {})}")
    for cp in r["checkpoints"]:
        at = (c.get("at") or {}).get(cp)
        if at and at.get("verdict") == "disagree":
            o, (a, b) = c["observation"], c["realizations"]
            k = r["checkpoints"].index(cp)
            return {"schema": WITNESS_SCHEMA, "from": {"path": str(result_path),
                                                       "sha256": hashlib.sha256(Path(result_path).read_bytes())
                                                       .hexdigest(), "experiment": r.get("experiment")},
                    "compare": compare, "checkpoint": cp, "steps_before": r["checkpoints"][1:k + 1],
                    "structure": c.get("structure"), "equality": c.get("equality"), "levels": at.get("levels"),
                    "situation": (r.get("situations") or {}).get(cp),
                    "rows": {a: r["observations"][cp][o].get(a), b: r["observations"][cp][o].get(b)},
                    "agreed_before": [x for x in r["checkpoints"][:k] if (c["at"].get(x) or {}).get("verdict")
                                      == "agree"]}
    return {"schema": WITNESS_SCHEMA, "compare": compare, "checkpoint": None,
            "note": "no checkpoint disagrees under this comparison"}


# ------------------------------------------------------------------------------------------------ keeping

def _protected(data):
    return any(m in data[:2_000_000] for m in PROTECTED_MARKERS)


def keep(files, name, claim=None, interpretation=None, by=None, cmd=None, where=None):
    if not name or "/" in name or name.startswith("."):
        raise ToyError(f"{name!r}: a name, not a path")
    from .trial import repo_root
    root = Path(where) if where else repo_root() / "Research" / "Toys"
    d = root / name
    if (d / "KEPT.json").exists():
        raise ToyError(f"{d}/KEPT.json exists: keep a new name, or add a reading with `toy reinterpret`")
    items = []
    files = list(files)
    for f in list(files):                   # a saved result brings the inputs it names, so they are kept verbatim too
        try:
            r = json.loads(Path(f).read_text())
        except (ValueError, UnicodeDecodeError):
            continue
        named = []
        if isinstance(r, dict) and r.get("schema") == "CASCADELAB-SQL-RESULT-1":
            e = r.get("experiment") or {}
            named = [e.get("path"), (e.get("situation_override") or {}).get("path")]
        elif isinstance(r, dict) and r.get("schema") == DETERMINE_SCHEMA + "-RESULT":
            named = [(r.get("spec") or {}).get("path")]
            if r.get("fixture"):
                named.append(str(Path(r["spec"]["path"]).parent / r["fixture"]["path"]))
        for n in named:
            if n and Path(n).is_file() and os.path.normpath(n) not in {os.path.normpath(str(x)) for x in files}:
                files.append(os.path.normpath(n))
    for f in files:
        b = Path(f).read_bytes()
        if _protected(b):
            raise ToyError(f"{f} looks like protected case-bank material (a reader packet, bank snapshot or the "
                           "companion); it is not kept. Cite the draw's request id instead.")
        try:
            content, kind = json.loads(b), "json"
        except ValueError:
            content, kind = b.decode("utf-8", "replace"), "text"
        items.append({"path": str(f), "sha256": hashlib.sha256(b).hexdigest(), "kind": kind, "content": content})
    behaviour = {"files": items, "command": cmd, "environment": {"lab": LAB_ID, "python": platform.python_version()}}
    kept = {"schema": KEPT_SCHEMA, "name": name, "claim": claim,
            "kept_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "behaviour": behaviour, "behaviour_sha256": hashlib.sha256(outcomes.canon(behaviour).encode()).hexdigest(),
            "note": "behaviour is what was run and observed, verbatim; interpretations live in INTERPRETATIONS.jsonl "
                    "and never change it"}
    d.mkdir(parents=True, exist_ok=True)
    (d / "KEPT.json").write_text(json.dumps(kept, indent=1) + "\n")
    if interpretation:
        reinterpret(d, by or "unnamed", interpretation, claim)
    return {"kept": os.path.relpath(d), "behaviour_sha256": kept["behaviour_sha256"], "files": [i["path"] for i in items]}


def reinterpret(d, by, text, reading_of=None):
    d = Path(d)
    k = json.loads((d / "KEPT.json").read_text())
    row = {"by": by, "text": text, "reading_of": reading_of, "behaviour_sha256": k["behaviour_sha256"],
           "at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    with open(d / "INTERPRETATIONS.jsonl", "a", encoding="utf-8") as f:
        f.write(json.dumps(row, ensure_ascii=False) + "\n")
    return {"added": row}


def show(d):
    d = Path(d)
    k = json.loads((d / "KEPT.json").read_text())
    intact = hashlib.sha256(outcomes.canon(k["behaviour"]).encode()).hexdigest() == k["behaviour_sha256"]
    ints = [json.loads(l) for l in (d / "INTERPRETATIONS.jsonl").read_text().splitlines() if l.strip()] \
        if (d / "INTERPRETATIONS.jsonl").is_file() else []
    return {"name": k["name"], "claim": k.get("claim"), "kept_at": k.get("kept_at"), "behaviour_intact": intact,
            "files": [{"path": i["path"], "sha256": i["sha256"]} for i in k["behaviour"]["files"]],
            "command": k["behaviour"].get("command"), "interpretations": ints}
