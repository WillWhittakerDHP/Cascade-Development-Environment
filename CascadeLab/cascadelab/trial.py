"""Implementation trials: competing, versioned working alternatives of one capability (CE-24).

A trial is a directory holding TRIAL.json (schema CASCADELAB-TRIAL-1) and the files it names.  Maintained trials
live in `CascadeLab/trials/<capability>/`; an investigator's own in `Research/Trials/<capability>/` of a workspace.
`cascadelab trial list` finds both.  The trial is the durable source: a successor resumes from it and Git, never
from its author's conversation.

TRIAL.json
  schema       "CASCADELAB-TRIAL-1"
  capability   name (the directory's name)
  title        one line
  demands      {id: {"statement", "lawful_inputs", "reads", "operations": [...], "continuations",
                     "query", "success": {"by": "equal" | "check" | "kind"}, "check"?: "file.py:function",
                     "precondition"?: name passed to the reference's lawful(),
                     "extends"?: another demand this one is stated relative to}}
               A demand's digest is the canonical JSON of its whole entry and of every demand it extends: change
               any word of them and every verdict recorded against the old text stops applying (`status` shows it
               as stale, never as pass).  Each run also keeps the demand text it was judged against.
  reference    {"file": "reference.py", "note"}         independent, explicit finite semantics: the same
               interface as a python alternative, plus optional lawful(precondition, state, op) -> bool
  alternatives {name: {"status": "active" | "retired", "reason"?: text, "kind": text?,
                       "versions": {"1": {"file", "demand", "note"?, "inherits"?: "alt@v",
                                          "status"?: "active" | "retired", "reason"?}}}}
               Version files are never edited once a run cites them: change one by `trial branch`, which copies
               it to a new version.  Rivals stay active side by side; `trial retire` keeps the files and runs.
  workloads    [file, ...]       CASCADELAB-TRIAL-WORKLOAD-1: {"initial": ..., "ops": [[name, arg, ...], ...],
                                 "limits"?: {...}, "note"?}.  "initial" may be {"situation": PATH, "relation": R}
                                 to reuse a Lab fixture (e.g. a Toy Box or SQL example situation) by reference.
  regressions  [file, ...]       workloads that came back from a witness (`trial regress`)
  grounds      [{"id", "file", "declarations": [...], "assumptions": [...], "supports": ["alt@v", ...],
                 "recorded": {"sha256", "build"}, "history": [...]}]
               Lean (or other) evidence SPECIFIC to an alternative: it may import the theory, the theory never
               imports it.  A Lean proof about a model of an updater does not verify the executable alternative.
  tradeoffs, limits, costs, rebuild   text the maintainer keeps current
  A version may carry "changed": {"evidence" | "demand" | "access" | "representation" | "procedure" |
  "resources": text}: when a result gets easier, which of these actually changed.

Each run (`trial run`) writes runs/<stamp>__<alt>@<v>__<workload>.json (CASCADELAB-TRIAL-RUN-1) with the digests of
everything it depended on (`keys`), what the alternative was passed, every checkpoint's reference and raw outcome,
the judgement, the first divergence and observed costs.  A run is evidence about those exact files only.
"""
import datetime
import hashlib
import json
import os
import platform
import shutil
import sqlite3
import subprocess
import sys
import time
from pathlib import Path

from . import LAB_ID, outcomes

SCHEMA = "CASCADELAB-TRIAL-1"
RUN_SCHEMA = "CASCADELAB-TRIAL-RUN-1"
WORKLOAD_SCHEMA = "CASCADELAB-TRIAL-WORKLOAD-1"
WITNESS_SCHEMA = "CASCADELAB-TRIAL-WITNESS-1"
LAB = Path(__file__).resolve().parent.parent
DRIVER = Path(__file__).resolve().parent / "trial_driver.py"
ACCESS = {"passed_to_alternative": "initial and limits once (make), then each operation alone (apply), then the "
                                   "query name (observe); never the reference, the demand, the workload file or "
                                   "the source after loading",
          "enforced": ["what the runner passes (separate process, request on stdin)",
                       "wall-clock timeout per run (reported as a stopped outcome, never as an obstruction)",
                       "SQL alternatives: the Lab's SQLite authorizer (no ATTACH, PRAGMA, transaction control)"],
          "assumed": ["the alternative does not read files or the network on its own (not confined beyond the "
                      "research server's job sandbox)",
                      "search budgets in `limits` are honoured by the alternative itself"]}


class TrialError(ValueError):
    pass


# ------------------------------------------------------------------------------------------------ finding

def repo_root():
    """$CASCADELAB_REPO, else the nearest directory at or above the working directory that holds CascadeLab/
    (the repository root, where the `lab` tool runs), else the working directory."""
    if os.environ.get("CASCADELAB_REPO"):
        return Path(os.environ["CASCADELAB_REPO"])
    here = Path.cwd().resolve()
    for p in (here, *here.parents):
        if (p / "CascadeLab" / "cascadelab").is_dir():
            return p
    return here


def safe_name(name):
    if not name or "/" in name or "\\" in name or name.startswith(".") or name in ("..",):
        raise TrialError(f"{name!r}: a name, not a path")
    return name


def roots():
    r = repo_root()
    seen, out = set(), []
    for p in (LAB / "trials", r / "CascadeLab" / "trials", r / "Research" / "Trials"):
        if p.is_dir() and p.resolve() not in seen:
            seen.add(p.resolve())
            out.append(p)
    return out


def find(cap):
    p = Path(cap)
    if (p / "TRIAL.json").is_file():
        return p
    for root in roots():
        if (root / cap / "TRIAL.json").is_file():
            return root / cap
    raise TrialError(f"no trial {cap!r} (looked in {', '.join(map(str, roots())) or 'no trial roots'}); "
                     "`cascadelab trial list` shows them")


def load(cap):
    d = find(cap)
    t = json.loads((d / "TRIAL.json").read_text())
    if t.get("schema") != SCHEMA:
        raise TrialError(f"{d}/TRIAL.json: schema must be {SCHEMA}")
    for k in ("demands", "reference", "alternatives"):
        if not t.get(k):
            raise TrialError(f"{d}/TRIAL.json: needs {k}")
    for a, ad in t["alternatives"].items():
        for v, vd in (ad.get("versions") or {}).items():
            if vd.get("demand") not in t["demands"]:
                raise TrialError(f"{a}@{v}: unknown demand {vd.get('demand')!r}")
            if not (d / vd["file"]).is_file():
                raise TrialError(f"{a}@{v}: missing file {vd['file']}")
    return d, t


def save(d, t):
    (d / "TRIAL.json").write_text(json.dumps(t, indent=1, ensure_ascii=False) + "\n")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def digest(obj):
    return hashlib.sha256(outcomes.canon(obj).encode()).hexdigest()


def listing():
    out = []
    for root in roots():
        for f in sorted(root.glob("*/TRIAL.json")):
            try:
                t = json.loads(f.read_text())
            except ValueError:
                continue
            alts = t.get("alternatives") or {}
            out.append({"capability": t.get("capability", f.parent.name), "title": t.get("title"),
                        "path": _rel(f.parent),
                        "demands": sorted(t.get("demands") or {}),
                        "active": sorted(f"{a}@{v}" for a, ad in alts.items() if ad.get("status", "active") == "active"
                                         for v, vd in (ad.get("versions") or {}).items()
                                         if vd.get("status", "active") == "active"),
                        "retired": sorted(f"{a}@{v}" for a, ad in alts.items() for v, vd in
                                          (ad.get("versions") or {}).items()
                                          if ad.get("status") == "retired" or vd.get("status") == "retired")})
    return out


def _rel(p):
    try:
        return str(Path(p).resolve().relative_to(repo_root().resolve()))
    except ValueError:
        return str(p)


# ------------------------------------------------------------------------------------------------ workloads

def load_workload(d, wfile):
    p = (d / wfile)
    w = json.loads(p.read_text())
    if w.get("schema") != WORKLOAD_SCHEMA:
        raise TrialError(f"{wfile}: schema must be {WORKLOAD_SCHEMA}")
    init = w.get("initial")
    fixture = None
    if isinstance(init, dict) and "situation" in init:     # a Lab fixture reused by reference
        sp = (p.parent / init["situation"]).resolve()
        rel = init.get("relation", "G")
        init_val = json.loads(sp.read_text())["relations"][rel]["rows"]
        fixture = {"path": _rel(sp), "relation": rel, "sha256": sha(sp)}
        w = dict(w, initial=init_val)
    return w, fixture


def _mod(path):
    import importlib.util
    spec = importlib.util.spec_from_file_location(f"trial_{Path(path).stem}_{abs(hash(str(path)))}", path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def reference_run(d, t, demand, w):
    """The reference's outcome at every checkpoint, and whether the workload is lawful for the demand."""
    ref = _mod(d / t["reference"]["file"])
    st = ref.make(w["initial"], w.get("limits") or {})
    pre = demand.get("precondition")
    cps = [ref.observe(st, demand["query"])]
    lawful = True
    why = None
    for i, op in enumerate(w.get("ops") or []):
        if lawful and pre and not ref.lawful(pre, st, list(op)):
            lawful, why = False, f"operation {i + 1} {op} violates the precondition {pre!r} (the first that does)"
        st = ref.apply(st, list(op))
        cps.append(ref.observe(st, demand["query"]))
    return cps, lawful, why


def _check(d, demand):
    if not demand.get("check"):
        return None, None
    f, fn = demand["check"].split(":")
    return getattr(_mod(d / f), fn), sha(d / f)


# ------------------------------------------------------------------------------------------------ running

def versions_of(t, alt=None, include_retired=False):
    out = []
    for a, ad in t["alternatives"].items():
        if alt and a != alt.split("@")[0]:
            continue
        for v, vd in (ad.get("versions") or {}).items():
            if alt and "@" in alt and v != alt.split("@")[1]:
                continue
            retired = ad.get("status") == "retired" or vd.get("status") == "retired"
            if retired and not include_retired and not (alt and "@" in alt):
                continue
            out.append((a, v, vd))
    if alt and not out:
        raise TrialError(f"no alternative {alt!r}")
    return out


def demand_chain(t, name):
    """A demand and every demand it `extends`, in order: a demand defined relative to another depends on its text."""
    out, seen = [], set()
    while name and name not in seen:
        if name not in t["demands"]:
            raise TrialError(f"unknown demand {name!r}")
        seen.add(name)
        out.append({name: t["demands"][name]})
        name = t["demands"][name].get("extends")
    return out


JUDGING = [Path(__file__).resolve().parent / f for f in ("outcomes.py", "trial.py", "trial_driver.py",
                                                         "sql/core.py")]


def keys_for(d, t, a, v, vd, wfile, fixture, limits=None, timeout=60):
    """Everything a verdict depends on.  `support` covers every .py at the trial's top level (the reference, the
    check and what they load); `judging` covers the Lab code that runs and judges (runner, driver, outcomes, the
    SQL authorizer); `limits` and `timeout` are the effective ones."""
    w, _ = load_workload(d, wfile)
    eff = dict(w.get("limits") or {}, **(limits or {}))
    k = {"demand": digest(demand_chain(t, vd["demand"])), "alternative": sha(d / vd["file"]),
         "reference": sha(d / t["reference"]["file"]), "workload": sha(d / wfile),
         "support": digest({p.name: sha(p) for p in sorted(d.glob("*.py"))}),
         "judging": digest([sha(p) for p in JUDGING]),
         "limits": digest(eff), "timeout": timeout}
    if fixture:
        k["fixture"] = fixture["sha256"]
    return k


def run_one(d, t, a, v, vd, wfile, timeout=60, limits=None, save_run=True):
    demand = t["demands"][vd["demand"]]
    w, fixture = load_workload(d, wfile)
    if limits is not None and not isinstance(limits, dict):
        raise TrialError("limits must be a JSON object")
    keys = keys_for(d, t, a, v, vd, wfile, fixture, limits, timeout)
    if limits:
        w = dict(w, limits=dict(w.get("limits") or {}, **limits))
    ref_cps, lawful, why_not = reference_run(d, t, demand, w)
    rec = {"schema": RUN_SCHEMA, "capability": t["capability"], "alternative": a, "version": v,
           "demand": vd["demand"], "demand_text": demand_chain(t, vd["demand"]), "workload": wfile,
           "fixture": fixture, "keys": keys, "git_head": _git_head(d),
           "files": {"alternative": vd["file"], "reference": t["reference"]["file"]},
           "environment": {"lab": LAB_ID, "python": platform.python_version(), "sqlite": sqlite3.sqlite_version},
           "access": ACCESS, "limits": w.get("limits") or {}, "timeout_s": timeout,
           "started": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    if not lawful:
        rec.update(applicable=False, why=why_not, verdict="not_applicable", checkpoints=[])
        return _store(d, rec, save_run)
    req = {"initial": w["initial"], "limits": w.get("limits") or {}, "ops": w.get("ops") or [],
           "query": demand["query"]}
    t0 = time.monotonic()
    before = _children_rss()
    try:
        p = subprocess.run([sys.executable, "-I", "-B", str(DRIVER), str((d / vd["file"]).resolve())],
                           input=json.dumps(req), capture_output=True, text=True, timeout=timeout)
        reply = json.loads(p.stdout) if p.stdout.strip() else {"checkpoints": [], "error": p.stderr[-2000:]}
        if not isinstance(reply, dict) or not isinstance(reply.get("checkpoints", []), list):
            reply = {"checkpoints": [], "error": "the driver's reply is not an object with a checkpoints list"}
    except subprocess.TimeoutExpired:
        reply = {"checkpoints": [], "timeout": True}
    except ValueError:
        reply = {"checkpoints": [], "error": "unreadable reply: " + p.stdout[-500:]}
    wall = time.monotonic() - t0
    got = [g if isinstance(g, dict) else {"kind": "error", "why": f"not an outcome object: {g!r}"[:300]}
           for g in reply.get("checkpoints") or []]
    for i in range(len(got), len(ref_cps)):        # checkpoints the alternative never reached
        got.append({"kind": "stopped", "reason": "timeout", "after_s": round(wall, 3)} if reply.get("timeout")
                   else {"kind": "error", "why": reply.get("error") or "no outcome"})
    check, _ = _check(d, demand)
    cps = []
    ops = w.get("ops") or []
    for i, (r, g) in enumerate(zip(ref_cps, got)):
        j = outcomes.judge(demand.get("success"), g, r, check, {"initial": w["initial"], "ops": ops[:i]})
        cps.append({"at": "initial" if i == 0 else f"op{i}", "op": None if i == 0 else ops[i - 1],
                    "reference": r, "got": g, **j})
    verdicts = [c["verdict"] for c in cps]
    overall = ("fail" if "fail" in verdicts else "error" if "error" in verdicts
               else "inconclusive" if "inconclusive" in verdicts
               else "not_comparable" if "not_comparable" in verdicts else "pass")
    first = next((c for c in cps if c["verdict"] in ("fail", "error")), None)
    rec.update(applicable=True, verdict=overall, checkpoints=cps,
               first_divergence=None if not first else {
                   "checkpoint": first["at"], "index": cps.index(first),
                   "ops_prefix": ops[:cps.index(first)], "reference": first["reference"], "got": first["got"],
                   "why": first["why"]},
               error=reply.get("error"), traceback=reply.get("traceback"),
               costs={"observed": True, "wall_s": round(wall, 4), "children_max_rss_kb": max(_children_rss(), before),
                      "state_sizes": reply.get("sizes"),
                      "note": "observed on this machine for this workload; not a bound"})
    return _store(d, rec, save_run)


def _git_head(d):
    try:
        p = subprocess.run(["git", "-C", str(d), "rev-parse", "HEAD"], capture_output=True, text=True, timeout=10)
        dirty = subprocess.run(["git", "-C", str(d), "status", "--porcelain", "--", "."], capture_output=True,
                               text=True, timeout=10).stdout.strip()
        return {"commit": p.stdout.strip() or None, "trial_dir_uncommitted": bool(dirty)}
    except Exception:
        return None


def _children_rss():
    try:
        import resource
        return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    except Exception:
        return None


def _store(d, rec, save_run):
    if save_run:
        (d / "runs").mkdir(exist_ok=True)
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        name = f"{stamp}__{rec['alternative']}@{rec['version']}__{Path(rec['workload']).stem}.json"
        p = d / "runs" / name
        p.write_text(json.dumps(rec, indent=1) + "\n")
        rec["saved"] = _rel(p)
    return rec


def workloads_of(t, which=None):
    ws = list(t.get("workloads") or []) + list(t.get("regressions") or [])
    if which:
        sel = [w for w in ws if w == which or Path(w).stem == which]
        if not sel:
            raise TrialError(f"no workload {which!r}; the trial has {', '.join(Path(w).stem for w in ws)}")
        return sel
    return ws


def run(cap, alt=None, workload=None, timeout=60, limits=None, save_run=True):
    d, t = load(cap)
    out = []
    for a, v, vd in versions_of(t, alt):
        for wf in workloads_of(t, workload):
            r = run_one(d, t, a, v, vd, wf, timeout, limits, save_run)
            out.append({"alternative": f"{a}@{v}", "demand": vd["demand"], "workload": Path(wf).stem,
                        "verdict": r["verdict"], "first_divergence": r.get("first_divergence"),
                        "why": r.get("why"), "run": r.get("saved"),
                        "wall_s": (r.get("costs") or {}).get("wall_s")})
    return {"capability": t["capability"], "runs": out}


# ------------------------------------------------------------------------------------------------ status

def runs_of(d):
    out = []
    for p in sorted((d / "runs").glob("*.json")) if (d / "runs").is_dir() else []:
        try:
            out.append((p, json.loads(p.read_text())))
        except ValueError:
            pass
    return out


def status(cap):
    """For every version x workload: the verdict of the latest run whose keys match the CURRENT files and demand.
    A run against older text is reported as stale, with the keys that changed; it never counts as current."""
    d, t = load(cap)
    runs = runs_of(d)
    rows = []
    for a, v, vd in versions_of(t, include_retired=True):
        ad = t["alternatives"][a]
        retired = ad.get("status") == "retired" or vd.get("status") == "retired"
        for wf in workloads_of(t):
            w, fixture = load_workload(d, wf)
            cur = keys_for(d, t, a, v, vd, wf, fixture)          # the workload's own limits, default timeout
            mine = [r for _, r in runs if r.get("alternative") == a and r.get("version") == v
                    and r.get("workload") == wf]
            match = [r for r in mine if r.get("keys") == cur]
            row = {"alternative": f"{a}@{v}", "demand": vd["demand"], "workload": Path(wf).stem,
                   "retired": retired}
            if match:
                row.update(verdict=match[-1]["verdict"], run=match[-1].get("started"))
            elif mine:
                changed = sorted(k for k in set(cur) | set(mine[-1].get("keys") or {})
                                 if cur.get(k) != (mine[-1].get("keys") or {}).get(k))
                row.update(verdict="stale", was=mine[-1]["verdict"], changed=changed)
            else:
                row.update(verdict="unrun")
            rows.append(row)
    return {"capability": t["capability"], "path": _rel(d), "status": rows, "grounds": grounds(cap)["grounds"]}


def show(cap):
    """Everything a successor needs, from durable sources: the manifest, each alternative's lineage and status,
    the evidence (runs, witnesses, regressions, grounds) and the limits, costs and rebuild notes."""
    d, t = load(cap)
    readme = (d / "README.md").read_text() if (d / "README.md").is_file() else None
    st = status(cap)
    wit = sorted(_rel(p) for p in (d / "witnesses").glob("*.json")) if (d / "witnesses").is_dir() else []
    return {"capability": t["capability"], "title": t.get("title"), "path": _rel(d), "readme": readme,
            "demands": t["demands"], "reference": t["reference"],
            "alternatives": {a: {"status": ad.get("status", "active"), "reason": ad.get("reason"),
                                 "active_versions": [v for v, vd in ad["versions"].items()
                                                     if ad.get("status", "active") == "active"
                                                     and vd.get("status", "active") == "active"],
                                 "kind": ad.get("kind"),
                                 "versions": {v: {k: vd.get(k) for k in ("file", "demand", "note", "inherits",
                                                                         "changed", "status", "reason") if vd.get(k)}
                                              for v, vd in ad["versions"].items()}}
                             for a, ad in t["alternatives"].items()},
            "workloads": t.get("workloads"), "regressions": t.get("regressions"), "witnesses": wit,
            "runs": len(runs_of(d)), "status": st["status"], "grounds": st["grounds"],
            "tradeoffs": t.get("tradeoffs"), "limits": t.get("limits"), "costs": t.get("costs"),
            "rebuild": t.get("rebuild")}


def search(term):
    term = term.lower()
    hits = []
    for root in roots():
        for f in root.glob("*/**/*.json"):
            if "runs" in f.parts:
                continue
            txt = f.read_text(errors="replace")
            if term in txt.lower():
                hits.append(_rel(f))
        for f in root.glob("*/README.md"):
            if term in f.read_text(errors="replace").lower():
                hits.append(_rel(f))
    for root in roots():                       # runs: match on the file name (alternative, version, workload)
        for f in root.glob("*/runs/*.json"):
            if term in f.name.lower():
                hits.append(_rel(f))
    return {"term": term, "hits": sorted(set(hits))}


# ------------------------------------------------------------------------------------------------ lineage

def branch(cap, src, as_name=None, note=None, demand=None):
    d, t = load(cap)
    if "@" not in src:
        raise TrialError("branch names a version: ALT@V")
    a, v = src.split("@")
    vd = t["alternatives"].get(a, {}).get("versions", {}).get(v)
    if not vd:
        raise TrialError(f"no {src}")
    na = as_name or a
    if demand and demand not in t["demands"]:
        raise TrialError(f"unknown demand {demand!r}")
    ad = t["alternatives"].setdefault(na, {"status": "active", "versions": {}})
    nv = str(max([int(x) for x in ad["versions"]] or [0]) + 1)
    src_file = d / vd["file"]
    suffix = "".join(src_file.suffixes)
    dst = Path("alternatives") / na / f"v{nv}{suffix}"
    (d / dst).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src_file, d / dst)
    ad["versions"][nv] = {"file": str(dst), "demand": demand or vd["demand"], "inherits": src,
                          "changed": {k: "state what changed, or 'unchanged'" for k in
                                      ("evidence", "demand", "access", "representation", "procedure", "resources")},
                          "note": note or f"branched from {src}; edit {dst}, then `trial run {t['capability']} "
                                          f"--alt {na}@{nv}`"}
    save(d, t)
    return {"created": f"{na}@{nv}", "file": _rel(d / dst), "inherits": src, "demand": ad["versions"][nv]["demand"],
            "note": "the new version has no verdict until it is run; its parent's runs stay with the parent"}


def retire(cap, target, reason, by=None):
    if not reason:
        raise TrialError("retiring needs a reason")
    d, t = load(cap)
    a, _, v = target.partition("@")
    ad = t["alternatives"].get(a)
    if not ad:
        raise TrialError(f"no alternative {a!r}")
    entry = {"status": "retired", "reason": reason, "by": by,
             "at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
    if v:
        if v not in ad["versions"]:
            raise TrialError(f"no {target}")
        ad["versions"][v].update(entry)
    else:
        ad.update(entry)
    save(d, t)
    return {"retired": target, "reason": reason, "note": "files and runs are kept; `trial run --alt "
                                                         f"{target if v else a + '@V'}` still replays it"}


def replay(run_path):
    """Re-run a saved run from its own record and say whether the outcomes are the same.  The run's files must
    still have the recorded digests (old versions are separate files, so they do)."""
    p = Path(run_path)
    r = json.loads(p.read_text())
    if r.get("schema") != RUN_SCHEMA:
        raise TrialError(f"{run_path}: not a trial run")
    d = p.resolve().parent.parent
    t = json.loads((d / "TRIAL.json").read_text())
    vd = t["alternatives"][r["alternative"]]["versions"][r["version"]]
    w, fixture = load_workload(d, r["workload"])
    w0, _ = load_workload(d, r["workload"])
    over = {k: v for k, v in (r.get("limits") or {}).items() if (w0.get("limits") or {}).get(k) != v}
    cur = keys_for(d, t, r["alternative"], r["version"], vd, r["workload"], fixture, over or None,
                   r.get("timeout_s", 60))
    changed = sorted(k for k in set(cur) | set(r["keys"]) if cur.get(k) != r["keys"].get(k))
    if set(changed) - {"judging"}:
        return {"replayed": False, "why": f"recorded inputs changed since the run: {changed}; the old run stands "
                                         "as evidence about the old files. To rerun it, check out its commit "
                                         "(`git_head`) in a workspace (workspace_create base=<commit>) and replay "
                                         "there",
                "changed": changed, "git_head": r.get("git_head"),
                "demand_then": r.get("demand_text"), "demand_now": demand_chain(t, vd["demand"])}, 1
    again = run_one(d, t, r["alternative"], r["version"], vd, r["workload"], r.get("timeout_s", 60),
                    over or None, save_run=False)
    same = [outcomes.canon(c["got"]) for c in again.get("checkpoints", [])] == \
           [outcomes.canon(c["got"]) for c in r.get("checkpoints", [])]
    env_now = again.get("environment") or {}
    env_diff = {k: [(r.get("environment") or {}).get(k), env_now.get(k)] for k in env_now
                if (r.get("environment") or {}).get(k) != env_now.get(k)}
    return {"replayed": True, "same_outcomes": same, "verdict_then": r["verdict"], "verdict_now": again["verdict"],
            "changed_keys": changed, "environment_differs": env_diff,
            "note": "environment differences (Python, SQLite, Lab) are reported, not part of the keys"
            if env_diff else None}, 0 if same else 1


# ------------------------------------------------------------------------------------------------ witnesses

def witness(run_path, minimize=True, out=None, timeout=30):
    """Turn a failing run into a minimal standalone witness: the smallest initial state and operation prefix (by
    greedy removal) on which the alternative still diverges from the reference, with both outcomes and the
    disputed promise (the demand's text)."""
    p = Path(run_path)
    r = json.loads(p.read_text())
    if not r.get("first_divergence"):
        raise TrialError("this run has no divergence")
    d = p.resolve().parent.parent
    t = json.loads((d / "TRIAL.json").read_text())
    vd = t["alternatives"][r["alternative"]]["versions"][r["version"]]
    w, _ = load_workload(d, r["workload"])
    init = w["initial"]
    ops = list(r["first_divergence"]["ops_prefix"])
    want_verdict = next((c["verdict"] for c in r["checkpoints"] if c["at"] == r["first_divergence"]["checkpoint"]),
                        "fail")
    tmp = d / "witnesses" / ".probe.json"
    tmp.parent.mkdir(exist_ok=True)

    def diverges(i_, o_):
        tmp.write_text(json.dumps({"schema": WORKLOAD_SCHEMA, "initial": i_, "ops": o_,
                                   "limits": w.get("limits") or {}}))
        rr = run_one(d, t, r["alternative"], r["version"], vd, str(tmp.relative_to(d)), timeout, save_run=False)
        fd = rr.get("first_divergence") or {}
        same = next((c["verdict"] for c in rr.get("checkpoints") or [] if c["at"] == fd.get("checkpoint")), None)
        return same == want_verdict, rr                 # the same kind of divergence, not any failure
    try:
        ok, last = diverges(init, ops)
        if not ok:
            raise TrialError("the divergence does not reproduce")
        if minimize:
            changed = True
            while changed:
                changed = False
                for k in range(len(ops)):
                    o2 = ops[:k] + ops[k + 1:]
                    hit, rr = diverges(init, o2)
                    if hit:
                        ops, last, changed = o2, rr, True
                        break
                if changed:
                    continue
                for k in range(len(init) if isinstance(init, list) else 0):   # only list initials shrink
                    i2 = init[:k] + init[k + 1:]
                    hit, rr = diverges(i2, ops)
                    if hit:
                        init, last, changed = i2, rr, True
                        break
    finally:
        tmp.unlink(missing_ok=True)
    demand = t["demands"][vd["demand"]]
    wit = {"schema": WITNESS_SCHEMA, "capability": t["capability"], "alternative": f"{r['alternative']}@{r['version']}",
           "from_run": _rel(p), "demand": vd["demand"],
           "disputed_promise": {k: demand.get(k) for k in ("statement", "lawful_inputs", "reads", "continuations",
                                                           "success")},
           "workload": {"schema": WORKLOAD_SCHEMA, "initial": init, "ops": ops, "limits": w.get("limits") or {},
                        "note": f"minimal witness against {r['alternative']}@{r['version']}"},
           "divergence": last["first_divergence"], "minimized": minimize}
    name = out or (d / "witnesses" / f"{r['alternative']}@{r['version']}__{Path(r['workload']).stem}.json")
    Path(name).write_text(json.dumps(wit, indent=1) + "\n")
    return dict(wit, saved=_rel(name))


def regress(cap, witness_path, name=None):
    """Bring a witness back as a regression workload of the trial: every version is then run on it."""
    d, t = load(cap)
    wit = json.loads(Path(witness_path).read_text())
    if wit.get("schema") != WITNESS_SCHEMA:
        raise TrialError("not a trial witness")
    nm = safe_name(name or Path(witness_path).stem.replace("@", "-v"))
    dst = Path("regressions") / f"{nm}.json"
    (d / dst).parent.mkdir(exist_ok=True)
    (d / dst).write_text(json.dumps(dict(wit["workload"], origin={"witness": _rel(Path(witness_path)),
                                                                   "alternative": wit["alternative"]}),
                                    indent=1) + "\n")
    if str(dst) not in (t.get("regressions") or []):
        t.setdefault("regressions", []).append(str(dst))
    save(d, t)
    return {"regression": str(dst), "note": "`trial run` now includes it for every active version"}


# ------------------------------------------------------------------------------------------------ grounds

def _build_id():
    try:
        from . import foundation
        f = foundation.current()
        return f"{f['id']}+lean{f.get('lean_version')} (build key {str(f.get('build_key'))[:16]})"
    except BaseException:
        return None


def grounds(cap, check=False, accept=None, by=None):
    """Each ground's recorded digest and build against the current ones.  A changed ground does not delete or
    rewrite anything: the old record moves to its history, and the alternatives it supported are listed for
    review.  --check runs Lean on it (cascadelab lean) and keeps the receipt under grounds/receipts/."""
    d, t = load(cap)
    build = _build_id()
    out = []
    for g in t.get("grounds") or []:
        f = d / g["file"]
        cur = {"sha256": sha(f) if f.is_file() else None, "build": build}
        rec = g.get("recorded") or {}
        changed = [k for k in ("sha256", "build") if rec.get(k) != cur[k]]
        row = {"id": g["id"], "file": g["file"], "declarations": g.get("declarations"),
               "assumptions": g.get("assumptions"), "supports": g.get("supports"),
               "state": "current" if not changed else "changed", "changed": changed,
               "recorded": rec, "now": cur}
        if changed:
            row["review"] = {"affected": g.get("supports"),
                             "note": "the supported versions' grounds changed; their earlier evidence stays as "
                                     "recorded, and nothing they claim from this ground is current until "
                                     "the ground is re-checked and accepted"}
        if check:
            from .lean import client
            res = client.run_lean(str(f), timeout=900, verify=True)
            rc = {k: res.get(k) for k in ("exec_class", "exit", "errors", "axioms", "axiom_status", "wall_s", "lab")}
            rc.update(file=g["file"], sha256=cur["sha256"], build=build,
                      at=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
            (d / "grounds" / "receipts").mkdir(parents=True, exist_ok=True)
            rp = d / "grounds" / "receipts" / f"{g['id']}-{cur['sha256'][:12]}.json"
            rp.write_text(json.dumps(rc, indent=1) + "\n")
            row["check"] = dict(rc, receipt=_rel(rp))
        if accept == g["id"]:
            if not check:
                raise TrialError("accepting a ground needs --check in the same call")
            st = row["check"].get("axiom_status") or {}
            unproved = [x for x in g.get("declarations") or [] if st.get(x) != "kernel_checked"]
            if row["check"]["exec_class"] != "ok" or unproved:
                raise TrialError(f"{g['id']}: the Lean check did not pass (not kernel-checked without sorry: "
                                 f"{unproved or row['check']['exec_class']}); not accepted")
            g.setdefault("history", []).append(dict(rec, superseded_by=by,
                                                    at=datetime.datetime.now(datetime.timezone.utc)
                                                    .strftime("%Y-%m-%dT%H:%M:%SZ")))
            g["recorded"] = cur
            row.update(state="current", accepted_by=by)
        out.append(row)
    if accept:
        save(d, t)
    return {"capability": t["capability"], "grounds": out}


# ------------------------------------------------------------------------------------------------ scaffold

def new(name, where=None):
    root = Path(where) if where else repo_root() / "Research" / "Trials"
    d = root / safe_name(name)
    if d.exists():
        raise TrialError(f"{d} exists")
    (d / "alternatives" / "first").mkdir(parents=True)
    (d / "workloads").mkdir()
    (d / "reference.py").write_text(
        '"""Reference: explicit, obviously correct finite semantics.  Same interface as a python alternative."""\n\n'
        "def make(initial, limits):\n    return initial\n\n\ndef apply(state, op):\n    return state\n\n\n"
        'def observe(state, query):\n    return {"kind": "determination", "value": state}\n')
    shutil.copyfile(d / "reference.py", d / "alternatives" / "first" / "v1.py")
    (d / "workloads" / "w1.json").write_text(json.dumps({"schema": WORKLOAD_SCHEMA, "initial": [], "ops": []}) + "\n")
    save(d, {"schema": SCHEMA, "capability": name, "title": "",
             "demands": {"main": {"statement": "", "lawful_inputs": "", "reads": "", "operations": [],
                                  "continuations": "", "query": "q", "success": {"by": "equal"}}},
             "reference": {"file": "reference.py", "note": ""},
             "alternatives": {"first": {"status": "active", "versions": {"1": {"file": "alternatives/first/v1.py",
                                                                               "demand": "main"}}}},
             "workloads": ["workloads/w1.json"], "regressions": [], "grounds": [],
             "limits": "", "costs": "", "rebuild": ""})
    return {"created": _rel(d), "next": f"edit {_rel(d)}/TRIAL.json, reference.py and alternatives/, then "
                                        f"`cascadelab trial run {name}`"}
