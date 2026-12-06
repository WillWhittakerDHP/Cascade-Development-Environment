"""Self-test receipts and execution freshness (CascadeLab 1.4.0, commission CE-02 step 2).

A **receipt** is what one `cascadelab selftest --lean --receipt` run established: the Lab version, the exact build it
ran on, the Lean/Mathlib/Python and dependency versions, and for each instrument one of the release-rule outcomes
(pass · skip · fail) with the **tested digest** of the source that was tested. The fourth outcome, an Owner
exception, is never produced by a test run: it is a ruling recorded with a release (MIGRATION_RUNBOOK.md, rule 1).

The tested digest covers an instrument's own files (its index `files`), every Lab module they import (directly or
transitively, including imports inside functions), and the shared entry code every instrument runs through
(`bin/cascadelab`, `cascadelab/__init__.py`, `cascadelab/cli.py`, whose lazy per-command imports are not followed).
It is taken from the bytes on disk, which are the bytes MANIFEST.sha256 lists whenever `verify-lab` passes; a
receipt records whether it did. So a change to shared code changes the digest of every instrument that imports it.

**Freshness** is derived from receipts only, never from the index (whose `versions` line describes the selected
foundation, not what was tested). For the source actually in use, on the active ordinary build:

  current       the latest receipt for this exact digest on the active build passed
  incompatible  the latest receipt for this exact digest on the active build failed
  unchecked     no receipt for this exact digest on the active build (or only skips there)
  historical    a passing receipt for this digest on an earlier build, and the entry declares a foundation `pin`
                that build's foundation satisfies

Receipts live in Git under `CascadeLab/receipts/<build>/`, attached to the Lab pull request that made them and
kept by release sweeps. No service, database or watcher is involved.
"""
import ast
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from pathlib import Path

from . import LAB_ID, VERSION, foundation
from .env import LAB_ROOT, sha256_file

SCHEMA = "CASCADELAB-RECEIPT-1"
SHARED_ENTRY = ("bin/cascadelab", "cascadelab/__init__.py", "cascadelab/cli.py")
INAPPLICABLE = "INAPPLICABLE: "
RECEIPTS = LAB_ROOT / "receipts"
STATES = ("current", "unchecked", "incompatible", "historical")


# ----------------------------------------------------------------------------------------------- tested digest

def _module_file(parts, root):
    """cascadelab.a.b → its file (module .py or package __init__.py), or None."""
    p = root.joinpath(*parts)
    if p.with_suffix(".py").is_file():
        return p.with_suffix(".py")
    if (p / "__init__.py").is_file():
        return p / "__init__.py"
    return None


def _imports(path, root):
    """Lab files a Lab module imports (relative or absolute `cascadelab` imports, anywhere in the module)."""
    rel = path.relative_to(root).with_suffix("").parts          # ('cascadelab', 'book1', 'oracle')
    pkg = rel[:-1] if path.name != "__init__.py" else rel[:-1]
    out = set()
    for node in ast.walk(ast.parse(path.read_text(), str(path))):
        targets = []
        if isinstance(node, ast.ImportFrom):
            if node.level:
                base = list(pkg[: len(pkg) - (node.level - 1)]) if node.level > 1 else list(pkg)
            elif node.module and node.module.split(".")[0] == "cascadelab":
                base = []
            else:
                continue
            mod = base + (node.module.split(".") if node.module else [])
            targets.append(mod)
            targets += [mod + [a.name] for a in node.names]
        elif isinstance(node, ast.Import):
            targets += [a.name.split(".") for a in node.names if a.name.split(".")[0] == "cascadelab"]
        for t in targets:
            for i in range(1, len(t) + 1):                      # each package on the way is imported too
                f = _module_file(t[:i], root)
                if f is not None:
                    out.add(f)
    return out


def closure(files, root=LAB_ROOT):
    """Own files plus every Lab module they import, transitively; cli.py's lazy imports are not followed."""
    root = Path(root)
    seen, todo = set(), [root / f for f in files] + [root / f for f in SHARED_ENTRY]
    while todo:
        p = todo.pop()
        if p in seen or not p.is_file():
            continue
        seen.add(p)
        if p.suffix == ".py" and p.relative_to(root).as_posix() != "cascadelab/cli.py":
            todo += [q for q in _imports(p, root) if q not in seen]
    return sorted(q.relative_to(root).as_posix() for q in seen)


def tested_digest(entry, root=LAB_ROOT):
    files = closure(entry.get("files", []), root)
    missing = [f for f in entry.get("files", []) if not (Path(root) / f).is_file()]
    lines = [f"{sha256_file(Path(root) / f)}  {f}" for f in files]
    return {"digest": hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest(), "files": files,
            "missing": missing}


# ----------------------------------------------------------------------------------------------- build identity

def build_identity():
    """The exact build this run used.  In a server job, $CASCADE_BUILD_ID (registered name + server hash);
    elsewhere the registered build whose release has this foundation as source and whose toolchain is the Lean in use;
    a foundation with no registered build (original N) gets `<id>+lean<ver>`, marked unregistered."""
    from .env import expected_lean
    c, e = foundation.current(), expected_lean()
    exact = os.environ.get("CASCADE_BUILD_ID") or None
    reg, where = None, "server job" if exact else "local runtime"
    try:
        v = foundation.resolver().load(foundation.repo()) if foundation.resolver() else None
    except Exception:
        v = None
    if v:
        builds = v["cascade"]["builds"]
        if exact:
            reg = exact if exact in builds else exact.rsplit("-", 1)[0]
            reg = reg if reg in builds else None
        else:
            for rel, r in v["cascade"]["releases"].items():
                if r.get("source") != c["id"]:
                    continue
                for b in r.get("builds", []):
                    t = v.get("toolchains", {}).get(builds.get(b, {}).get("toolchain"), {})
                    if t.get("elan", "").endswith(":v" + e["version"]):
                        reg = b
    return {"registered": reg or f"{c['id']}+lean{e['version']}", "is_registered": bool(reg), "exact": exact,
            "where": where, "foundation": c["id"], "archive_sha256": c["archive_sha256"],
            "build_key": c.get("build_key")}


def _git_head(repo):
    g = Path(repo) / ".git"
    try:
        if g.is_file():                                         # a worktree: "gitdir: PATH"
            g = Path(g.read_text().split(":", 1)[1].strip())
        head = (g / "HEAD").read_text().strip()
        if not head.startswith("ref:"):
            return head
        ref = head.split(None, 1)[1]
        if (g / ref).is_file():
            return (g / ref).read_text().strip()
        packed = g / "packed-refs"
        for line in packed.read_text().splitlines() if packed.is_file() else []:
            if line.endswith(" " + ref):
                return line.split()[0]
    except Exception:
        pass
    return None


def environment():
    from . import env
    e = env.expected_lean()
    lean = env.lean_version()
    dep = {"python": platform.python_version()}
    kit = foundation.repo() / "CascadeRuntime" / "runtime" / "cascade_runtime.py"
    if kit.is_file():
        for line in kit.read_text().splitlines():
            if line.startswith("KIT_VERSION"):
                dep["cascade_runtime_kit"] = line.split("=", 1)[1].strip().strip('"')
    try:
        dep["checkout_commit"] = subprocess.run(["git", "-C", str(foundation.repo()), "rev-parse", "HEAD"],
                                                capture_output=True, text=True, timeout=30).stdout.strip() or None
    except Exception:
        dep["checkout_commit"] = None
    if not dep["checkout_commit"]:                              # no git in the sandbox: read the ref directly
        dep["checkout_commit"] = _git_head(foundation.repo())
    lab_ok = env.verify_lab()
    try:
        from .bank import workflow as _W
        companion = _W.companion_present()
    except Exception:
        companion = None
    return {"protected_inputs": {"bank_companion_present": companion},
            "lean": {"reported": lean, "expected_version": e["version"], "expected_commit": e["commit"],
                     "from": e["from"]},
            "mathlib": e["mathlib"], "dependencies": dep,
            "lab_manifest": {"ok": lab_ok.get("ok"), "changed": lab_ok.get("changed", [])[:50],
                             "unlisted": lab_ok.get("unlisted", [])[:50]}}


# ----------------------------------------------------------------------------------------------- outcomes

# Owner ruling (CE-02 follow-up, 1): these tests may be recorded as Skip on copies that don't hold their protected
# input. The grounds are not inapplicability (the question applies everywhere) but that this venue doesn't hold the
# input, so they carry their own prefix, honoured only for the tests named here; any other test giving it fails.
# An instrument that owns one is `current` only when a receipt for its exact source shows the test PASSING where the
# protected input lives. Test id suffix → the protected input it needs.
PROTECTED_ABSENT = "PROTECTED INPUT ABSENT: "
PROTECTED_TESTS = {"CL03Ledger.test_real_bank_initial_state_unresolved_and_exploratory":
                   "the bank companion and prior-draw metadata (ledger/README.md)"}


def protected_tests_for(instrument_id, capabilities):
    tmap = test_map(capabilities)
    return [t for t in PROTECTED_TESTS if instrument_id in instruments_for(t, tmap)]


def classify_skip(reason, test_id=""):
    r = str(reason)
    if r.startswith(INAPPLICABLE):
        return "skip"
    if r.startswith(PROTECTED_ABSENT) and any(str(test_id).endswith(t) for t in PROTECTED_TESTS):
        return "skip"
    return "fail"


def combine(outcomes):
    """An instrument's outcome from its tests': any fail → fail; else any pass → pass; else skip (nothing ran)."""
    if "fail" in outcomes:
        return "fail"
    return "pass" if "pass" in outcomes else "skip"


def test_map(capabilities):
    """test id ('Class' or 'Class.method') → instrument ids."""
    m = {}
    for c in capabilities:
        for t in c.get("tests", []):
            m.setdefault(t, []).append(c["id"])
    return m


def instruments_for(test_id, tmap):
    """`Class.method` of a test → the instruments mapped to it or to its class; [] for shared tests."""
    cls, meth = test_id.split(".")[-2:]
    return tmap.get(f"{cls}.{meth}", []) + [i for i in tmap.get(cls, []) if i not in tmap.get(f"{cls}.{meth}", [])]


def build_receipt(records, capabilities, only=None, command=None, started=None, lean_tests=True):
    """records: [(test_id, instrument_or_None, outcome, detail)] from the run; returns the receipt dict."""
    tmap = test_map(capabilities)
    inst = {c["id"]: {"tests": []} for c in capabilities if only is None or c["id"] in only}
    shared = []
    for test_id, example_for, outcome, detail in records:
        row = {"test": test_id, "outcome": outcome, **({"detail": detail[:800]} if detail else {})}
        owners = [example_for] if example_for else instruments_for(test_id, tmap)
        owners = [o for o in owners if o in inst]
        if not owners and not example_for:
            shared.append(row)
        for o in owners:
            inst[o]["tests"].append(row)
    caps = {c["id"]: c for c in capabilities}
    for i, r in inst.items():
        d = tested_digest(caps[i])
        r.update({"outcome": combine([t["outcome"] for t in r["tests"]]), "tested_digest": d["digest"],
                  "digest_files": d["files"], **({"pin": caps[i]["pin"]} if caps[i].get("pin") else {})})
        if d["missing"]:
            r["outcome"] = "fail"
            r["missing_files"] = d["missing"]
    shared_outcome = combine([t["outcome"] for t in shared]) if shared else None
    overall = combine([r["outcome"] for r in inst.values()] + ([shared_outcome] if shared_outcome else []))
    return {"schema": SCHEMA, "lab": LAB_ID, "lab_version": VERSION, "created_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "started_at": started, "command": command, "lean_tests": lean_tests, "targeted": sorted(only) if only else None,
            "build": build_identity(), "environment": environment(), "overall": "fail" if overall == "fail" else "pass",
            "rule": "release rule 1: pass · skip (INAPPLICABLE grounds only) · fail (incl. unperformed, timeouts); "
                    "Owner exceptions are recorded with the release, never here",
            "instruments": inst, "shared_tests": {"outcome": shared_outcome, "tests": shared}}


def default_path(receipt):
    b = receipt["build"]["registered"].replace("/", "_")
    stamp = receipt["created_at"].replace(":", "").replace("-", "")
    scope = "full" if not receipt.get("targeted") else "-".join(receipt["targeted"])[:60]
    return RECEIPTS / b / f"{stamp}-{receipt['lab']}-{scope}.json"


def write(receipt, path=None):
    p = Path(path) if path else default_path(receipt)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(receipt, indent=1, ensure_ascii=False) + "\n")
    return p


# ----------------------------------------------------------------------------------------------- freshness

def load_receipts(dirs=None):
    out = []
    for d in dirs or [RECEIPTS]:
        d = Path(d)
        if d.is_file():
            files = [d]
        else:
            files = sorted(d.rglob("*.json")) if d.is_dir() else []
        for f in files:
            try:
                r = json.loads(f.read_text())
            except Exception:
                continue
            if r.get("schema") == SCHEMA:
                r["_path"] = str(f)
                out.append(r)
    return out


def active_build():
    v = foundation.resolver().load(foundation.repo())
    a = v["cascade"]["active_release"]
    return v["cascade"]["releases"][a]["ordinary_build"], v


def freshness(capabilities, names=None, receipt_dirs=None, contract=None):
    """Execution compatibility per instrument from receipts (and the contract state beside it, never merged)."""
    ordinary, v = active_build()
    recs = load_receipts(receipt_dirs)
    out = {}
    for c in capabilities:
        if names and c["id"] not in names:
            continue
        d = tested_digest(c)
        mine = [(r, r["instruments"][c["id"]]) for r in recs if c["id"] in r.get("instruments", {})
                and r["instruments"][c["id"]].get("tested_digest") == d["digest"]]
        mine.sort(key=lambda x: x[0]["created_at"])
        on_active = [(r, x) for r, x in mine if r["build"]["registered"] == ordinary and x["outcome"] in ("pass", "fail")]
        row = {"tested_digest": d["digest"]}
        if on_active:
            r, x = on_active[-1]
            row.update({"execution": "current" if x["outcome"] == "pass" else "incompatible",
                        "evidence": {"receipt": r["_path"], "created_at": r["created_at"], "outcome": x["outcome"],
                                     "build": r["build"]["exact"] or r["build"]["registered"]}})
            need = protected_tests_for(c["id"], capabilities) if row["execution"] == "current" else []
            for t in need:
                ok = [(rr, xx) for rr, xx in on_active
                      if any(tr["test"].endswith(t) and tr["outcome"] == "pass" for tr in xx.get("tests", []))]
                if ok:
                    row.setdefault("protected_evidence", {})[t] = {"receipt": ok[-1][0]["_path"],
                                                                   "created_at": ok[-1][0]["created_at"]}
                else:
                    row["execution"] = "unchecked"
                    row["why"] = (f"Owner ruling (CE-02, 1): {t} needs a passing receipt for this exact source from "
                                  f"where {PROTECTED_TESTS[t]} live; the receipts here ran on shared copies, which skip it")
        else:
            older = [(r, x) for r, x in mine if r["build"]["registered"] != ordinary]
            latest = {}
            for r, x in older:                                     # the latest receipt per earlier build wins
                latest[r["build"]["registered"]] = (r, x)
            hist = [(r, x) for r, x in latest.values() if x["outcome"] == "pass" and c.get("pin")
                    and r["build"]["foundation"] == c["pin"]]
            if hist:
                r, x = sorted(hist, key=lambda y: y[0]["created_at"])[-1]
                row.update({"execution": "historical", "pin": c["pin"],
                            "evidence": {"receipt": r["_path"], "created_at": r["created_at"], "outcome": "pass",
                                         "build": r["build"]["exact"] or r["build"]["registered"]}})
            else:
                row["execution"] = "unchecked"
                why = ("no receipt for this exact source on the active build" if not mine else
                       "receipts for this source exist only on other builds" + ("" if c.get("pin") else
                       " and the entry declares no foundation pin") if not [1 for r, x in mine if r["build"]["registered"] == ordinary]
                       else "on the active build this source was only skipped")
                row["why"] = why
        row["contract"] = (contract or {}).get(c["id"], {"state": "not reviewed",
                                                          "note": "no contract review recorded for this instrument"})
        if row["contract"].get("state") == "review needed":
            row["use"] = "use with an outstanding contract question (rule 4): " + json.dumps(row["contract"].get("question"))
        out[c["id"]] = row
    return {"active_build": ordinary, "receipts_read": len(recs),
            "meaning": "execution compatibility (from receipts) and mathematical contract (from contract review) are "
                       "independent; neither implies the other, and neither is the instrument's established trust",
            "instruments": out}
