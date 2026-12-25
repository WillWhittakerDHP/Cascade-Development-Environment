#!/usr/bin/env python3
"""Research elaboration inside a workspace sandbox (runs as the workspace user, no network).

    elab.py check   FILE...          fresh elaboration + admission audit of each entry point (and its local imports)
    elab.py build   FILE...          check, plus every workspace module that imports them (connected development)
    elab.py verify [--paranoid] FILE...
                                     check, plus a replay of every compiled module through Lean's kernel
                                     (leanchecker; with --paranoid also leanchecker-paranoid), independent of the
                                     elaborator; refuses any axiom outside propext, Classical.choice and
                                     Quot.sound (named); writes a receipt per entry point under RECEIPTS/verify/
                                     in the workspace checkout (lean_verify)
    elab.py snippet                  elaborate Lean read from stdin as a scratch module (imports allowed)
    elab.py controls                 the research runner's compiler controls against this foundation
    elab.py inspect                  run Lean read from stdin once (no admission audit): inspection probes and #eval;
                                     returns its diagnostics and any CASCADE_INSPECT:{json} payloads
    elab.py trace-pinned             compile gateway-supplied pinned experimental files (stdin JSON) and return the
                                     target module's DeclTrace records with statement trees (experimental index)
    elab.py env                      foundation identity as seen from inside the sandbox
    elab.py release-check [TARGET…]  release workspaces only: `lake build` of the checkout's Lean project (default
                                     targets, which include Cascade's Audit), offline against the shelf's packages;
                                     failed modules, the Audit's report, axioms

Elaboration semantics are the research runner's own (scripts/research-lean.py: compile_target, admission_audit,
compiler_control), loaded from the copy deployed with the server, so a server check means what a CI research
check means: fresh elaboration of exactly the listed modules against a cached foundation build.
"""
import hashlib, importlib.util, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path

WORK = Path(os.environ.get("CASCADE_WORK", "/work"))
FOUNDATION = Path(os.environ.get("CASCADE_FOUNDATION", "/lab/foundation"))
STATE = Path(os.environ.get("HOME", "/home/lab")) / ".cascade"
spec = importlib.util.spec_from_file_location("research_lean", Path(__file__).with_name("research_lean.py"))
rl = importlib.util.module_from_spec(spec); spec.loader.exec_module(rl)
# Lean 4.35 and later print "declaration uses `sorry`" (backticks); earlier releases used quotes. Counting only the
# quoted form read 0 on every 4.36 build receipt.
SORRY_RE = __import__("re").compile(r"declaration uses [`']sorry[`']")


def sorry_count(log: str) -> int:
    return len(SORRY_RE.findall(log))


def lean_env():
    STATE.mkdir(parents=True, exist_ok=True)
    key = STATE / f"lean_path-{os.environ.get('CASCADE_BUILD_ID', 'unknown')}.txt"
    if not key.exists():
        p = rl.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=FOUNDATION, env=dict(os.environ))
        key.write_text(os.pathsep.join(str((FOUNDATION / x).resolve()) if not Path(x).is_absolute() else x
                                       for x in p.stdout.strip().split(os.pathsep) if x))
    env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH"}
    env["LEAN_PATH"] = key.read_text()
    return env


SKIP_DIRS = {".lake", "lake-packages", "node_modules", "__pycache__"}


def available():
    """Every workspace .lean file a local import may name, wherever it stands (issue #280)."""
    out = set()
    for d, dirs, names in os.walk(WORK):
        dirs[:] = [x for x in dirs if not x.startswith(".") and x not in SKIP_DIRS]
        for n in names:
            if n.endswith(".lean"):
                out.add((Path(d) / n).relative_to(WORK).as_posix())
    return out


def norm(paths):
    res = []
    for p in paths:
        rel = Path(p.removeprefix("/work/")).as_posix()
        if rel.startswith("/") or ".." in Path(rel).parts or not rel.endswith(".lean") or not (WORK / rel).is_file():
            raise rl.Refused(f"not a workspace .lean file: {p}")
        res.append(rel)
    return res


def receipt_path(target):
    return WORK / "RECEIPTS" / "verify" / (target.removesuffix(".lean").replace("/", "__") + ".json")


# lean_verify's axiom rule: a verified proof may depend on these and nothing else.
# The admission audit's collectAxioms is transitive, so axioms reached through imported helpers (local or foundation)
# count. sorryAx was already refused by the audit; Lean.ofReduceBool / Lean.trustCompiler (native_decide) and any
# user-declared axiom are refused here. `check` and `build` only report axioms, as before.
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")


def enforce_axioms(report):
    """Refuse every entry point whose modules depend on an axiom outside ALLOWED_AXIOMS, naming each one. A refused
    entry point gets a `refused` row, so write_receipts removes any older passing receipt for it."""
    rejected = {}
    for m in report["modules"]:
        bad = set()
        for r in m["rows"]:
            axs = (r.get("axioms") or {}).get("axioms")
            if axs is None:
                continue
            forbidden = sorted(set(axs) - set(ALLOWED_AXIOMS))
            if forbidden:
                r["ok"] = False
                r["forbidden_axioms"] = forbidden
                bad.update(forbidden)
        if bad:
            names = sorted(bad)
            rejected[m["entry_point"]] = names
            m["rows"].append({"entry_point": m["entry_point"],
                              "refused": "lean_verify accepts only the axioms " + ", ".join(ALLOWED_AXIOMS)
                                         + "; this entry point depends on " + ", ".join(names)})
    report["axiom_policy"] = {"allowed": list(ALLOWED_AXIOMS), "rejected": rejected}
    if rejected:
        report["ok"] = False
    return report


def write_receipts(report, kernels):
    """One receipt per entry point: what was verified (file digests), against which build and Lean, with which
    kernels, and the result. Written only for entry points whose every module passed; a failed verify removes an
    older receipt for that entry point, so a receipt on disk always describes the files as they were verified."""
    lean = rl.run(["lean", "--version"], cwd=FOUNDATION, env=dict(os.environ)).stdout.strip()
    head = rl.run(["git", "-C", str(WORK), "rev-parse", "HEAD"], cwd=WORK, env=dict(os.environ), check=False).stdout.strip()
    written = []
    for m in report["modules"]:
        dest = receipt_path(m["entry_point"])
        ok = bool(m["rows"]) and all(r.get("ok") for r in m["rows"])
        if not ok:
            dest.unlink(missing_ok=True); continue
        rec = {"schema": "CASCADE-LEAN-VERIFY-1", "entry_point": m["entry_point"],
               "foundation_build": os.environ.get("CASCADE_BUILD_ID"), "lean": lean, "workspace_head": head or None,
               "kernels": list(kernels), "verified_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
               "meaning": "every module below was freshly elaborated, passed the research admission audit (no sorryAx), "
                          "depends on no axiom outside " + ", ".join(ALLOWED_AXIOMS) + " (its axioms listed), "
                          "and its declarations were replayed through the named kernels, "
                          "independently of the elaborator, against the cached foundation build. The foundation and "
                          "Mathlib themselves were not replayed here (see the build's lake_check and ops_native_check).",
               "modules": [{"path": r["path"], "module": r["module"], "sha256": r["sha256"],
                            "axioms": (r.get("axioms") or {}).get("axioms"),
                            "declarations": (r.get("axioms") or {}).get("declarations"),
                            "replay": {k: {"accepted": v["accepted"], "secs": v["secs"]}
                                       for k, v in (r.get("replay") or {}).items()}} for r in m["rows"]]}
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(json.dumps(rec, indent=1) + "\n")
        written.append(dest.relative_to(WORK).as_posix())
    return written


CORPUS = Path(os.environ.get("CASCADE_CORPUS", "/lab/corpus"))            # the corpus editions, read-only (cascade-job)
LEADS_SECS = 60                          # for all the entry points of one check together


def leads(edition, stage, modules, target, deadline):
    """What the served corpus already holds of the modules just accepted, read from their compiled form. A courtesy
    beside the check: it changes no verdict, and when it cannot answer it says why."""
    d = CORPUS / "editions" / edition
    try:
        tool = CORPUS / "tool" / (d / "reader/TOOL").read_text().strip() / "dump"
    except OSError:
        return {"unavailable": "the served corpus edition has no reader"}
    left = deadline - time.time()
    if left < 5:
        return {"unavailable": "not looked up: this check had many files"}
    tmp = tempfile.mkdtemp(prefix="leads-", dir="/tmp")
    try:
        p = subprocess.run([sys.executable, "-I", "-B", str(d / "reader/CascadeMemory/consolidation/existing.py"),
                            "--index", str(d / "index"), "compiled", str(stage), "--tool", str(tool), "--entry", Path(target).stem,
                            *[x for m, path in modules.items() for x in ("--module", f"{m}={path}")]],
                           env={**os.environ, "CASCADE_CONSOLIDATION_DATA": tmp}, capture_output=True, text=True, timeout=left)
        return json.loads(p.stdout)
    except subprocess.TimeoutExpired:
        return {"unavailable": "the lookup took too long"}
    except ValueError:
        return {"unavailable": "the lookup failed: " + (p.stderr.strip().splitlines() or ["no output"])[-1][:300]}
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


NAME = re.compile(r"[^\s\"\\]{1,300}")
BOUNDARY = """import %(module)s
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names : Array Name := #[%(names)s]
  let uses : Array Name := #[%(uses)s]
  let imports : Array Name := #[%(imports)s]
  let plain (c : Name) : Name := (privateToUserName? c).getD c
  let home (c : Name) : Name := match env.getModuleIdxFor? c with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let hit (c : Name) : Option Name := uses.find? fun f => f.isPrefixOf (plain c) || f.isPrefixOf (home c)
  -- what the modules' declarations rest on, statements and proofs, nearest first
  let mut from_ : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[]
  for (c, _) in env.constants.toList do
    if names.contains (home c) then
      queue := queue.push c
      from_ := from_.insert c .anonymous
  let mut found : Std.HashMap Name (Array Name) := {}
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    if let some f := hit c then
      unless found.contains f do
        let mut path := #[c]
        let mut at_ := from_.getD c .anonymous
        while at_ != .anonymous do
          path := path.push at_
          at_ := from_.getD at_ .anonymous
        found := found.insert f path.reverse
      continue
    if let some info := env.find? c then
      for d in info.getUsedConstantsAsSet.toList do
        unless from_.contains d do
          from_ := from_.insert d c
          queue := queue.push d
  -- and, separately, which modules are imported, with the way in
  let mut came : Std.HashMap Name Name := {}
  let mut mods : Array Name := names
  for m in names do came := came.insert m .anonymous
  let mut ways : Std.HashMap Name (Array Name) := {}
  i := 0
  while i < mods.size do
    let m := mods[i]!
    i := i + 1
    if let some f := imports.find? (·.isPrefixOf m) then
      unless names.contains m do
        unless ways.contains f do
          let mut path := #[m]
          let mut at_ := came.getD m .anonymous
          while at_ != .anonymous do
            path := path.push at_
            at_ := came.getD at_ .anonymous
          ways := ways.insert f path.reverse
        continue
    if let some k := env.getModuleIdx? m then
      for d in env.header.moduleData[k.toNat]!.imports do
        unless came.contains d.module do
          came := came.insert d.module m
          mods := mods.push d.module
  let say (h : Std.HashMap Name (Array Name)) := Json.mkObj (h.toList.map fun (k, v) => (k.toString (escape := false), toJson (v.map (·.toString (escape := false)))))
  logInfo m!"CASCADE_BOUNDARY:{(Json.mkObj [("uses", say found), ("imports", say ways), ("constants_read", toJson queue.size), ("modules_read", toJson mods.size)]).compress}"
"""


def lean_name(text):
    """A Lean term for the name `text`, whatever its parts are."""
    out = "Name.anonymous"
    for part in re.findall(r"«[^»]*»|[^.«»]+", text):
        out = f"Name.str ({out}) {json.dumps(part.strip('«»'), ensure_ascii=False)}"
    return f"({out})"


def boundary(stage, modules, target, env, limits):
    """Whether the accepted entry point, with the local files compiled for it, rests on what it was told not to use or
    imports what it was told not to import: two questions, answered apart, each with a shortest path."""
    main = Path(target).stem
    probe = stage / "_CascadeBoundary.lean"
    lists = {k: ", ".join(lean_name(x) for x in limits[k]) for k in ("uses", "imports")}
    probe.write_text(BOUNDARY % {"module": main, "names": lean_name(main), **lists})
    p = rl.run(["lean", "--json", f"--root={stage}", probe], cwd=FOUNDATION,
               env=env | {"LEAN_PATH": str(stage) + os.pathsep + env["LEAN_PATH"]}, check=False)
    said = [d["data"].removeprefix("CASCADE_BOUNDARY:") for d in rl.diagnostics(p.stdout + p.stderr)
            if str(d.get("data", "")).startswith("CASCADE_BOUNDARY:")]
    if len(said) != 1:
        raise rl.Refused("the boundary could not be checked: " + (p.stdout + p.stderr)[-1500:])
    got = json.loads(said[0])
    out = {"read": {"constants": got["constants_read"], "modules": got["modules_read"]}}
    for k, what in (("uses", "rests on"), ("imports", "imports")):
        if limits[k]:
            out[k] = {"ok": not got[k], "forbidden": limits[k],
                      **({"crossed": [{"forbidden": f, "directly": len(path) == 2, "path": path if len(path) < 12 else [*path[:5], "…", *path[-5:]]}
                                      for f, path in sorted(got[k].items())]} if got[k] else {})}
    out["ok"] = all(out[k]["ok"] for k in ("uses", "imports") if k in out)
    return out


def elaborate(targets, files, replay_kernels=(), edition=None, limits=None):
    env, logs = lean_env(), Path(tempfile.mkdtemp(prefix="elab-logs-", dir="/tmp"))
    report = {"ok": True, "foundation_build": os.environ.get("CASCADE_BUILD_ID"),
              "verification": "fresh elaboration of the listed entry points and their local imports; the foundation "
                              "and Mathlib are a cached build (not re-checked here)", "targets": targets, "modules": []}
    spent, found, bounds = [0.0], {}, {}
    for t in targets:
        rows = []
        t0 = time.time()

        def compiled(stage, modules, t=t):
            if limits:
                bounds[t] = boundary(stage, modules, t, env, limits)
            if not edition:
                return
            t1 = time.time()
            found[t] = leads(edition, stage, modules, t, t1 + LEADS_SECS - spent[0])
            spent[0] += time.time() - t1
            found[t]["secs"] = round(time.time() - t1, 1)
        try:
            if Path(t).stem.endswith("_INVERTED"):      # liveness control: must fail at its inverted #guard
                rows.append(rl.inverted_control(WORK, t, files, FOUNDATION, env, logs))
            else:
                rl.compile_target(WORK, t, files, FOUNDATION, env, logs, rows, replay_kernels=replay_kernels,
                                  compiled=compiled if edition or limits else None)
        except rl.Refused as e:
            report["ok"] = False
            rows.append({"entry_point": t, "refused": str(e)[-4000:]})
        for r in rows:
            r.pop("log", None)
        report["modules"].append({"entry_point": t, "secs": round(time.time() - t0, 1), "rows": rows})
    if limits:
        report["boundary"] = {"entry_points": bounds, "reads": "`uses` is what statements and proofs rest on, through any "
                              "number of steps; `imports` is what is imported, used or not. A file refused above was not read."}
        report["ok"] = report["ok"] and all(b["ok"] for b in bounds.values())
    if found:
        report["corpus"] = {"edition": edition, "entry_points": found}
    return report


def inspect_pinned(request):
    # Only the gateway-supplied pinned files participate in local import resolution.
    with tempfile.TemporaryDirectory(prefix="pinned-", dir="/tmp") as tmp:
        root = Path(tmp)
        target, sources = request["target"], request["sources"]
        if target not in sources:
            raise rl.Refused("missing pinned entry point")
        for rel, content in sources.items():
            if Path(rel).is_absolute() or ".." in Path(rel).parts or not rel.endswith(".lean"):
                raise rl.Refused("invalid pinned Lean path")
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        probe = Path(target).with_name("RecoveryInspect" + os.urandom(12).hex() + ".lean").as_posix()
        (root / probe).write_text(request["probe"])
        rows = rl.compile_target(root, probe, set(sources) | {probe}, FOUNDATION, lean_env(), root)
        messages = [d["data"] for d in rows[-1]["diagnostics"] if str(d.get("data", "")).startswith("CASCADE_INSPECT:")]
        if len(messages) != 1:
            raise rl.Refused("compiled declaration probe did not return a unique result")
        return {"ok": True, "declaration": json.loads(messages[0].removeprefix("CASCADE_INSPECT:")),
                "modules": [{k: row[k] for k in ("module", "path", "sha256")} for row in rows[:-1]]}


def trace_pinned(request):
    """Compile a pinned experimental file and its local imports (as inspect_pinned does: fresh elaboration and the
    admission audit), then run CascadeLab's DeclTrace (body supplied by the gateway) over the target module only,
    with statement trees. Returns the declaration records; a file that does not compile is a refusal."""
    with tempfile.TemporaryDirectory(prefix="tracepin-", dir="/tmp") as tmp:
        root = Path(tmp)
        target, sources, body = request["target"], request["sources"], request["body"]
        if target not in sources:
            raise rl.Refused("missing pinned entry point")
        for rel, content in sources.items():
            if Path(rel).is_absolute() or ".." in Path(rel).parts or not rel.endswith(".lean"):
                raise rl.Refused("invalid pinned Lean path")
            path = root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        module = Path(target).stem
        probe = Path(target).with_name("ExpTrace" + os.urandom(12).hex() + ".lean").as_posix()
        (root / probe).write_text(f"import «{module}»\nimport Lean\n" + body)
        out = root / "trace.jsonl"
        env = lean_env() | {"CASCADELAB_ROOTS": module, "CASCADELAB_OUT": str(out), "CASCADELAB_STREE": "1"}
        t0 = time.time()
        rows = rl.compile_target(root, probe, set(sources) | {probe}, FOUNDATION, env, root)
        recs = [json.loads(x) for x in out.read_text().splitlines() if x.strip()] if out.exists() else []
        return {"ok": True, "module": module, "secs": round(time.time() - t0, 1),
                "records": [r for r in recs if r.get("record") == "decl"],
                "modules": [{k: row[k] for k in ("module", "path", "sha256")} for row in rows[:-1]]}


def release_check(targets):
    """Build a release workspace's project (/lab/foundation is the checkout's NATIVE/LEAN; its packages are the
    shelf overlay). Never updates or fetches: a build that would is reported as such."""
    import re, subprocess
    if os.environ.get("CASCADE_WS_KIND") != "release":
        raise rl.Refused("release-check runs only in a release workspace")
    benv = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")
    lean = rl.run(["lean", "--version"], cwd=FOUNDATION, env=benv).stdout.strip()
    t0 = time.time()
    try:
        p = subprocess.run(["lake", "build", *targets], cwd=FOUNDATION, env=benv, capture_output=True, text=True,
                           timeout=3300)
    except subprocess.TimeoutExpired:
        raise rl.Refused("lake build did not finish within 55 minutes (the job limit is an hour)")
    log = (p.stdout + p.stderr).replace("\r", "\n")
    lines = [ln for ln in log.splitlines() if "module system" not in ln]
    failed = sorted({m.group(1) for ln in lines for m in [re.search(r"✖ \[\d+/\d+\] (?:Building|Compiling|Running) (\S+)", ln)] if m})
    audit = [ln.split("info: Audit.lean", 1)[1].split(": ", 1)[-1][:2000] for ln in lines if "info: Audit.lean" in ln]
    axioms = next((a for a in audit if a.startswith("axiom audit")), None)
    m = re.search(r"Build completed successfully \((\d+) jobs\)", log)
    build_ok = p.returncode == 0 and m is not None
    build_secs = round(time.time() - t0, 1)
    if build_ok:
        rules = _rule_checks(benv)
        axmap = _axiom_map(benv)
    else:
        rules = {k: {"checked": False, "why": "the build failed"} for k in ("imports", "books", "partition")}
        axmap = {"checked": False, "why": "the build failed"}
    import resource
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    return {**rules, "build_ok": build_ok, "ok": build_ok, "lean": lean, "build_secs": build_secs,
            "secs": round(time.time() - t0, 1), "axiom_map": axmap,
            "resources": {"largest_process_rss_mb": round(ru.ru_maxrss / 1024), "cpu_secs": round(ru.ru_utime + ru.ru_stime, 1),
                          "measured": "getrusage of the job's child processes: the largest single process's peak "
                                      "resident memory (Lake runs Lean processes in parallel, so the job's total peak "
                                      "can be higher) and total CPU time"},
            "jobs": int(m.group(1)) if m else None, "failed": failed,
            "errors": [ln[:400] for ln in lines if ln.startswith("error")][:30],
            "sorry_warnings": sorry_count(log), "audit": audit, "axioms": axioms,
            "fetched_anything": bool(re.search(r"\b(fetching|cloning|Downloaded: [1-9]|Updating)", log)),
            "tail": "\n".join(lines[-40:])[-6000:]}


def _rule_checks(benv):
    """Cascade's own import rules (scripts/check_imports.py), book boundary (scripts/check_books.py) and book
    partition (scripts/book_partition.py) on the compiled import graph (scripts/ModGraph.lean), when the checkout
    has them. A script that cannot run is reported as unchecked, never as passed."""
    import re, subprocess, tempfile
    sc = FOUNDATION / "scripts"
    if not (sc / "ModGraph.lean").exists():
        why = {"checked": False, "why": "no scripts/ModGraph.lean in this checkout"}
        return {"imports": why, "books": why, "partition": why}
    with tempfile.TemporaryDirectory(prefix="release-rules-") as td:
        g = os.path.join(td, "graph.tsv")
        r = subprocess.run(["lake", "env", "lean", "--run", "scripts/ModGraph.lean"], cwd=FOUNDATION, env=benv,
                           capture_output=True, text=True, timeout=600)
        if r.returncode or not r.stdout.strip():
            why = {"checked": False, "why": "ModGraph failed: " + (r.stderr or r.stdout)[-300:]}
            return {"imports": why, "books": why, "partition": why}
        open(g, "w").write(r.stdout)

        def run(script, *args):
            if not (sc / script).exists():
                return None
            q = subprocess.run(["python3", "-I", "-B", f"scripts/{script}", *args], cwd=FOUNDATION, env=benv,
                               capture_output=True, text=True, timeout=300)
            return q.returncode, (q.stdout + q.stderr)

        out = {}
        ci = run("check_imports.py", g)
        if ci is None:
            out["imports"] = {"checked": False, "why": "no scripts/check_imports.py"}
        else:
            rc, txt = ci
            tot = re.search(r"IMPORT CHECK FAILED: (\d+) violation", txt)
            passed = "IMPORT CHECK PASSED" in txt
            out["imports"] = ({"checked": True, "ok": True, "violations": 0} if rc == 0 and passed else
                              {"checked": True, "ok": False, "violations": int(tot.group(1)),
                               "listed": [ln.strip() for ln in txt.splitlines() if re.match(r"^\s*R[1-6]\b", ln)][:200]}
                              if rc == 1 and tot else {"checked": False, "why": f"exit {rc}: {txt[-300:]}"})
        cb = run("check_books.py", g)
        out["books"] = ({"checked": False, "why": "no scripts/check_books.py"} if cb is None else
                        {"checked": True, "ok": cb[0] == 0, "tail": cb[1][-1500:]} if cb[0] in (0, 1) else
                        {"checked": False, "why": f"exit {cb[0]}: {cb[1][-300:]}"})
        pt = os.path.join(td, "part.tsv")
        bp = run("book_partition.py", g, pt)
        if bp is None or bp[0] or not os.path.exists(pt):
            out["partition"] = {"checked": False, "why": "no scripts/book_partition.py" if bp is None else bp[1][-300:]}
        else:
            part = {}
            for ln in open(pt).read().splitlines()[1:]:
                mod, book, *_ = ln.split("\t")
                part[mod] = book
            # The partition places modules; it has no pass/fail of its own (check_books judges the boundary).
            out["partition"] = {"checked": bool(part), "ok": True if part else None, "modules": part,
                                "counts": {b: sum(1 for v in part.values() if v == b) for b in sorted(set(part.values()))}}
        return out


def _axiom_map(benv):
    """Per-declaration axioms of the checkout's own modules after its build (sandbox/axiom_map.py, the extractor
    deploy step 55 runs on the adopted build), grouped by axiom set. The gateway compares it with that baseline."""
    import subprocess, tempfile
    spec = importlib.util.spec_from_file_location("axiom_map", Path(__file__).with_name("axiom_map.py"))
    if spec is None or not Path(spec.origin).exists():
        return {"checked": False, "why": "axiom_map.py is not installed in the sandbox"}
    am = importlib.util.module_from_spec(spec); spec.loader.exec_module(am)
    with tempfile.TemporaryDirectory(prefix="release-axioms-") as td:
        try:
            am.prepare(FOUNDATION, td)
        except SystemExit as e:
            return {"checked": False, "why": str(e)}
        env = dict(benv, CASCADE_AXMAP_MODULES=os.path.join(td, "modules.txt"),
                   CASCADE_AXMAP_OUT=os.path.join(td, "axioms.tsv"))
        t0 = time.time()
        try:
            r = subprocess.run(["lake", "env", "lean", os.path.join(td, "AxiomMap.lean")], cwd=FOUNDATION, env=env,
                               capture_output=True, text=True, timeout=1200)
        except subprocess.TimeoutExpired:
            return {"checked": False, "why": "the axiom extractor did not finish within 20 minutes"}
        out = os.path.join(td, "axioms.tsv")
        if r.returncode or not os.path.exists(out):
            return {"checked": False, "why": "axiom extractor failed: " + (r.stderr or r.stdout)[-300:]}
        data = open(out, "rb").read()
    groups = {}
    for name, axs in am.parse(data.decode()).items():
        groups.setdefault(",".join(axs), []).append(name)
    return {"checked": True, "schema": am.SCHEMA, "extractor_sha256": am.extractor_sha256(),
            "declarations": sum(len(v) for v in groups.values()), "secs": round(time.time() - t0, 1),
            "axioms_sha256": hashlib.sha256(data).hexdigest(), "by_axioms": groups}


def main(argv):
    cmd, args = (argv[0] if argv else "env"), argv[1:]
    try:
        if cmd == "env":
            out = {"ok": True, "build_id": os.environ.get("CASCADE_BUILD_ID"), "foundation": str(FOUNDATION),
                   "lean": rl.run(["lean", "--version"], cwd=FOUNDATION, env=dict(os.environ)).stdout.strip()}
        elif cmd in ("check", "build"):
            edition = None
            if args[:1] == ["--corpus"]:            # the edition to look the accepted declarations up in
                edition, args = args[1], args[2:]
                if not re.fullmatch(r"corpus--[A-Za-z0-9._+-]{1,120}", edition):
                    raise rl.Refused("--corpus takes an edition key")
            limits = None
            if args[:1] == ["--limits"]:
                limits, args = json.loads(args[1]), args[2:]
                if set(limits) != {"uses", "imports"} or not all(NAME.fullmatch(x) for v in limits.values() for x in v):
                    raise rl.Refused("--limits takes the names not to use and not to import")
            files = available()
            targets = norm(args)
            if cmd == "build":
                graph = rl.graph(WORK, files, lambda p: (WORK / p).read_text())
                targets = sorted(rl.affected([graph], set(targets)))
            out = elaborate(targets, files | set(targets), edition=edition, limits=limits)
        elif cmd == "verify":
            kernels = ("leanchecker", "leanchecker-paranoid") if args[:1] == ["--paranoid"] else ("leanchecker",)
            targets = norm(args[1:] if args[:1] == ["--paranoid"] else args)
            out = elaborate(targets, available() | set(targets), replay_kernels=kernels)
            out["verification"] = ("fresh elaboration, admission audit, and a replay of every compiled module through "
                                   + " and ".join(kernels) + ", independent of the elaborator")
            enforce_axioms(out)
            out["receipts"] = write_receipts(out, kernels)
        elif cmd == "snippet":
            code = sys.stdin.read()
            if len(code) > 200_000:
                raise rl.Refused("snippet too large")
            d = Path(tempfile.mkdtemp(prefix="snippet-", dir="/tmp"))
            name = "Snippet" + hashlib.sha256(code.encode()).hexdigest()[:10] + ".lean"
            (d / name).write_text(code)
            env, logs = lean_env(), d / "logs"; logs.mkdir()
            rows = []
            try:
                rl.compile_target(d, name, {name}, FOUNDATION, env, logs, rows)
                ok = True
            except rl.Refused as e:
                ok = False; rows.append({"refused": str(e)[-4000:]})
            out = {"ok": ok, "verification": "scratch elaboration; nothing persisted", "rows": rows}
        elif cmd == "inspect-pinned":
            out = inspect_pinned(json.load(sys.stdin))
        elif cmd == "trace-pinned":
            out = trace_pinned(json.load(sys.stdin))
        elif cmd == "inspect":
            code = sys.stdin.read()
            if len(code) > 100_000:
                raise rl.Refused("probe too large")
            d = Path(tempfile.mkdtemp(prefix="inspect-", dir="/tmp"))
            f = d / "Probe.lean"
            f.write_text(code)
            t0 = time.time()
            p = rl.run(["lean", "--json", f], cwd=FOUNDATION, env=lean_env(), check=False)
            diags = rl.diagnostics(p.stdout + p.stderr)
            payloads = []
            for x in diags:
                data = str(x.get("data", ""))
                if data.startswith("CASCADE_INSPECT:"):
                    payloads.append(json.loads(data.split(":", 1)[1]))
            out = {"ok": p.returncode == 0 and not any(x["severity"] == "error" for x in diags),
                   "secs": round(time.time() - t0, 1), "payloads": payloads,
                   "diagnostics": [{"severity": x["severity"], "line": x.get("pos", {}).get("line"),
                                    "message": str(x.get("data", ""))[:4000]} for x in diags
                                   if not str(x.get("data", "")).startswith("CASCADE_INSPECT:")][:50]}
        elif cmd == "release-check":
            if len(args) > 20 or any(not __import__("re").match(r"^[A-Za-z0-9_.+:]{1,120}$", a) for a in args):
                raise rl.Refused("targets: up to 20 Lake target names")
            out = release_check(args)
        elif cmd == "controls":
            logs = Path(tempfile.mkdtemp(prefix="controls-", dir="/tmp"))
            out = {"ok": True, "controls": rl.compiler_control(FOUNDATION, lean_env(), logs)}
        else:
            raise rl.Refused(f"unknown command {cmd}")
    except (rl.Refused, OSError, ValueError) as e:
        out = {"ok": False, "error": str(e)[-4000:]}
    print(json.dumps(out, default=str))
    return 0 if out.get("ok") else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
