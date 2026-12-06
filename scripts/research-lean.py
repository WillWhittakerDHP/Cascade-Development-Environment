#!/usr/bin/env python3
"""Plan and freshly elaborate research Lean against an exactly identified foundation.

Current Book III research is checked against the ADOPTED foundation recorded in VERSIONS.json (resolved by
scripts/foundation.py; an ambient $CASCADE_FOUNDATION does not redirect it).  `--foundation ID` checks against
another registered foundation explicitly; `--historical NAME` reproduces a recorded historical route.

The foundation is the same verified scratch source and runtime that session setup and CascadeLab use
($CASCADELAB_WORK/foundations/<id>-<manifest16>/): a ready session is reused without another provisioning, and a
missing one is provisioned from the foundation's own pinned artifacts.  No adopted source is edited. The foundation
may reuse its verified build; the listed research modules are always elaborated into a fresh temporary directory.
Admission checking covers Lean's hasSorry diagnostics and persisted declarations.
Explicitly suppressed anonymous examples are outside the imported-module axiom audit.
"""
import argparse
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zipfile


class Refused(Exception):
    pass


HISTORICAL = (
    "COMMISSIONS/B3-A01/preparation/",
    "COMMISSIONS/B3-A01/evidence/",
    "COMMISSIONS/B3-A01/repair/",
    # Files preserved from retired or historical workspaces (CE-02 B2, Routine 3a): byte-exact copies of
    # uncompiled drafts pinned to their original build; preserved, never checked against the active release.
    "COMMISSIONS/CE-02/preserved/",
)


def run(argv, *, cwd=None, env=None, check=True):
    p = subprocess.run([str(x) for x in argv], cwd=cwd, env=env,
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if check and p.returncode:
        raise Refused(f"Command failed ({p.returncode}): {' '.join(map(str, argv))}\n{(p.stdout + p.stderr)[-6000:]}")
    return p


def git(repo, *args):
    return run(["git", "-C", repo, *args]).stdout


def digest(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def resolver():
    spec = importlib.util.spec_from_file_location("cascade_foundation", Path(__file__).resolve().parent / "foundation.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


class _LazyResolver:
    """scripts/foundation.py, loaded on first use: helpers that never select a foundation (the research server's
    sandboxed elaborator imports this file alone) must not need it beside them."""
    _m = None

    def __getattr__(self, name):
        if _LazyResolver._m is None:
            _LazyResolver._m = resolver()
        return getattr(_LazyResolver._m, name)


F = _LazyResolver()


def selected_source(repo, name=None, historical=None, full=False):
    """The foundation research is checked against.  `name=None`: the source of this checkout's
    VERSIONS.json cascade.active_release (deliberately not $CASCADE_FOUNDATION: an ambient override must not redirect Book III checks)."""
    try:
        versions = F.load(repo)
        ctx = F.resolve(name or (None if historical else F.adopted_id(versions)), repo, historical, versions)
    except F.FoundationError as e:
        raise Refused(str(e))
    source = {k: ctx[k] for k in ("id", "label", "standing", "receipt", "archive", "archive_sha256",
                                  "native_manifest_sha256", "native_files", "build_key", "lock", "lock_sha256",
                                  "release", "bundle_json_sha256", "work_root", "bundle_dir")}
    source["selected_by"] = "historical selection " + historical if historical else \
        ("explicit --foundation" if name else "VERSIONS.json active_release")
    if historical:
        h = ctx["historical"]
        source["historical"] = h["name"]
        source["runtime_commit"] = h.get("runtime_commit")
        source["runtime_patch"] = h.get("runtime_patch")
    source["profile"] = "full" if full else "minimal"
    source["cache_key"] = hashlib.sha256(json.dumps({
        "source": source["archive_sha256"], "build": source["build_key"], "lean": ctx["lean_commit"],
        "bundle": source["bundle_json_sha256"], "lock": source["lock_sha256"],
        "route": source.get("historical") or "current", "profile": source["profile"],
    }, sort_keys=True).encode()).hexdigest()
    return source


def current_research(path):
    """Checked against the active release automatically: Book III commission Lean, library commission Lean
    (COMMISSIONS/LIB-*, e.g. LIB-P01's companion and bridge), and research Lean filed under RESEARCH/ outside any
    commission (e.g. retrospective recoveries). Everything else needs --foundation."""
    return (bool(re.match(r"^(COMMISSIONS/B3-A\d+|COMMISSIONS/LIB-[A-Z]?\d+|RESEARCH)/.*\.lean$", path))
            and not path.startswith(HISTORICAL) and not path.startswith("RESEARCH/tests/"))


def import_names(text):
    # Remove nested Lean comments without allowing an import in a comment to select a file.
    cleaned, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; i += 2
            elif text.startswith("-/", i):
                depth -= 1; i += 2
            else:
                cleaned.append("\n" if text[i] == "\n" else " "); i += 1
        elif string:
            if text[i] == "\\":
                cleaned.extend("  "); i += 2
            else:
                string = text[i] != '"'
                cleaned.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; cleaned.extend("  "); i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            string = text[i] == '"'
            cleaned.append(" " if string else text[i]); i += 1
    names = []
    for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", "".join(cleaned)):
        names.extend(re.findall(r"(?:«[^»]+»|[^\s«])+", match[1]))
    return names


def module_path(name):
    parts = re.findall(r"«([^»]+)»|([^.«»]+)", name)
    values = [a or b for a, b in parts]
    if not values or any(x in (".", "..") or "/" in x or "\\" in x for x in values):
        raise Refused(f"Unsupported module name: {name}")
    return Path(*values[:-1], values[-1] + ".lean")


def local_import(repo, path, name, available):
    rel = module_path(name)
    directory = Path(path).parent
    for root in [directory, *directory.parents]:
        candidate = (root / rel).as_posix()
        if candidate in available:
            return candidate
    return None


def graph(repo, paths, read):
    return {path: {dep for name in import_names(read(path))
                   if (dep := local_import(repo, path, name, paths))} for path in paths}


def affected(graphs, changed):
    result = set(changed)
    while True:
        additions = {p for g in graphs for p, deps in g.items() if deps & result} - result
        if not additions:
            return result
        result.update(additions)


def plan(repo, base=None, files=(), foundation=None, historical=None, full=False):
    head = git(repo, "rev-parse", "HEAD").strip()
    available = {p for p in git(repo, "ls-files", "--cached", "--others", "--exclude-standard").splitlines()
                 if p.endswith(".lean") and p.startswith(("COMMISSIONS/", "RESEARCH/")) and (repo / p).is_file()}
    base_sha = git(repo, "merge-base", base, head).strip() if base else None
    changed = set(files)
    if base_sha:
        changed.update(p for p in git(repo, "diff", "--name-only", base_sha, "--").splitlines())
        changed.update(git(repo, "ls-files", "--others", "--exclude-standard").splitlines())
    if not base and not files:
        raise Refused("Choose --base REF or one or more --file paths; no implicit claim about all research.")
    for p in files:
        if Path(p).is_absolute() or ".." in Path(p).parts or p not in available:
            raise Refused(f"Research file is missing, outside the checkout, or not Lean: {p}")
    explicit = bool(foundation or historical)
    scoped = available if explicit else {p for p in available if current_research(p)}
    changed_lean = {p for p in changed if p.endswith(".lean") and p.startswith(("COMMISSIONS/", "RESEARCH/"))}
    excluded = sorted(p for p in changed_lean if not explicit and p.startswith(HISTORICAL))
    unknown = sorted(p for p in changed_lean if not explicit and not current_research(p) and p not in excluded)
    if unknown:
        raise Refused("No automatic foundation assignment for: " + ", ".join(unknown) +
                      ". Use --foundation ID (a foundation registered in VERSIONS.json) for an explicit check.")
    # Historical files are not direct current-research targets, but their changes
    # must still invalidate current modules which import them.
    direct = set(changed_lean)
    source = selected_source(repo, foundation, historical, full)
    selected = source["id"]
    # A change to anything that decides WHICH foundation, or HOW it is prepared, rechecks all current research.
    source_changes = {"VERSIONS.json", source["archive"], source["lock"], "scripts/foundation.py",
                      "scripts/fetch-runtime.sh", "CascadeRuntime/runtime/cascade_runtime.py",
                      "scripts/research-lean.py", ".github/workflows/research-lean.yml"} | \
        ({source["runtime_patch"]} if source.get("runtime_patch") else set())
    if changed & source_changes:
        direct.update(scoped)
    now = graph(repo, available, lambda p: (repo / p).read_text())
    before = {}
    if base_sha:
        old = {p for p in git(repo, "ls-tree", "-r", "--name-only", base_sha).splitlines()
               if p.endswith(".lean") and p.startswith(("COMMISSIONS/", "RESEARCH/"))}
        before = graph(repo, old, lambda p: git(repo, "show", f"{base_sha}:{p}"))
    targets = sorted(affected([now, before], direct) & scoped)
    dependencies = set(targets)
    while additions := {dep for p in dependencies for dep in now.get(p, ())} - dependencies:
        dependencies.update(additions)
    return {"checked_out_commit": head,
            "submitted_head": os.environ.get("RESEARCH_SUBMITTED_HEAD_SHA", head),
            "comparison_base": base_sha, "foundation": selected,
            "source": source, "targets": targets, "changed_lean": sorted(changed_lean),
            "historical_not_checked": sorted(set(excluded) - dependencies),
            "deleted": sorted(direct - available),
            "needs_check": bool(targets),
            "scope": "Changed research and affected local importers; local dependencies are freshly elaborated too. "
                     "Historical preparation/repair probes are outside automatic current-Book-III selection."}


def verify_source(source_dir, source):
    manifest = source_dir / "NATIVE_MANIFEST.sha256"
    if not manifest.is_file() or digest(manifest) != source["native_manifest_sha256"]:
        raise Refused("Foundation native manifest does not match the selected source.")
    rows = [line.split(None, 1) for line in manifest.read_text().splitlines() if line.strip()]
    if len(rows) != source["native_files"]:
        raise Refused("Foundation native file count differs from the selected source.")
    listed = set()
    for expected, rel in rows:
        rel = rel.lstrip("*").removeprefix("./")
        if Path(rel).is_absolute() or ".." in Path(rel).parts:
            raise Refused("Unsafe native manifest path.")
        p = source_dir / "NATIVE" / rel
        listed.add(rel)
        if not p.is_file() or p.is_symlink() or digest(p) != expected:
            raise Refused(f"Foundation source mismatch: {rel}")
    native = source_dir / "NATIVE"
    for directory, dirs, names in os.walk(native):
        rel_dir = Path(directory).relative_to(native)
        if rel_dir.as_posix() in ("LEAN", "BENCH"):
            dirs[:] = [d for d in dirs if d != ".lake"]
        for name in names + [d for d in dirs if (Path(directory) / d).is_symlink()]:
            rel = (rel_dir / name).as_posix()
            if rel not in listed:
                raise Refused(f"Unlisted file in foundation source: {rel}")


def extract_source(archive, root, source):
    """Extract the exact archive to `root` once (atomically), then verify it as the selected source."""
    if not root.exists():
        root.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root.parent, prefix=".extract-") as tmp:
            with zipfile.ZipFile(archive) as z:
                if any(Path(x.filename).is_absolute() or ".." in Path(x.filename).parts for x in z.infolist()):
                    raise Refused("Unsafe foundation archive path.")
                z.extractall(tmp)
            verify_source(Path(tmp), source)
            Path(tmp).rename(root)
    verify_source(root, source)


def runtime_cmd(repo, source, runtime_root=None):
    """The runtime that serves this source: the current kit with the foundation's registered lock, or (historical
    route only) the extracted historical kit with its patched lock."""
    if source.get("historical"):
        return [sys.executable, "-I", "-B", Path(runtime_root) / "runtime/cascade_runtime.py",
                "--lock", Path(runtime_root) / "RUNTIME_LOCK.json"]
    return [sys.executable, "-I", "-B", repo / "CascadeRuntime/runtime/cascade_runtime.py", "--lock", repo / source["lock"]]


def prepare_historical_runtime(repo, source, cache):
    """Reproduce the B3-A01 route: CascadeRuntime from runtime_commit with the reviewed lock patch applied."""
    runtime_dir = cache / "runtime"
    if runtime_dir.exists():
        shutil.rmtree(runtime_dir)
    runtime_dir.mkdir(parents=True)
    tar = subprocess.check_output(["git", "-C", str(repo), "archive", source["runtime_commit"], "CascadeRuntime"])
    with tarfile.open(fileobj=io.BytesIO(tar)) as t:
        t.extractall(runtime_dir, filter="data")
    runtime = runtime_dir / "CascadeRuntime"
    patch = git(repo, "show", source["runtime_commit"] + ":" + source["runtime_patch"])
    p = subprocess.run(["patch", "--batch", "--fuzz=0", str(runtime / "RUNTIME_LOCK.json")],
                       input=patch, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise Refused("Reviewed historical runtime patch failed: " + p.stdout)
    return runtime


def prepare_foundation(repo, source, home, full=False, bundle=None):
    archive = repo / source["archive"]
    if not archive.is_file() or digest(archive) != source["archive_sha256"]:
        raise Refused("Foundation archive digest does not match the explicit source pin.")
    runtime_root = None
    if source.get("historical"):
        cache = home / "research-foundations" / source["cache_key"]
        root = cache / "source"
        runtime_root = prepare_historical_runtime(repo, source, cache)
    else:
        if digest(repo / source["lock"]) != source["lock_sha256"]:
            raise Refused(f"Runtime lock {source['lock']} differs from its VERSIONS.json digest.")
        root = Path(source["work_root"])        # shared with session setup and CascadeLab
    extract_source(archive, root, source)
    project = root / "NATIVE/LEAN"
    rt = runtime_cmd(repo, source, runtime_root)
    lock = json.loads(Path(rt[-1]).read_text())
    if lock["n"] != {"archive_sha256": source["archive_sha256"], "manifest_sha256": source["native_manifest_sha256"],
                     "files": source["native_files"], "lean_dir": "NATIVE/LEAN"}:
        raise Refused("Runtime source binding differs from the selected foundation.")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["CASCADE_RUNTIME_HOME"] = env.get("CASCADE_RUNTIME_HOME", str(home / "runtime-home"))
    verification = run([*rt, "verify", "--project", project], env=env, check=False)
    status = json.loads(run([*rt, "status", "--project", project], env=env, check=False).stdout or "{}")
    have = (status.get("profile_stamp") or {}).get("profile")
    covered = have == "full" or (have == "minimal" and not full) or bool(source.get("historical") and not full)
    reuse = verification.returncode == 0 and covered
    foundation_kind = "verified existing foundation build reused; no fresh foundation proof replay"
    if not reuse:
        bundle = Path(bundle or os.environ.get("CASCADE_BUNDLE") or
                      (home / "research-bundle" if source.get("historical") else source["bundle_dir"]))
        if source.get("historical"):
            index = bundle / "BUNDLE.json"
            if not index.exists() or digest(index) != source["bundle_json_sha256"]:
                run([repo / "scripts/fetch-runtime.sh", "--foundation", "N", "--full" if full else "--minimal", bundle],
                    env=env)                     # the CascadeRuntime 1.0.0 bundle this route used (its original-N n-build is refused by key)
        else:
            # Reuses any artifact already present and verified; fetches only what is missing.
            run([repo / "scripts/fetch-runtime.sh", "--foundation", source["id"], "--full" if full else "--minimal",
                 bundle], env=env)
        if digest(bundle / "BUNDLE.json") != source["bundle_json_sha256"]:
            raise Refused("Runtime bundle index differs from the pinned release.")
        provision = run([*rt, "--bundle", bundle, "provision", *([] if full else ["--minimal"]),
                         "--project", project], env=env)
        print(provision.stdout, flush=True)
        foundation_kind = json.loads(provision.stdout).get("verification_kind", "see provisioning report")
        verification = run([*rt, "verify", "--project", project], env=env)
        status = json.loads(run([*rt, "status", "--project", project], env=env).stdout)
    if status.get("n_cache_key_expected") != source["build_key"] or \
            (status.get("n_cache_stamp") or {}).get("key") != source["build_key"]:
        raise Refused("Foundation build key differs from its source lock.")
    env["PATH"] = status["lean"]["bin"] + os.pathsep + env.get("PATH", "")
    # Ask Lake for only the selected foundation's paths; discard ambient LEAN_PATH.
    lean_path = run(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, env=env).stdout.strip()
    env["LEAN_PATH"] = os.pathsep.join(str((project / p).resolve()) if not Path(p).is_absolute() else p
                                      for p in lean_path.split(os.pathsep) if p)
    env["CASCADE_RESEARCH_RUNTIME"] = json.dumps([str(x) for x in rt])
    evidence = {"kind": foundation_kind, "reused_session_foundation": reuse, "project": str(project),
                "verification": json.loads(verification.stdout), "build_key": status["n_cache_stamp"]["key"],
                "dependency_profile": (status.get("profile_stamp") or {}).get("profile"),
                "lean": status["lean"], "packages": status["packages"]}
    return project, env, evidence


def diagnostics(output):
    messages = []
    for line in output.splitlines():
        try:
            item = json.loads(line)
        except ValueError:
            continue
        if isinstance(item, dict) and "severity" in item:
            messages.append(item)
    return messages


def admission_audit(module):
    # Reuse native Audit.lean's module ownership + collectAxioms pattern, but reject
    # only sorryAx here. Other axioms are reported, not subject to a new policy.
    # Anonymous examples do not persist; if their diagnostics are explicitly
    # suppressed, this imported-module audit cannot inspect their elaboration.
    name = "Name.anonymous"
    for part in module_path(module).with_suffix("").parts:
        name = f"Name.str ({name}) {json.dumps(part, ensure_ascii=False)}"
    return f'''import {module}
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let target : Name := {name}
  let mut count : Nat := 0
  let mut axioms : NameSet := {{}}
  let mut admitted : Array Name := #[]
  for (decl, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? decl then
      if env.header.moduleNames[idx.toNat]! == target then
        count := count + 1
        let deps ← liftCoreM (collectAxioms decl)
        for ax in deps do
          axioms := axioms.insert ax
        if deps.contains ``sorryAx then
          admitted := admitted.push decl
  let result := Json.mkObj [
    ("module", toJson target.toString),
    ("declarations", toJson count),
    ("axioms", toJson (axioms.toArray.map Name.toString))]
  logInfo m!"RESEARCH_AXIOMS:{{result.compress}}"
  unless admitted.isEmpty do
    throwError m!"research proof admission (sorryAx): {{admitted}}"
'''


REPLAY_KERNELS = ("leanchecker", "leanchecker-paranoid")


def replay(module, env, project, kernels):
    """Replay a freshly compiled module's declarations through Lean's kernel, independently of the elaborator
    (lean_verify, P1). Elaboration can be bypassed (a declaration added to the environment without the kernel, e.g.
    Environment.addDeclCore with its check off) and the axiom audit doesn't see that; the replay does. Accepted means
    exit 0 for every kernel."""
    out = {}
    for k in kernels:
        if k not in REPLAY_KERNELS:
            raise Refused(f"unknown replay checker {k}")
        t0 = time.time()
        p = run([k, module], cwd=project, env=env, check=False)
        text = (p.stdout + p.stderr).strip()
        out[k] = {"exit": p.returncode, "accepted": p.returncode == 0, "secs": round(time.time() - t0, 1),
                  "output_tail": text.splitlines()[-6:]}
    return out


def compile_target(repo, target, available, project, env, report_dir, rows=None, replay_kernels=()):
    # Each entry point has an isolated module namespace: two different commissions may both
    # contain CriticProbe.lean. Imported local files get their actual requested module names.
    with tempfile.TemporaryDirectory(prefix="research-lean-") as tmp:
        stage = Path(tmp)
        modules, active = {}, set()
        rows = [] if rows is None else rows
        first_row = len(rows)

        def compile_one(path, module):
            if module in active:
                raise Refused(f"Local Lean import cycle at {module}")
            if module in modules:
                if modules[module] != path:
                    raise Refused(f"Ambiguous local module {module}: {path} and {modules[module]}")
                return
            active.add(module)
            text = (repo / path).read_text()
            for name in import_names(text):
                dep = local_import(repo, path, name, available)
                if dep:
                    compile_one(dep, name)
            rel = module_path(module)
            staged = stage / rel
            staged.parent.mkdir(parents=True, exist_ok=True)
            staged.write_text(text)
            scoped_env = env | {"LEAN_PATH": str(stage) + os.pathsep + env["LEAN_PATH"]}
            p = run(["lean", "--json", "--error=hasSorry", f"--root={stage}", "-o", staged.with_suffix(".olean"), staged],
                    cwd=project, env=scoped_env, check=False)
            log_name = hashlib.sha256((target + "\0" + module).encode()).hexdigest()[:16] + ".log"
            output = p.stdout + p.stderr
            (report_dir / log_name).write_text(output)
            row = {"path": path, "module": module, "sha256": digest(repo / path), "exit": p.returncode,
                   "log": log_name, "entry_point": target, "diagnostics": diagnostics(output), "ok": False}
            rows.append(row)
            row["warnings"] = [d for d in row["diagnostics"] if d["severity"] == "warning"]
            row["errors"] = [d for d in row["diagnostics"] if d["severity"] == "error"]
            if p.returncode or row["errors"]:
                raise Refused(f"Research Lean failed: {path}\n{output[-5000:]}")
            audit_file = stage / "_ResearchAdmissionAudit.lean"
            audit_file.write_text(admission_audit(module))
            audit = run(["lean", "--json", "--error=hasSorry", f"--root={stage}", audit_file],
                        cwd=project, env=scoped_env, check=False)
            audit_output = audit.stdout + audit.stderr
            audit_log = log_name.removesuffix(".log") + "-axioms.log"
            (report_dir / audit_log).write_text(audit_output)
            row["axiom_audit"] = {"exit": audit.returncode, "log": audit_log,
                                  "diagnostics": diagnostics(audit_output)}
            row["errors"].extend(d for d in row["axiom_audit"]["diagnostics"] if d["severity"] == "error")
            for message in row["axiom_audit"]["diagnostics"]:
                data = message.get("data", "")
                if isinstance(data, str) and data.startswith("RESEARCH_AXIOMS:"):
                    row["axioms"] = json.loads(data.removeprefix("RESEARCH_AXIOMS:"))
            if audit.returncode or "axioms" not in row or "sorryAx" in row["axioms"].get("axioms", []):
                raise Refused(f"Research admission audit failed: {path}\n{audit_output[-5000:]}")
            if replay_kernels:
                row["replay"] = replay(module, scoped_env, project, replay_kernels)
                if not all(r["accepted"] for r in row["replay"].values()):
                    raise Refused(f"Kernel replay rejected {path}: "
                                  + "; ".join(f"{k}: {' / '.join(r['output_tail'])}" for k, r in row["replay"].items()
                                              if not r["accepted"])[-4000:])
            row["ok"] = True
            active.remove(module)
            modules[module] = path

        compile_one(target, Path(target).stem)
        return rows[first_row:]


def inverted_control(repo, target, available, project, env, report_dir):
    # Repository convention: `*_INVERTED.lean` is a liveness control that inverts a guard and must FAIL, and only
    # at `#guard … did not evaluate to `true``. Passing elaboration, or failing for any other reason, refutes it.
    # (f841f35 on research/book-iii; lost from main by 1d2f259, restored 4 Dec 2026: the server's elab.py calls it.)
    rows = []
    try:
        compile_target(repo, target, available, project, env, report_dir, rows)
    except Refused:
        failed = [r for r in rows if not r.get("ok")]
        errors = [d for r in failed for d in r.get("errors", [])]
        guard = [d for d in errors if "did not evaluate to `true`" in str(d.get("data", ""))]
        if failed and failed[-1]["path"] == target and errors and len(guard) == len(errors):
            return {"control": target, "expected": "rejected at an inverted #guard", "ok": True,
                    "guard_errors": [{"line": d.get("pos", {}).get("line"), "message": str(d.get("data"))[:200]}
                                     for d in guard]}
        raise Refused(f"Inverted control {target} failed for an unexpected reason: "
                      f"{[str(d.get('data'))[:200] for d in errors] or 'a local import failed'}")
    raise Refused(f"Inverted control {target} elaborated; its inverted guard no longer fails")


def compiler_control(project, env, report_dir):
    with tempfile.TemporaryDirectory(prefix="research-control-") as tmp:
        root = Path(tmp)
        cases = [
            ("ValidLint", "set_option linter.unusedSimpArgs true\n"
                          "example (n : Nat) : n = n := by simp only [Nat.add_comm]\n", True, ""),
            ("FalseProof", "theorem bad : False := True.intro\n", False, "type mismatch"),
            ("Sorry", "theorem bad : False := by sorry\n", False, "sorry"),
            ("HiddenSorry", "set_option warn.sorry false in\ntheorem bad : False := by sorry\n", False, "sorryAx"),
        ]
        results = []
        for name, body, should_pass, reason in cases:
            filename = name + ".lean"
            (root / filename).write_text("import Cascade.Reference\n" + body)
            rows = []
            error = ""
            try:
                compile_target(root, filename, {filename}, project, env, report_dir, rows)
            except Refused as e:
                error = str(e)
            passed = not error
            if passed != should_pass or (reason and reason.lower() not in error.lower()):
                raise Refused(f"Compiler control {name} had the wrong outcome: {error or rows}")
            if should_pass and not any(row["warnings"] for row in rows):
                raise Refused("Lint control did not actually emit a warning.")
            results.append({"control": name, "expected": "pass with warning" if should_pass else "reject",
                            "ok": True, "modules": rows})
        return results


def recheck_foundation(project, source, env):
    verify_source(project.parent.parent, source)
    rt = json.loads(env["CASCADE_RESEARCH_RUNTIME"])
    verified = run([*rt, "verify", "--project", project], env=env)
    evidence = json.loads(verified.stdout)
    if not evidence.get("ok"):
        raise Refused("Post-research foundation verification did not pass.")
    return evidence


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("command", choices=("plan", "check"))
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--base", help="Git base/ref; compare its merge-base with HEAD, including local tracked edits")
    ap.add_argument("--file", action="append", default=[], help="Explicit repository-relative Lean entry point (repeatable)")
    ap.add_argument("--foundation", help="Explicit registered foundation (scripts/foundation.py list); "
                                         "automatic Book III selection uses VERSIONS.json `adopted`")
    ap.add_argument("--historical", help="Reproduce a recorded historical route (VERSIONS.json historical_selections), "
                                         "e.g. B3-A01-patched-runtime")
    ap.add_argument("--full", action="store_true", help="Use the full pinned Mathlib cache for imports beyond the minimal "
                                                        "closure (an already full foundation is reused, not reinstalled)")
    ap.add_argument("--bundle", type=Path)
    ap.add_argument("--json-out", type=Path)
    ap.add_argument("--github-output", type=Path)
    args = ap.parse_args(argv)
    report = {"ok": False, "research_verification": "not performed", "verified_foundation": False,
              "admission_check_scope": "Lean hasSorry diagnostics plus sorryAx checks of persisted declarations "
                                       "in each compiled module. Explicitly suppressed anonymous examples "
                                       "do not persist and are outside the imported-module audit."}
    project, env = None, None
    home = Path(os.environ.get("CASCADE_HOME", Path.home() / ".cascade")).expanduser().resolve()
    out = args.json_out or home / "research-report.json"
    try:
        repo = args.repo.resolve()
        report.update(plan(repo, args.base, args.file, args.foundation, args.historical, args.full))
        if args.github_output:
            with args.github_output.open("a") as f:
                f.write(f"needs_check={str(report['needs_check']).lower()}\ncache_key={report['source']['cache_key']}\n"
                        f"foundation={report['foundation']}\nfoundation_dir={report['source']['work_root']}\n")
        if args.command == "check" and report["needs_check"]:
            logs = out.parent / (out.stem + "-logs")
            logs.mkdir(parents=True, exist_ok=True)
            print(f"Verifying/preparing {report['foundation']} at {report['source']['archive_sha256']}", flush=True)
            project, env, foundation_evidence = prepare_foundation(repo, report["source"], home, args.full, args.bundle)
            report["foundation_verification"] = foundation_evidence
            report["compiler_controls"] = compiler_control(project, env, logs)
            available = {p for p in git(repo, "ls-files", "--cached", "--others", "--exclude-standard").splitlines()
                         if p.endswith(".lean") and p.startswith(("COMMISSIONS/", "RESEARCH/")) and (repo / p).is_file()}
            report["compiled"] = []
            report["inverted_controls"] = []
            for target in report["targets"]:
                if Path(target).stem.endswith("_INVERTED"):
                    print(f"Checking inverted control {target} (must fail at its #guard)", flush=True)
                    report["inverted_controls"].append(inverted_control(repo, target, available, project, env, logs))
                    continue
                print(f"Elaborating {target}", flush=True)
                compile_target(repo, target, available, project, env, logs, report["compiled"])
            report["research_verification"] = "fresh elaboration of exactly the listed modules; inherited foundation/dependency builds may be cached"
        elif args.command == "check":
            report["research_verification"] = "skipped: no affected research Lean modules; no runtime provisioned"
        report["ok"] = True
    except (Refused, OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
        report["error"] = str(e)
    finally:
        # A failed experiment must not discard a sound foundation build. Conversely,
        # never cache a merely partial preparation or a source tree changed by the run.
        if project is not None:
            try:
                report["foundation_recheck"] = recheck_foundation(project, report["source"], env)
                report["verified_foundation"] = True
            except (Refused, OSError, ValueError, KeyError, subprocess.SubprocessError) as e:
                report["ok"] = False
                report["foundation_recheck_error"] = str(e)
        if args.github_output:
            with args.github_output.open("a") as f:
                f.write(f"verified_foundation={str(report['verified_foundation']).lower()}\n")
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a") as f:
            f.write("## Research Lean\n\n" + ("Passed" if report["ok"] else "Failed") + ": " + report["research_verification"] + "\n\n")
            f.write("```json\n" + json.dumps(report, indent=2)[:50000] + "\n```\n")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
