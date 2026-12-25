#!/usr/bin/env python3
"""Freshly elaborate named Lean files against an exactly identified foundation.

Files are checked against the ADOPTED foundation recorded in VERSIONS.json (resolved by scripts/foundation.py; an
ambient $CASCADE_FOUNDATION does not redirect it).  `--foundation ID` checks against another registered foundation
explicitly.  The server's sandboxed elaborator and its
foundation builds import this file.  The corpus as a whole is built and compared by CascadeMemory/consolidation.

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
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile


class Refused(Exception):
    pass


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


def selected_source(repo, name=None, full=False):
    """The foundation the files are checked against.  `name=None`: the source of this checkout's
    VERSIONS.json cascade.active_release (deliberately not $CASCADE_FOUNDATION: an ambient override must not redirect a check)."""
    try:
        versions = F.load(repo)
        ctx = F.resolve(name or F.adopted_id(versions), repo, versions)
    except F.FoundationError as e:
        raise Refused(str(e))
    source = {k: ctx[k] for k in ("id", "label", "standing", "receipt", "archive", "archive_sha256",
                                  "native_manifest_sha256", "native_files", "build_key", "lock", "lock_sha256",
                                  "release", "bundle_json_sha256", "work_root", "bundle_dir")}
    source["selected_by"] = "explicit --foundation" if name else "VERSIONS.json active_release"
    source["profile"] = "full" if full else "minimal"
    source["cache_key"] = hashlib.sha256(json.dumps({
        "source": source["archive_sha256"], "build": source["build_key"], "lean": ctx["lean_commit"],
        "bundle": source["bundle_json_sha256"], "lock": source["lock_sha256"],
        "profile": source["profile"],
    }, sort_keys=True).encode()).hexdigest()
    return source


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


def lean_files(repo):
    return {p for p in git(repo, "ls-files", "--cached", "--others", "--exclude-standard").splitlines()
            if p.endswith(".lean") and (repo / p).is_file()}


def plan(repo, files, foundation=None, full=False):
    available = lean_files(repo)
    if not files:
        raise Refused("Name the files to check with --file.")
    for p in files:
        if Path(p).is_absolute() or ".." in Path(p).parts or p not in available:
            raise Refused(f"File is missing, outside the checkout, or not Lean: {p}")
    source = selected_source(repo, foundation, full)
    return {"checked_out_commit": git(repo, "rev-parse", "HEAD").strip(), "foundation": source["id"], "source": source,
            "targets": sorted(set(files)),
            "scope": "The named files; their local dependencies are freshly elaborated too."}


def verify_source(source_dir, source):
    manifest = source_dir / "NATIVE_MANIFEST.sha256"
    if not manifest.is_file() or digest(manifest) != source["native_manifest_sha256"]:
        raise Refused("Foundation native manifest does not match the selected source.")
    rows = [line.split(None, 1) for line in manifest.read_text().splitlines() if line.strip()]
    if len(rows) != source["native_files"]:
        raise Refused("Foundation native file count differs from the selected source.")
    native = source_dir / "NATIVE"
    alone = native.is_dir() and os.listdir(native) == ["LEAN"]      # as extracted for use: checked against the LEAN/ rows
    listed = set()
    for expected, rel in rows:
        rel = rel.lstrip("*").removeprefix("./")
        if alone and not rel.startswith("LEAN/"):
            continue
        if Path(rel).is_absolute() or ".." in Path(rel).parts:
            raise Refused("Unsafe native manifest path.")
        p = source_dir / "NATIVE" / rel
        listed.add(rel)
        if not p.is_file() or p.is_symlink() or digest(p) != expected:
            raise Refused(f"Foundation source mismatch: {rel}")
    for directory, dirs, names in os.walk(native):
        rel_dir = Path(directory).relative_to(native)
        if rel_dir.as_posix() in ("LEAN", "BENCH"):
            dirs[:] = [d for d in dirs if d != ".lake"]
        for name in names + [d for d in dirs if (Path(directory) / d).is_symlink()]:
            rel = (rel_dir / name).as_posix()
            if rel not in listed:
                raise Refused(f"Unlisted file in foundation source: {rel}")


def lean_alone(root):
    """Remove what a foundation's archive ships beside its Lean, as CascadeLab's `setup` does."""
    for p in (root / "NATIVE").iterdir():
        if p.name != "LEAN":
            shutil.rmtree(p) if p.is_dir() and not p.is_symlink() else p.unlink()


def extract_source(archive, root, source):
    """Extract the exact archive once (atomically), verify every file of it as the selected source, and keep its Lean
    and the manifest at `root`."""
    if not root.exists():
        root.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root.parent, prefix=".extract-") as tmp:
            with zipfile.ZipFile(archive) as z:
                if any(Path(x.filename).is_absolute() or ".." in Path(x.filename).parts for x in z.infolist()):
                    raise Refused("Unsafe foundation archive path.")
                z.extractall(tmp)
            verify_source(Path(tmp), source)
            lean_alone(Path(tmp))
            Path(tmp).rename(root)
    else:
        lean_alone(root)
    verify_source(root, source)


def runtime_cmd(repo, source):
    """The runtime that serves this source: the current kit with the foundation's registered lock."""
    return [sys.executable, "-I", "-B", repo / "CascadeRuntime/runtime/cascade_runtime.py", "--lock", repo / source["lock"]]


def prepare_foundation(repo, source, home, full=False, bundle=None):
    archive = repo / source["archive"]
    if not archive.is_file() or digest(archive) != source["archive_sha256"]:
        raise Refused("Foundation archive digest does not match the explicit source pin.")
    if digest(repo / source["lock"]) != source["lock_sha256"]:
        raise Refused(f"Runtime lock {source['lock']} differs from its VERSIONS.json digest.")
    root = Path(source["work_root"])        # shared with session setup and CascadeLab
    extract_source(archive, root, source)
    project = root / "NATIVE/LEAN"
    rt = runtime_cmd(repo, source)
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
    covered = have == "full" or (have == "minimal" and not full)
    reuse = verification.returncode == 0 and covered
    foundation_kind = "verified existing foundation build reused; no fresh foundation proof replay"
    if not reuse:
        bundle = Path(bundle or os.environ.get("CASCADE_BUNDLE") or source["bundle_dir"])
        # Reuses any artifact already present and verified; fetches only what is missing.
        run([repo / "scripts/fetch-runtime.sh", "--foundation", source["id"], "--full" if full else "--minimal", bundle],
            env=env)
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


def compile_target(repo, target, available, project, env, report_dir, rows=None, replay_kernels=(), compiled=None):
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
        if compiled:                # the caller reads the accepted modules before they are removed
            compiled(stage, modules)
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
    ap.add_argument("--file", action="append", default=[], help="Explicit repository-relative Lean entry point (repeatable)")
    ap.add_argument("--foundation", help="Explicit registered foundation (scripts/foundation.py list); "
                                         "by default the source of VERSIONS.json active_release")
    ap.add_argument("--full", action="store_true", help="Use the full pinned Mathlib cache for imports beyond the minimal "
                                                        "closure (an already full foundation is reused, not reinstalled)")
    ap.add_argument("--bundle", type=Path)
    ap.add_argument("--json-out", type=Path)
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
        report.update(plan(repo, args.file, args.foundation, args.full))
        if args.command == "check":
            logs = out.parent / (out.stem + "-logs")
            logs.mkdir(parents=True, exist_ok=True)
            print(f"Verifying/preparing {report['foundation']} at {report['source']['archive_sha256']}", flush=True)
            project, env, foundation_evidence = prepare_foundation(repo, report["source"], home, args.full, args.bundle)
            report["foundation_verification"] = foundation_evidence
            report["compiler_controls"] = compiler_control(project, env, logs)
            available = lean_files(repo)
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
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
