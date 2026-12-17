"""Locate and verify the selected Cascade foundation's source and the Lean toolchain; set up a scratch build.

The foundation (original N, adopted N-r2, ...) comes from `foundation.current()`.  Its archive is never written to.
`setup` extracts it into a scratch directory bound to its identity
(`$CASCADELAB_WORK/foundations/<id>-<manifest16>/`), verifies all native files against the exact manifest, and
(optionally) builds it.  `verify_n` re-checks the scratch copy's native bytes (use before and after runs).
Historical name: functions keep `n_` in their names; they serve whichever foundation is selected.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
import zipfile
from pathlib import Path

from . import LAB_ID, LEAN_COMMIT, LEAN_VERSION, MATHLIB_REV
from . import foundation

LAB_ROOT = Path(__file__).resolve().parent.parent


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def work_dir():
    """$CASCADELAB_WORK; in the repository otherwise $CASCADE_HOME/lab-work (as scripts/env.sh); standalone: ./work."""
    return foundation.work_dir()


def n_root():
    """Scratch copy of the selected foundation (the directory containing NATIVE/ and NATIVE_MANIFEST.sha256).
    $CASCADELAB_N overrides the LOCATION only: whatever is there must still verify as the selected foundation."""
    r = os.environ.get("CASCADELAB_N")
    return Path(r).resolve() if r else foundation.default_root()


def server_build():
    """Inside a research-server job the active release's COMPILED foundation is mounted at $CASCADE_FOUNDATION (a path)
    with $CASCADE_BUILD_ID naming it. It is the Lean project of the selected foundation only when that build's release
    has the selected foundation as its source; an explicit other foundation (e.g. --foundation N) never borrows it."""
    p, bid = foundation.SERVER_FOUNDATION_PATH, os.environ.get("CASCADE_BUILD_ID", "")
    if "/" not in p or not bid or os.environ.get("CASCADELAB_N") or not (Path(p) / "lakefile.lean").exists() and \
            not (Path(p) / "lakefile.toml").exists():
        return None
    try:
        fnd = foundation.resolver()
        v = fnd.load(foundation.repo()) if fnd else None
        rel = bid.split("+", 1)[0]
        src = v["cascade"]["releases"][rel]["source"] if v else None
    except Exception:
        return None
    return Path(p) if src and src == foundation.current()["id"] else None


def expected_lean():
    """The exact Lean (version, commit) and Mathlib revision this Lab run must use: the toolchain of the foundation it is
    working with, never a fixed one (1.2.2). In a server job, the registered toolchain of the mounted build
    ($CASCADE_BUILD_ID in VERSIONS.json); otherwise the selected foundation's runtime lock; a standalone Lab (or a
    foundation without a lock) keeps the Lab's own pins for original N. Anything else is still refused."""
    if "expected" in _LEAN_OK:
        return _LEAN_OK["expected"]
    exp = {"version": LEAN_VERSION, "commit": LEAN_COMMIT, "mathlib": MATHLIB_REV, "from": "Lab pins (original N)"}
    try:
        fnd = foundation.resolver()
        v = fnd.load(foundation.repo()) if fnd else None
        if v and server_build():
            bid = os.environ["CASCADE_BUILD_ID"]           # e.g. 1.0.0+lean4.35.0-9c03b669… (registered name + server hash)
            b = v["cascade"]["builds"][bid if bid in v["cascade"]["builds"] else bid.rsplit("-", 1)[0]]
            t = v["toolchains"][b["toolchain"]]
            exp = {"version": t["elan"].split(":v", 1)[1], "commit": t["lean_commit"], "mathlib": b["mathlib_rev"],
                   "from": f"server build {os.environ['CASCADE_BUILD_ID']}"}
        else:
            lp = foundation.current().get("lock_path")
            if lp and Path(lp).is_file():
                lk = json.loads(Path(lp).read_text())
                exp = {"version": lk["lean"]["version"], "commit": lk["lean"]["commit"], "mathlib": lk["mathlib"]["rev"],
                       "from": f"runtime lock of {foundation.current()['id']}"}
    except Exception:
        pass
    _LEAN_OK["expected"] = exp
    return exp


def n_lean_dir():
    b = server_build()
    return b if b else n_root() / "NATIVE" / "LEAN"


_LEAN_OK = {}


def _is_pinned_lean(d):
    if d not in _LEAN_OK:
        try:
            out = subprocess.run([str(Path(d) / "lean"), "--version"], capture_output=True, text=True, timeout=60).stdout
            g = subprocess.run([str(Path(d) / "lean"), "--githash"], capture_output=True, text=True, timeout=60).stdout.strip()
            k = subprocess.run([str(Path(d) / "lake"), "--version"], capture_output=True, text=True, timeout=60).stdout
            e = expected_lean()
            _LEAN_OK[d] = f"version {e['version']}," in out and g == e["commit"] and f"(Lean version {e['version']})" in k
        except Exception:
            _LEAN_OK[d] = False
    return _LEAN_OK[d]


def runtime_home():
    h = os.environ.get("CASCADE_RUNTIME_HOME")
    if not h and foundation.resolver() is not None:   # in the repository: the same place scripts/env.sh names
        h = str(foundation.resolver().cascade_home() / "runtime-home")
    if not h:
        h = str(Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local" / "share") / "cascade-runtime")
    return Path(h)


def lean_bin_dir():
    """Directory holding `lean` and `lake` of exactly the expected Lean (expected_lean()), or None (any other is refused).
    Order: $CASCADELAB_LEAN_BIN (exclusive if set) · PATH · the CascadeRuntime home toolchain."""
    b = os.environ.get("CASCADELAB_LEAN_BIN")
    cands = [b] if b else [d for d in os.environ.get("PATH", "").split(os.pathsep) if d] + \
        [str(runtime_home() / "toolchains" / f"lean-{expected_lean()['version']}-linux" / "bin")]
    for d in cands:
        if (Path(d) / "lake").exists() and (Path(d) / "lean").exists() and _is_pinned_lean(d):
            return Path(d)
    return None


def tool_env():
    env = dict(os.environ)
    # N's manifest includes tools/__pycache__/*.pyc; running N's Python tools would rewrite them and
    # change manifested bytes (observed in CL-01).  NOTE: `python3 -I` ignores PYTHON* variables, so
    # this variable alone does not protect -I invocations; the Lab also passes `-B` explicitly.
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    b = lean_bin_dir()
    if b:
        env["PATH"] = str(b) + os.pathsep + env.get("PATH", "")
    return env


def lean_version():
    b = lean_bin_dir()
    if not b:
        e = expected_lean()
        return (f"no Lean {e['version']} at commit {e['commit'][:12]} ({e['from']}) with its Lake found (CASCADELAB_LEAN_BIN, PATH or the "
                "CascadeRuntime home); a candidate with another version, commit or Lake is refused, never used")
    try:
        out = subprocess.run([str(b / "lean"), "--version"], capture_output=True, text=True, timeout=60)
        g = subprocess.run([str(b / "lean"), "--githash"], capture_output=True, text=True, timeout=60).stdout.strip()
        return out.stdout.strip() + ("" if g == expected_lean()["commit"] else f" [COMMIT MISMATCH: {g}]")
    except Exception as e:  # environment error, not a mathematical fact
        return f"error: {e}"


def verify_archive(path):
    c = foundation.current()
    got = sha256_file(path) if Path(path).is_file() else None
    return {"foundation": c["id"], "path": str(path), "sha256": got, "expected": c["archive_sha256"],
            "ok": got == c["archive_sha256"]}


def verify_n(root=None):
    """Check every native file of a scratch copy against the SELECTED foundation's exact manifest (byte identity)."""
    c = foundation.current()
    root = Path(root) if root else n_root()
    man = root / "NATIVE_MANIFEST.sha256"
    res = {"foundation": c["id"], "root": str(root), "manifest": str(man), "ok": False, "checked": 0, "bad": [],
           "missing": []}
    if not man.exists():
        res["error"] = "manifest missing"
        return res
    res["manifest_sha256"] = sha256_file(man)
    if res["manifest_sha256"] != c["native_manifest_sha256"]:
        res["error"] = (f"manifest digest differs from the exact {c['id']} manifest "
                        f"({c['native_manifest_sha256'][:16]}…): a different source; select its foundation")
        return res
    for line in man.read_text().splitlines():
        if not line.strip():
            continue
        digest, rel = line.split(None, 1)
        rel = rel.lstrip("*").strip()
        p = root / "NATIVE" / rel
        if not p.exists():
            res["missing"].append(rel)
            continue
        if sha256_file(p) != digest:
            res["bad"].append(rel)
        res["checked"] += 1
    listed = {ln.split(None, 1)[1].lstrip("*").strip().removeprefix("./") for ln in man.read_text().splitlines() if ln.strip()}
    res["unlisted"] = unlisted_files(root / "NATIVE", listed)
    res["ok"] = (not res["bad"] and not res["missing"] and not res["unlisted"] and res["checked"] == c["native_files"])
    return res


BUILD_DIRS = ("LEAN/.lake/", "BENCH/.lake/")


def unlisted_files(native, listed):
    """Files under NATIVE/ that the manifest does not list (CL-02 critique I1: an unlisted lakefile.lean or a
    shadowing module would be loaded by Lake/Lean while the listed bytes still verify).  Build output dirs
    (`LEAN/.lake/`, `BENCH/.lake/`) are excluded; anything else unlisted fails verification."""
    out = []
    native = Path(native)
    for dp, dns, fns in os.walk(native):
        rel = Path(dp).relative_to(native).as_posix()
        if rel in ("LEAN", "BENCH"):
            dns[:] = [d for d in dns if d != ".lake"]          # build output dirs are not walked
        for f in fns + [d for d in dns if (Path(dp) / d).is_symlink()]:
            r = f if rel == "." else f"{rel}/{f}"
            if r not in listed:
                out.append(r)
    return sorted(out)


def setup(archive=None, build=False, log=None):
    """Extract the selected foundation's exact archive into its scratch root (if absent), verify, optionally build."""
    archive = Path(archive) if archive else Path(foundation.current()["archive_path"])
    report = {"lab": LAB_ID, "foundation": foundation.identity(), "archive": verify_archive(archive)}
    if not report["archive"]["ok"]:
        report["error"] = "archive digest mismatch; refusing to set up"
        return report
    root = n_root()
    if not (root / "NATIVE_MANIFEST.sha256").exists():
        root.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(archive) as z:
            if any(Path(i.filename).is_absolute() or ".." in Path(i.filename).parts for i in z.infolist()):
                report["error"] = "unsafe path in archive; refusing to extract"
                return report
            z.extractall(root)
    report["verify_before_build"] = verify_n(root)
    report["lean"] = lean_version()
    if build:
        if not lean_bin_dir():
            report["build"] = {"status": "unperformed", "why": "no lean/lake found (set CASCADELAB_LEAN_BIN)"}
            return report
        steps = [["lake", "exe", "cache", "get"], ["lake", "build"]]
        report["build"] = []
        for cmd in steps:
            t0 = time.time()
            p = subprocess.run(cmd, cwd=n_lean_dir(), env=tool_env(), capture_output=True, text=True)
            report["build"].append({"cmd": cmd, "exit": p.returncode, "secs": round(time.time() - t0, 1),
                                    "stdout_tail": p.stdout[-2000:], "stderr_tail": p.stderr[-2000:]})
            if p.returncode != 0:
                break
        report["verify_after_build"] = verify_n(root)
    return report


def in_server_job():
    """True inside a research-server job (cascade-job sets $CASCADE_BUILD_ID to the workspace's pinned build)."""
    return bool(os.environ.get("CASCADE_BUILD_ID"))


def ensure_scratch():
    """Extract and verify the selected foundation's scratch copy if it is missing (CascadeLab 1.3.0).

    A fresh research-server workspace has the compiled foundation mounted but no scratch source, and the byte checks,
    the directory and the worked traces read the scratch source.  This makes the copy from the foundation's exact
    archive (in the repository checkout) and verifies every native file.  It never overwrites an existing copy, never
    builds, and reports rather than repairs a copy that does not verify.  Returns None when nothing was needed."""
    if (n_root() / "NATIVE_MANIFEST.sha256").exists():
        return None
    arc = Path(foundation.current()["archive_path"])
    if not arc.is_file():
        return {"ok": False, "error": f"scratch source missing and the foundation archive is not here: {arc}"}
    r = setup(arc, build=False)
    v = r.get("verify_before_build") or {}
    return {"ok": bool(v.get("ok")), "extracted": str(n_root()), "checked": v.get("checked"), "error": r.get("error"),
            "bad": v.get("bad", [])[:20], "missing": v.get("missing", [])[:20], "unlisted": v.get("unlisted", [])[:20]}


def status():
    exe = n_lean_dir() / ".lake" / "build" / "bin" / "cascade"
    c = foundation.current()
    return {
        "lab": LAB_ID,
        "foundation": {"id": c["id"], "label": c["label"], "standing": c.get("standing"),
                       "selected_by": c["selected_by"], "adopted": c.get("adopted"),
                       "archive_sha256": c["archive_sha256"], "native_manifest_sha256": c["native_manifest_sha256"],
                       "runtime_lock": c.get("lock_path"), "build_key": c.get("build_key")},
        "lab_root": str(LAB_ROOT),
        "work": str(work_dir()),
        "n_root": str(n_root()),
        "n_present": (n_root() / "NATIVE_MANIFEST.sha256").exists(),
        "lean_project": str(n_lean_dir()),
        "server_build": os.environ.get("CASCADE_BUILD_ID") if server_build() else None,
        "n_built_cli": exe.exists(),
        "lean_bin": str(lean_bin_dir()) if lean_bin_dir() else None,
        "lean_version": lean_version(),
        "expected_lean": expected_lean()["version"],
        "expected_lean_commit": expected_lean()["commit"],
        "expected_lean_from": expected_lean()["from"],
        "expected_mathlib": expected_lean()["mathlib"],
        "python": sys.version.split()[0],
    }


def cascade_exe():
    return n_lean_dir() / ".lake" / "build" / "bin" / "cascade"


if __name__ == "__main__":
    print(json.dumps(status(), indent=1))


MANIFEST_EXCLUDE = ("work/", "__pycache__", "MANIFEST.sha256", ".pyc", "receipts/", "contracts/",
                    "/runs/", "/witnesses/")   # receipts, contract reviews and trial runs/witnesses are evidence, not Lab source


def lab_files(root=None):
    root = Path(root) if root else LAB_ROOT
    out = []
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root).as_posix()
        if p.is_file() and not any(x in rel for x in MANIFEST_EXCLUDE):
            out.append(rel)
    return out


def write_lab_manifest(root=None):
    root = Path(root) if root else LAB_ROOT
    lines = [f"{sha256_file(root / rel)}  {rel}" for rel in lab_files(root)]
    (root / "MANIFEST.sha256").write_text("\n".join(lines) + "\n")
    return len(lines)


BANK_ARCHIVE_NAME = "Cascade_Gen9_Case_Bank_Companion.zip"
PROTECTED_INPUTS = ("INPUTS/Cascade_Gen9_Case_Bank_Companion.zip", "INPUTS/KNOWN_PRIOR_DRAW_METADATA.json",
                    "docs/logs/bank_LEDGER_real_working_copy.json")   # narratives / exposure records


def verify_lab(root=None):
    root = Path(root) if root else LAB_ROOT
    man = root / "MANIFEST.sha256"
    if not man.exists():
        return {"ok": False, "error": "no MANIFEST.sha256"}
    want = {}
    for line in man.read_text().splitlines():
        if line.strip():
            d, rel = line.split(None, 1)
            want[rel.strip()] = d
    have = set(lab_files(root))
    # CL-03: the bank companion (narratives) and exposure records may be withheld from broadly shared copies (e.g. the
    # private repository); its absence is reported, never accepted silently, and a present copy must match.
    protected_absent = [r for r in PROTECTED_INPUTS if r in want and r not in have]
    for r in protected_absent:
        want.pop(r)
    pyc = sorted(p.relative_to(root).as_posix() for p in root.rglob("*.pyc") if "work/" not in p.relative_to(root).as_posix())
    changed = [r for r in want if r in have and sha256_file(root / r) != want[r]]
    missing = [r for r in want if r not in have]
    extra = sorted(have - set(want))
    ok = not (changed or missing or extra or pyc)
    return {"ok": ok, "files": len(want), "changed": changed, "missing": missing, "unlisted": extra, "bytecode": pyc,
            "protected_inputs_absent": protected_absent,
            "hint": None if ok else "sources differ from MANIFEST.sha256: if the change is intended, run "
                                    "python3 -c 'from cascadelab.env import write_lab_manifest; write_lab_manifest()'"}
