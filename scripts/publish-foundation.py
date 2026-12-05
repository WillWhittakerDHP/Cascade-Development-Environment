#!/usr/bin/env python3
"""Build, check and pin a Cascade foundation's CascadeRuntime bundle from its staged lock and source archive.

    publish-foundation.py ID ARCHIVE STAGED_LOCK OUT TAG

Release job only (.github/workflows/foundation-publish.yml, on a hosted runner, which may reach the official Lean
release, Lake's pinned package fetch and Mathlib's cache). Generalizes the N-r2 job (b3c4b67), which could reuse
CascadeRuntime 1.0.0's Lean, package and Mathlib artifacts; a foundation on a new toolchain needs all of them, built here:

  1. extract ARCHIVE (its digest must equal the lock's) and verify every native file against the lock (check_project);
  2. `cascade-runtime --lock L --network provision` (full): the official Lean archive (digest from the lock), the
     pinned packages, Mathlib's cache, and a FRESH compile of the foundation (no n-build exists yet, so its proofs
     are kernel-checked in this run); then `lake build cascade-docs` (Docs is a closure root);
  3. `lake check` (Lean's own kernel replay of the export) when bwrap is available, recorded in the receipt;
  4. `pack` every kind (lean, deps-src, mathlib-cache, deps-native, closure, n-build); `smoke`;
  5. pin: the artifacts' digests and origin (this repository, TAG) into OUT/ID.json, the lock's Mathlib cache-file
     count, BUNDLE.json's lock digest, foundation id and profiles (the closure inventory read from the packed files),
     and FOUNDATION_RECEIPT.json (source, generating commit, every step's outcome, digests).

It publishes no protected data and changes no mathematical source. Registration (VERSIONS.json) is a separate,
reviewed PR that copies OUT/ID.json into CascadeRuntime/locks/ and records the digests printed at the end.
"""
import hashlib, json, os, shutil, subprocess, sys, tarfile, time, urllib.request, zipfile
from pathlib import Path

fid, archive, staged, out, tag = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), \
    Path(sys.argv[4]).resolve(), sys.argv[5]
repo = Path(__file__).resolve().parents[1]
REPO = os.environ.get("GITHUB_REPOSITORY", "WillWhittakerDHP/Cascade-Development-Environment")
home = Path(os.environ["CASCADE_HOME"]).resolve()
rt_home = home / "runtime-home"
kit = repo / "CascadeRuntime/runtime/cascade_runtime.py"
out.mkdir(parents=True, exist_ok=True)
steps = {}


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def step(name, argv, cwd=None, env=None, check=True, timeout=None):
    t0 = time.time()
    print(f"::group::{name}", flush=True)
    p = subprocess.run([str(a) for a in argv], cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
    print(p.stdout[-20000:], flush=True); print(p.stderr[-20000:], file=sys.stderr, flush=True)
    print("::endgroup::", flush=True)
    steps[name] = {"argv": [str(a) for a in argv], "exit": p.returncode, "secs": round(time.time() - t0, 1),
                   "tail": (p.stdout + p.stderr)[-3000:]}
    if check and p.returncode:
        (out / "FAILED_STEPS.json").write_text(json.dumps(steps, indent=1))
        raise SystemExit(f"{name} failed (exit {p.returncode})")
    return p


lock_path = out / f"{fid}.json"
shutil.copyfile(staged, lock_path)
lock = json.loads(lock_path.read_text())
if sha(archive) != lock["n"]["archive_sha256"]:
    raise SystemExit("archive digest differs from the lock's n.archive_sha256")
src = home / "src" / fid
if src.exists():
    shutil.rmtree(src)
src.mkdir(parents=True)
with zipfile.ZipFile(archive) as z:
    if any(Path(i.filename).is_absolute() or ".." in Path(i.filename).parts for i in z.infolist()):
        raise SystemExit("unsafe archive path")
    z.extractall(src)
proj = src / lock["n"]["lean_dir"]
env = dict(os.environ, CASCADE_RUNTIME_HOME=str(rt_home), PYTHONDONTWRITEBYTECODE="1")
env.pop("CASCADE_FOUNDATION", None)
rt = [sys.executable, "-I", "-B", kit, "--lock", lock_path, "--home", rt_home]

# 1-2: verify the source against the lock, provision everything from official sources, compile fresh
step("provision", [*rt, "--network", "provision", "--project", proj], env=env, timeout=4 * 3600)
lean_bin = rt_home / "toolchains" / lock["lean"]["dist_name"] / "bin"
benv = dict(env, PATH=f"{lean_bin}:{env['PATH']}")
benv.pop("LEAN_PATH", None)
step("lake build cascade-docs", ["lake", "build", "cascade-docs"], cwd=proj, env=benv, timeout=3600)

# 3: Lean's own checking, when the runner can sandbox it (bwrap); recorded either way
if shutil.which("bwrap"):
    step("lake check", ["lake", "check"], cwd=proj, env=benv, check=False, timeout=3 * 3600)
else:
    steps["lake check"] = {"skipped": "bwrap not available on this runner"}

# 4: the official Lean archive for the `lean` artifact (digest from the lock), then pack and smoke
lean_archive = home / lock["lean"]["official_file"]
if not lean_archive.exists() or sha(lean_archive) != lock["lean"]["official_sha256"]:
    with urllib.request.urlopen(lock["lean"]["official_url"], timeout=1800) as r, open(lean_archive, "wb") as f:
        shutil.copyfileobj(r, f)
if sha(lean_archive) != lock["lean"]["official_sha256"]:
    raise SystemExit("official Lean archive digest differs from the lock")
lock["lean"]["official_bytes"] = lean_archive.stat().st_size
cache_dir = rt_home / "mathlib-cache" / lock["mathlib"]["rev"]
lock["mathlib"]["cache_files"] = len(list(cache_dir.glob("*.ltar")))
lock_path.write_text(json.dumps(lock, indent=1))       # cache_files is read by pack's consumers; set before packing
step("pack", [*rt, "pack", "--project", proj, "--out", out, "--lean-archive", lean_archive, "--cache-dir", cache_dir],
     env=env, timeout=2 * 3600)
step("smoke", [*rt, "smoke", "--project", proj], env=env, timeout=3600)

# 5: pin
bundle = json.loads((out / "BUNDLE.json").read_text())
for k in bundle["artifacts"]:
    bundle["artifacts"][k]["origin"] = {"repository": REPO, "tag": tag}
(out / "BUNDLE.json").write_text(json.dumps(bundle, indent=1))
step("pin", [*rt, "pin", out], env=env)
lock = json.loads(lock_path.read_text())
for k in lock["artifacts"]:
    lock["artifacts"][k]["origin"] = {"repository": REPO, "tag": tag}
lock["note"] = (f"{fid} source profile (Lean {lock['lean']['version']}, Mathlib {lock['mathlib']['rev'][:8]}); artifact bytes "
                f"built from the exact source by scripts/publish-foundation.py in release {tag}.")
lock_path.write_text(json.dumps(lock, indent=1))
cl = bundle["artifacts"]["closure"]
parts = cl.get("parts") or [cl["file"]]
whole = out / "closure-whole.tmp"
with whole.open("wb") as dst:
    for part in parts:
        with (out / part).open("rb") as s:
            shutil.copyfileobj(s, dst)
with tarfile.open(whole, "r:*") as t:
    modules = sorted({n.split("/lib/lean/", 1)[1][:-6].replace("/", ".") for n in t.getnames()
                      if "/lib/lean/" in n and n.endswith(".olean")})
whole.unlink()
bundle.update(runtime="CascadeRuntime-1.1.0", foundation=fid, runtime_lock_sha256=sha(lock_path),
              profiles={"minimal": {"compiled_modules": modules, "complete_inventory": True,
                                    "kind": "native dependency closure"},
                        "full": {"kind": "pinned Mathlib cache"}})
(out / "BUNDLE.json").write_text(json.dumps(bundle, indent=1) + "\n")
sys.path.insert(0, str(repo / "scripts"))
import foundation as F  # noqa: E402
receipt = {"foundation": fid, "source": {"archive": archive.name, **lock["n"]}, "release_tag": tag,
           "generating_commit": os.environ.get("GITHUB_SHA"), "generator": "scripts/publish-foundation.py",
           "steps": steps, "lock_sha256": sha(lock_path), "bundle_json_sha256": sha(out / "BUNDLE.json"),
           "build_key": F.build_key_from_lock(lock), "artifacts": bundle["artifacts"], "closure_modules": len(modules),
           "verification": "the foundation compiled fresh from the exact source in this job (kernel-checked); "
                           "lake check as recorded in steps; artifacts are the bytes of that build"}
(out / "FOUNDATION_RECEIPT.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({k: receipt[k] for k in ("lock_sha256", "bundle_json_sha256", "build_key", "closure_modules")}
                 | {"lake_check": steps["lake check"].get("exit", steps["lake check"].get("skipped"))}, indent=1))
