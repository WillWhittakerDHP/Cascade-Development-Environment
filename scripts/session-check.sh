#!/usr/bin/env bash
# Session-start check (SessionStart hook; also run by hand).  Fast (<15 s), read-only, compact.  Confirms that the
# installed runtime, scratch N and directory index are bound to the sources THIS checkout selects (VERSIONS.json).
# Anything stale or missing is reported with the command that fixes it — nothing is silently reused or substituted.
set -uo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"; . "$repo/scripts/env.sh"
[ -n "${CLAUDE_ENV_FILE:-}" ] && { echo "source '$repo/scripts/env.sh'" >> "$CLAUDE_ENV_FILE"; } 2>/dev/null
python3 -I -B - "$repo" <<'PY'
import json, os, subprocess, sys, hashlib, pathlib
repo = pathlib.Path(sys.argv[1]); v = json.load(open(repo / "VERSIONS.json")); H = pathlib.Path(os.environ["CASCADE_HOME"])
out, todo = {}, []
def run(*a):
    p = subprocess.run(a, capture_output=True, text=True, env=os.environ); return p.returncode, p.stdout
z = repo / v["source"]["archive"]
out["source_archive"] = "ok" if hashlib.sha256(z.read_bytes()).hexdigest() == v["source"]["archive_sha256"] else "MISMATCH"
st = H / "SETUP_STATUS.json"; out["setup"] = json.loads(st.read_text()) if st.exists() else "no cloud setup record (normal for a local or hand-provisioned session)"
lab = [sys.executable, "-I", "-B", str(repo / "CascadeLab/bin/cascadelab")]
rc, _ = run(*lab, "verify-lab"); out["lab_sources"] = "ok" if rc == 0 else "CHANGED (run `cascadelab verify-lab`)"
nroot = pathlib.Path(os.environ["CASCADELAB_WORK"]) / "N"
if (nroot / "NATIVE_MANIFEST.sha256").exists():
    m = hashlib.sha256((nroot / "NATIVE_MANIFEST.sha256").read_bytes()).hexdigest()
    out["scratch_N"] = "selected N" if m == v["source"]["native_manifest_sha256"] else f"DIFFERENT N ({m[:12]}…): re-provision"
    rc, s = run(str(repo / "CascadeRuntime/bin/cascade-runtime"), "status", "--project", str(nroot / "NATIVE/LEAN"))
    try:
        s = json.loads(s); k = (s.get("n_cache_stamp") or {}).get("key_inputs", {})
        ok = s["lean"]["ok"] and s["lean"]["githash"] == v["runtime"]["lean_commit"] and \
             k.get("n_manifest_sha256") == v["source"]["native_manifest_sha256"] and all(x == "ok" for x in s["packages"].values())
        out["runtime"] = "ok: Lean " + s["lean"]["githash"][:12] + ", pins ok, N build key " + (s["n_cache_stamp"] or {}).get("key", "?")[:16] if ok \
            else "NOT BOUND to the selected N/toolchain: run scripts/provision-session.sh"
    except Exception as e:  # noqa: BLE001
        out["runtime"] = f"unavailable ({type(e).__name__}): run scripts/provision-session.sh"
    rc, s = run(*lab, "dir", "check"); out["directory"] = "fresh (index bound to the selected N)" if rc == 0 else "stale or missing: `cascadelab dir build`"
else:
    out["scratch_N"] = "absent"; todo.append("scripts/provision-session.sh   (≈1–2 min: verified minimal runtime + N)")
print("CASCADE SESSION CHECK " + json.dumps(out, ensure_ascii=False))
for t in todo: print("  next: " + t)
print("  cases: no case-bank state lives here; restore the authoritative ledger snapshot you were given (ledger/README.md)")
PY
exit 0
