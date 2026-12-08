#!/usr/bin/env bash
# Session readiness (SessionStart hook; also run by hand).  Fast, read-only, compact.
#   scripts/session-check.sh [--foundation ID] [--strict] [--json]
# Answers one question: is this session ready to work on the selected foundation (the source of VERSIONS.json `cascade.active_release` unless
# --foundation names another registered one)?  It checks that the source archive, scratch source, runtime (Lean,
# package pins, the foundation's build key), directory index and Lab sources are all bound to the SAME identity, and
# prints the one command that repairs whatever is not.  Nothing is silently reused or substituted.
# Exit 0, or with --strict: 0 ready · 1 not ready.  (The hook runs without --strict so a session always starts.)
set -uo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"; . "$repo/scripts/env.sh"
[ -n "${CLAUDE_ENV_FILE:-}" ] && { echo "source '$repo/scripts/env.sh'" >> "$CLAUDE_ENV_FILE"; } 2>/dev/null
python3 -I -B - "$repo" "$@" <<'PY'
import argparse, hashlib, importlib.util, json, os, pathlib, subprocess, sys
repo = pathlib.Path(sys.argv[1])
ap = argparse.ArgumentParser(prog="session-check.sh")
ap.add_argument("--foundation"); ap.add_argument("--strict", action="store_true"); ap.add_argument("--json", action="store_true")
a = ap.parse_args(sys.argv[2:])
spec = importlib.util.spec_from_file_location("cascade_foundation", repo / "scripts" / "foundation.py")
F = importlib.util.module_from_spec(spec); spec.loader.exec_module(F)
try:
    ctx = F.resolve(a.foundation, repo)
except F.FoundationError as e:
    print(f"CASCADE SESSION: cannot resolve the foundation: {e}"); sys.exit(1 if a.strict else 0)
fid = ctx["id"]; sel = ["--foundation", fid] if a.foundation else []
H = F.cascade_home(); out, todo = {}, []
def run(*cmd):
    p = subprocess.run(cmd, capture_output=True, text=True, env=os.environ); return p.returncode, p.stdout
provision = f"scripts/provision-session.sh{' --foundation ' + fid if a.foundation else ''}"
probs = F.check(ctx)
out["foundation"] = (f"{fid} ({ctx['standing']}); selected by {ctx['selected_by']}"
                     + ("" if ctx["is_adopted"] else f" — NOT the adopted {ctx['adopted']}"))
out["source_identity"] = "ok: archive, runtime lock and build key agree" if not probs else "MISMATCH: " + "; ".join(probs)
st = H / "SETUP_STATUS.json"
if st.exists():
    s = json.loads(st.read_text())
    out["last_setup"] = {k: s.get(k) for k in ("foundation", "provision", "directory", "by", "at")}
lab = [sys.executable, "-I", "-B", str(repo / "CascadeLab/bin/cascadelab"), *sel]
rc, _ = run(*lab, "verify-lab"); out["lab_sources"] = "ok" if rc == 0 else "CHANGED (run `cascadelab verify-lab`)"
root = pathlib.Path(os.environ.get("CASCADELAB_N") or ctx["work_root"]); proj = root / "NATIVE" / "LEAN"
ready = not probs and rc == 0
man = root / "NATIVE_MANIFEST.sha256"
if man.exists() and F.sha256_file(man) == ctx["native_manifest_sha256"]:
    out["scratch_source"] = f"{fid} at {root}"
    rt = [str(repo / "CascadeRuntime/bin/cascade-runtime"), "--lock", ctx["lock_path"]]
    rc2, s = run(*rt, "status", "--project", str(proj))
    try:
        s = json.loads(s); stamp = s.get("n_cache_stamp") or {}; prof = (s.get("profile_stamp") or {}).get("profile")
        bound = (s["lean"] or {}).get("githash") == ctx["lean_commit"] and stamp.get("key") == ctx["build_key"] and \
                s.get("n_cache_key_expected") == ctx["build_key"] and all(x == "ok" for x in s["packages"].values())
        out["runtime"] = (f"ok: Lean {ctx['lean_commit'][:12]}, pins ok, build key {ctx['build_key'][:16]}, "
                          f"dependency profile {prof or 'unrecorded'}") if bound else \
            f"NOT BOUND to {fid} (Lean, pins or build key differ): run {provision}"
        ready &= bound
        if not bound: todo.append(provision)
    except Exception as e:  # noqa: BLE001
        out["runtime"] = f"unavailable ({type(e).__name__}): run {provision}"; ready = False; todo.append(provision)
    rc3, _ = run(*lab, "dir", "check")
    out["directory"] = f"fresh (index bound to {fid})" if rc3 == 0 else "stale or missing: `cascadelab dir build`"
    ready &= rc3 == 0
    if rc3 and provision not in todo: todo.append("python3 -I -B CascadeLab/bin/cascadelab " + " ".join(sel + ["dir", "build"]))
elif man.exists():
    out["scratch_source"] = f"DIFFERENT SOURCE at {root} (not {fid}); refusing to use it"; ready = False
    todo.append(f"unset CASCADELAB_N, or point it at a {fid} extraction")
else:
    out["scratch_source"] = "absent"; ready = False
    todo.append(f"{provision}   (restores verified {fid} artifacts: ≈1–3 min, no compilation)")
others = sorted(p.name for p in (F.lab_work() / "foundations").glob("*") if p.is_dir() and p != root) \
    if (F.lab_work() / "foundations").is_dir() else []
legacy = (F.lab_work() / "N" / "NATIVE_MANIFEST.sha256").exists()
if others or legacy:
    out["other_sources_kept"] = others + (["lab-work/N (CascadeLab 1.0.0 layout)"] if legacy else []) + \
        ["(not used; select one explicitly with --foundation)"]
# Case bank: presence of the protected companion only — never its contents, never the ledger.
cands = ([pathlib.Path(os.environ["CASCADE_BANK_ARCHIVE"])] if os.environ.get("CASCADE_BANK_ARCHIVE") else []) + \
        [H / "protected" / "Cascade_Gen9_Case_Bank_Companion.zip"]
zp = next((p for p in cands if p.is_file()), None)
if zp:
    out["case_bank"] = f"companion present at {zp} (digest checked by every bank command); ledger snapshot: see ledger/README.md"
else:
    out["case_bank"] = ("on the research server: draws, sealed examinations and openings go through the bank_* tools "
                        "(bank_status shows it); no local copy is needed. A local companion is only for isolated "
                        "branches (ledger/README.md)")
out["ready"] = bool(ready)
if a.json:
    print(json.dumps({"session": out, "next": todo}, indent=1, ensure_ascii=False))
else:
    print(f"CASCADE SESSION {'READY' if ready else 'NOT READY'} for {fid}")
    for k, val in out.items():
        if k != "ready":
            print(f"  {k}: {val if not isinstance(val, (dict, list)) else json.dumps(val, ensure_ascii=False)}")
    for t in todo:
        print(f"  next: {t}")
sys.exit(0 if ready or not a.strict else 1)
PY
