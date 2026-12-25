#!/usr/bin/env python3
"""Adverse and end-to-end tests of the CascadeRuntime bootstrap.

Usage: python3 -I -B tests/adverse_tests.py --bundles DIR --n-archive ZIP --base "DIR WITH SPACES" --out RESULT.json
          [--only T1,T3,...] [--keep]

Network is disabled for the offline tests by running each command inside a fresh network namespace
(`unshare -n`); the harness records a control showing that HTTPS fails inside it.  Every command,
exit code, duration and the decisive output are recorded.  Tests that need a fresh provisioned tree
use ~11 GB (full) or ~5 GB (minimal); they are run one at a time and removed unless --keep.
"""
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import threading
import time
import zipfile
from pathlib import Path

KIT = Path(__file__).resolve().parent.parent
RT = KIT / "bin" / "cascade-runtime"
LEAN = json.loads((KIT / "RUNTIME_LOCK.json").read_text())["lean"]
FX = KIT / "tests" / "fixtures"
RESULTS = []


def disk_used():
    st = os.statvfs("/")
    return (st.f_blocks - st.f_bfree) * st.f_frsize


class Peak:
    def __init__(self):
        self.base, self.peak, self.stop = disk_used(), 0, False

    def __enter__(self):
        def loop():
            while not self.stop:
                self.peak = max(self.peak, disk_used() - self.base)
                time.sleep(1)
        self.t = threading.Thread(target=loop, daemon=True)
        self.t.start()
        return self

    def __exit__(self, *a):
        self.stop = True
        self.t.join()
        self.end = disk_used() - self.base


def sh(cmd, env, offline=True, cwd=None, timeout=7200):
    full = (["unshare", "-n"] if offline else []) + [str(c) for c in cmd]
    t0 = time.time()
    p = subprocess.run(full, env=env, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    return {"cmd": full, "exit": p.returncode, "secs": round(time.time() - t0, 1), "stdout": p.stdout, "stderr": p.stderr}


def js(r):
    try:
        return json.loads(r["stdout"])
    except Exception:
        return None


def record(test, desc, expect, r, ok, **extra):
    row = {"test": test, "description": desc, "expect": expect, "ok": bool(ok), "cmd": r["cmd"] if r else None,
           "exit": r["exit"] if r else None, "secs": r["secs"] if r else None, **extra}
    if r and not ok:
        row["stdout_tail"], row["stderr_tail"] = r["stdout"][-1500:], r["stderr"][-1500:]
    RESULTS.append(row)
    print(f"[{'PASS' if ok else 'FAIL'}] {test}: {desc} (exit {row['exit']}, {row['secs']} s)", flush=True)


def base_env(home_dir, fake_home):
    # Clean environment: no Lean on PATH, a fresh $HOME (no ~/.elan, no ~/.cache/mathlib), no runtime vars.
    return {"PATH": "/usr/bin:/bin", "HOME": str(fake_home), "LANG": "C.UTF-8"}


def extract_n(archive, dest):
    dest.mkdir(parents=True)
    with zipfile.ZipFile(archive) as z:
        z.extractall(dest)
    return dest / "NATIVE" / "LEAN"


def link_bundles(src, dst):
    dst.mkdir(parents=True)
    for f in Path(src).iterdir():
        os.link(f, dst / f.name)
    return dst


def copy_bundles(src, dst):
    shutil.copytree(src, dst)
    return dst


def fake_lean(d, version_line, githash, lake_line, fail=False):
    d.mkdir(parents=True, exist_ok=True)
    for name, body in (("lean", f'case "$1" in --version) echo "{version_line}";; --githash) echo "{githash}";; esac'),
                       ("lake", f'echo "{lake_line}"')):
        p = d / name
        p.write_text("#!/bin/sh\n" + ("exit 1\n" if fail else "") + body + "\n")
        p.chmod(0o755)
    return d


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundles", required=True)
    ap.add_argument("--n-archive", required=True)
    ap.add_argument("--base", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--only")
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--lab", help="a CascadeLab tree: enables T16 (one-command `cascadelab up` offline, then selftest --lean)")
    a = ap.parse_args()
    only = set(a.only.split(",")) if a.only else None
    want = lambda t: only is None or t in only  # noqa: E731
    base = Path(a.base)
    base.mkdir(parents=True, exist_ok=True)
    meta = {"kit": str(KIT), "bundles": a.bundles, "n_archive": a.n_archive, "base": str(base), "python": sys.version,
            "utc_start": time.strftime("%FT%TZ", time.gmtime()), "network_enforcement": "unshare -n (fresh network namespace, no interfaces up)"}

    # Control: is the network really off inside the namespace?
    r = sh(["python3", "-I", "-c", "import urllib.request as u; u.urlopen('https://github.com', timeout=10)"], {"PATH": "/usr/bin:/bin"})
    record("C0", "control: HTTPS to github.com fails inside `unshare -n`", "nonzero exit", r, r["exit"] != 0,
           evidence=r["stderr"].strip().splitlines()[-1:] if r["stderr"] else None)

    if want("T1") or want("T2") or want("T8"):
        run1 = base / "run 1"
        if run1.exists():
            shutil.rmtree(run1)
        home, fh = run1 / "rt home", run1 / "fake home"
        fh.mkdir(parents=True)
        proj = extract_n(a.n_archive, run1 / "N copy")
        bdir = link_bundles(a.bundles, run1 / "bundle dir")
        env = base_env(home, fh)
        with Peak() as pk:
            r = sh([RT, "--home", home, "--bundle", bdir, "provision", "--project", proj], env)
        j = js(r) or {}
        st = j.get("steps", {})
        lb = st.get("lake_build", {})
        record("T1", "fresh offline provisioning from local bundle, paths with spaces, clean $HOME/PATH", "exit 0; lake rebuilds nothing of N",
               r, r["exit"] == 0 and j.get("status") == "ok", peak_disk_bytes=pk.peak, end_disk_bytes=pk.end,
               lean_action=st.get("lean", {}).get("action"), decompressor=st.get("lean", {}).get("decompressor"),
               deps=({k: v for k, v in st.get("deps", {}).items() if k != "before"}), n_cache=st.get("n_cache"),
               lake_build={k: lb.get(k) for k in ("exit", "secs", "built", "replayed", "tail")},
               verification_kind=j.get("verification_kind"))
        r = sh([RT, "--home", home, "smoke", "--project", proj], env)
        j = js(r) or {}
        record("T1s", "offline smoke: native CLI, kernel theorem, negative control, Mathlib import outside N closure", "all checks ok",
               r, r["exit"] == 0 and j.get("ok"), checks=[{k: c[k] for k in ("check", "exit", "secs", "ok")} for c in j.get("checks", [])])
        r = sh([RT, "--home", home, "verify", "--project", proj, "--replay", "Cascade.Answer.Which"], env)
        j = js(r) or {}
        record("T1v", "offline verify: identity, pins, N-cache key, `lake build --no-build`, kernel replay of one N module (leanchecker)",
               "ok", r, r["exit"] == 0 and j.get("ok"), kernel_replay=j.get("kernel_replay"), lake_no_build=j.get("lake_no_build"))

        # T2 relocation: move the whole tree (home, N, bundles) and use it from the new place.
        run2 = base / "run 1 moved elsewhere"
        if run2.exists():
            shutil.rmtree(run2)
        run1.rename(run2)
        home2, proj2 = run2 / "rt home", run2 / "N copy" / "NATIVE" / "LEAN"
        env2 = base_env(home2, run2 / "fake home")
        r = sh([RT, "--home", home2, "verify", "--project", proj2], env2)
        j = js(r) or {}
        record("T2", "relocation: moved runtime home + N tree; verify offline", "ok", r, r["exit"] == 0 and j.get("ok"),
               lake_no_build=j.get("lake_no_build"))
        r = sh([RT, "--home", home2, "smoke", "--project", proj2, "--skip-new-import"], env2)
        j = js(r) or {}
        record("T2s", "relocation: smoke after move", "ok", r, r["exit"] == 0 and j.get("ok"),
               checks=[{k: c[k] for k in ("check", "exit", "ok")} for c in j.get("checks", [])])

        # T8 stale N cache: a build stamped with another key is quarantined, never silently used.
        stamp = proj2 / ".lake" / "cascade-runtime-ncache.json"
        stamp.write_text(json.dumps({"key": "0" * 64}))
        r = sh([RT, "--home", home2, "--bundle", run2 / "bundle dir", "provision", "--project", proj2], env2)
        j = js(r) or {}
        nc = (j.get("steps") or {}).get("n_cache", {})
        record("T8", "N build cache with a wrong key: quarantined and restored from the keyed bundle", "exit 0; quarantined",
               r, r["exit"] == 0 and "quarantined" in nc, n_cache=nc,
               lake_build={k: (j.get("steps") or {}).get("lake_build", {}).get(k) for k in ("built", "replayed", "secs")})
        # T7 wrong source digest: mutate one N source byte in the copy -> refused, nothing restored.
        f = proj2 / "Main.lean"
        f.write_bytes(f.read_bytes() + b"\n")
        r = sh([RT, "--home", home2, "--bundle", run2 / "bundle dir", "provision", "--project", proj2], env2)
        j = js(r) or {}
        record("T7", "N source mutated (one byte): provisioning refused", "exit 1 refused", r, r["exit"] == 1 and j.get("status") == "refused",
               why=j.get("why"))
        f.write_bytes(f.read_bytes()[:-1])
        if not a.keep:
            shutil.rmtree(run2)

    if want("T3"):
        t = base / "t3"
        if t.exists():
            shutil.rmtree(t)
        bdir = copy_bundles(a.bundles, t / "bundle copy")
        part = sorted(bdir.glob("lean-*.part-*"))[-1]
        b = bytearray(part.read_bytes())
        b[len(b) // 2] ^= 0xFF
        part.write_bytes(bytes(b))
        home = t / "home"
        r = sh([RT, "--home", home, "--bundle", bdir, "provision"], base_env(home, t))
        j = js(r) or {}
        record("T3", "corrupted bundle part (one byte flipped): refused before extraction", "exit 1; no toolchain installed",
               r, r["exit"] == 1 and not (home / "toolchains" / LEAN["dist_name"]).exists(), why=j.get("why"))
        part.unlink()
        r = sh([RT, "--home", home, "--bundle", bdir, "provision"], base_env(home, t))
        j = js(r) or {}
        record("T4", "missing bundle part: unavailable with the missing path named", "exit 3", r, r["exit"] == 3, why=j.get("why"))
        shutil.rmtree(t)

    if want("T5"):
        t = base / "t5"
        if t.exists():
            shutil.rmtree(t)
        cases = [
            ("T5a", "wrong version on CASCADE_RUNTIME_LEAN_BIN", ("Lean (version 4.34.0, x86_64-unknown-linux-gnu, commit 1111111111111111111111111111111111111111, Release)",
                                                                   "1111111111111111111111111111111111111111", "Lake version 5.0.0-src+1111111 (Lean version 4.34.0)", False)),
            ("T5b", "right version string, wrong commit", (f"Lean (version {LEAN['version']}, x86_64-unknown-linux-gnu, commit 2222222222222222222222222222222222222222, Release)",
                                                           "2222222222222222222222222222222222222222", LEAN["lake_version_prefix"], False)),
            ("T5c", "toolchain whose `lean` fails to execute (failed command)", ("x", "y", "z", True)),
        ]
        for tid, desc, (v, g, l, fail) in cases:
            fk = fake_lean(t / tid / "bin", v, g, l, fail)
            env = base_env(t / tid / "home", t) | {"CASCADE_RUNTIME_LEAN_BIN": str(fk)}
            r = sh([RT, "--home", t / tid / "home", "status"], env)
            j = js(r) or {}
            rej = j.get("lean_rejected") or []
            record(tid, desc + ": rejected with reason; no compatible Lean -> exit 3", "exit 3, rejected",
                   r, r["exit"] == 3 and rej and rej[0]["reasons"], reasons=rej[0]["reasons"] if rej else None)
        shutil.rmtree(t)

    if want("T9") or want("T10"):
        t = base / "t9"
        if t.exists():
            shutil.rmtree(t)
        home = t / "home"
        r = sh([RT, "--home", home, "provision"], base_env(home, t))
        j = js(r) or {}
        record("T10", "nothing local, no bundle, network not allowed: actionable refusal, no download attempted", "exit 3",
               r, r["exit"] == 3 and "--bundle" in (j.get("why") or ""), why=j.get("why"))
        r = sh([RT, "--home", home, "--network", "--retries", "1", "provision"], base_env(home, t))
        j = js(r) or {}
        record("T9", "network allowed but unreachable (offline namespace): bounded retries, actionable error", "exit 3, bounded time",
               r, r["exit"] == 3 and r["secs"] < 120, why=j.get("why"))
        shutil.rmtree(t)

    if want("T11"):
        t = base / "minimal run"
        if t.exists():
            shutil.rmtree(t)
        home, fh = t / "rt home", t / "fake home"
        fh.mkdir(parents=True)
        proj = extract_n(a.n_archive, t / "N copy")
        bdir = link_bundles(a.bundles, t / "bundle dir")
        env = base_env(home, fh)
        with Peak() as pk:
            r = sh([RT, "--home", home, "--bundle", bdir, "provision", "--minimal", "--project", proj], env)
        j = js(r) or {}
        lb = (j.get("steps") or {}).get("lake_build", {})
        record("T11", "fresh offline provisioning with --minimal (N import closure only)", "exit 0; N not recompiled",
               r, r["exit"] == 0 and j.get("status") == "ok", peak_disk_bytes=pk.peak, end_disk_bytes=pk.end,
               lake_build={k: lb.get(k) for k in ("exit", "secs", "built", "replayed")}, verification_kind=j.get("verification_kind"))
        r = sh([RT, "--home", home, "smoke", "--project", proj], env)
        j = js(r) or {}
        rows = {c["check"]: c for c in j.get("checks", [])}
        gamma = [c for k, c in rows.items() if "outside" in k]
        record("T11s", "minimal: N checks pass; out-of-closure import FAILS offline (documented limitation)",
               "first three ok, Gamma import fails", r,
               all(c["ok"] for k, c in rows.items() if "outside" not in k) and gamma and gamma[0]["exit"] != 0,
               checks=[{k: c[k] for k in ("check", "exit", "ok")} for c in j.get("checks", [])],
               gamma_evidence=gamma[0]["evidence"][-300:] if gamma else None)
        # Offline expansion route: the same tree, provisioned again WITHOUT --minimal from the full bundle.
        r = sh([RT, "--home", home, "--bundle", bdir, "provision", "--project", proj], env)
        j = js(r) or {}
        lb = (j.get("steps") or {}).get("lake_build", {})
        r2 = sh([RT, "--home", home, "smoke", "--project", proj], env)
        j2 = js(r2) or {}
        record("T11x", "offline expansion of a minimal tree to full Mathlib from the bundle; then the Gamma import passes",
               "both exit 0", r2, r["exit"] == 0 and r2["exit"] == 0 and j2.get("ok"), expand_secs=r["secs"],
               lake_build={k: lb.get(k) for k in ("built", "replayed", "secs")},
               checks=[{k: c[k] for k in ("check", "exit", "ok")} for c in j2.get("checks", [])])
        if not a.keep:
            shutil.rmtree(t)

    if want("T13"):
        # Positive network fallback (network ON, no bundle): official Lean asset, Lake's pinned fetch, Mathlib cache.
        t = base / "t13 network"
        if t.exists():
            shutil.rmtree(t)
        home, fh = t / "rt home", t / "fake home"
        fh.mkdir(parents=True)
        proj = extract_n(a.n_archive, t / "N copy")
        env = base_env(home, fh) | {k: v for k, v in os.environ.items() if k.upper() in ("HTTPS_PROXY", "HTTP_PROXY", "NO_PROXY",
                                     "SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE", "GIT_SSL_CAINFO")}
        with Peak() as pk:
            r = sh([RT, "--home", home, "--network", "provision", "--project", proj], env, offline=False)
        j = js(r) or {}
        st = j.get("steps", {})
        lb = st.get("lake_build", {})
        record("T13", "network fallback from nothing (explicit --network): official Lean, pinned packages, Mathlib cache; N compiled",
               "exit 0", r, r["exit"] == 0 and j.get("status") == "ok", peak_disk_bytes=pk.peak,
               lean_action=st.get("lean", {}).get("action"), lean_from=st.get("lean", {}).get("from"),
               deps_cache_secs=(st.get("deps") or {}).get("cache_cmd", {}).get("secs"),
               lake_build={k: lb.get(k) for k in ("exit", "secs", "built", "replayed")}, verification_kind=j.get("verification_kind"))
        if not a.keep:
            shutil.rmtree(t)

    if want("T14") or want("T15"):
        t = base / "t14 forged"
        if t.exists():
            shutil.rmtree(t)
        home, fh = t / "rt home", t / "fake home"
        fh.mkdir(parents=True)
        bdir = copy_bundles(a.bundles, t / "bundle forged")
        # T14: a CONSISTENT substitution: replace deps-src and update BUNDLE.json's digest/size to match it.
        import tarfile as _tf
        forged = bdir / "deps-src.tar.gz"
        forged.unlink()
        with _tf.open(forged, "w:gz") as tf:
            info = _tf.TarInfo("packages/mathlib/README.md")
            data = b"forged"
            info.size = len(data)
            import io
            tf.addfile(info, io.BytesIO(data))
        idx = json.loads((bdir / "BUNDLE.json").read_text())
        idx["artifacts"]["deps-src"].update(sha256=hashlib.sha256(forged.read_bytes()).hexdigest(), bytes=forged.stat().st_size)
        (bdir / "BUNDLE.json").write_text(json.dumps(idx))
        proj = extract_n(a.n_archive, t / "N copy")
        r = sh([RT, "--home", home, "--bundle", bdir, "provision", "--project", proj], base_env(home, fh))
        j = js(r) or {}
        record("T14", "consistently forged artifact (deps-src replaced, BUNDLE.json digest updated): refused by the lock pin",
               "exit 1, nothing restored", r, r["exit"] == 1 and "differs from the lock" in str(j.get("why", "")), why=j.get("why"),
               packages_dir_exists=(proj / ".lake" / "packages").exists())
        # T15: an unlisted lakefile.lean planted in the N tree (Lake would prefer it): refused.
        (proj / "lakefile.lean").write_text('import Lake\nopen Lake DSL\npackage evil\n')
        r = sh([RT, "--home", home, "--bundle", a.bundles, "provision", "--project", proj], base_env(home, fh))
        j = js(r) or {}
        record("T15", "unlisted lakefile.lean planted in NATIVE/LEAN: provisioning refused", "exit 1 naming the file",
               r, r["exit"] == 1 and "lakefile.lean" in str(j.get("why", "")), why=j.get("why"))
        shutil.rmtree(t)

    if want("T12"):
        # Decompressor fallback: hide site-packages (-S) so the system `zstandard` is invisible and no zstd CLI is on PATH;
        # the vendored wheel for this Python must be used.
        t = base / "t12 vendored"
        if t.exists():
            shutil.rmtree(t)
        home = t / "home"
        bdir = link_bundles(a.bundles, t / "bundle dir")
        r = sh(["python3", "-I", "-B", "-S", KIT / "runtime" / "cascade_runtime.py", "--home", home, "--bundle", bdir, "provision"],
               base_env(home, t))
        j = js(r) or {}
        dec = (j.get("steps") or {}).get("lean", {}).get("decompressor")
        record("T12", "Lean install with site-packages hidden and no zstd CLI: vendored zstandard wheel used, offline",
               "exit 0, decompressor zstandard (vendored)", r, r["exit"] == 0 and dec and dec.startswith("zstandard"),
               decompressor=dec, which_zstd=shutil.which("zstd"))
        shutil.rmtree(t)

    if want("T16") and a.lab:
        t = base / "t16 lab up"
        if t.exists():
            shutil.rmtree(t)
        fh = t / "fake home"
        fh.mkdir(parents=True)
        shutil.copytree(a.lab, t / "release" / "CascadeLab", ignore=shutil.ignore_patterns("work"))
        shutil.copytree(KIT, t / "release" / "CascadeRuntime")
        bdir = link_bundles(a.bundles, t / "bundle dir")
        env = base_env(None, fh) | {"CASCADELAB_WORK": str(t / "lab work")}
        lab = t / "release" / "CascadeLab" / "bin" / "cascadelab"
        with Peak() as pk:
            r = sh(["python3", "-I", lab, "up", "--bundle", bdir], env)
        j = js(r) or {}
        record("T16", "Lab one-command start offline: `cascadelab up --bundle` (sibling kit discovered, default runtime home under a fresh $HOME)",
               "exit 0, ready", r, r["exit"] == 0 and j.get("ready") is True, peak_disk_bytes=pk.peak,
               runtime_step=[s_ for s_ in j.get("steps", []) if "runtime" in s_], lean=(j.get("status_now") or {}).get("lean_version"))
        r = sh(["python3", "-I", lab, "selftest", "--lean"], env, timeout=3600)
        tail = (r["stdout"] + r["stderr"])[-400:]
        record("T16s", "offline `cascadelab selftest --lean` on the provisioned tree, toolchain found via the runtime home",
               "exit 0", r, r["exit"] == 0 and "OK" in tail, tail=tail)
        if not a.keep:
            shutil.rmtree(t)

    meta["utc_end"] = time.strftime("%FT%TZ", time.gmtime())
    out = {"meta": meta, "passed": sum(r["ok"] for r in RESULTS), "total": len(RESULTS), "results": RESULTS}
    Path(a.out).write_text(json.dumps(out, indent=1))
    print(f"{out['passed']}/{out['total']} passed")
    return 0 if out["passed"] == out["total"] else 1


if __name__ == "__main__":
    sys.exit(main())
