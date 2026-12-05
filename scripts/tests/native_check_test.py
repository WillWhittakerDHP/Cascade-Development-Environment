"""Tests for scripts/native_check.py with fake kernels (no Lean, no systemd).  python3 scripts/tests/native_check_test.py"""
import json, os, stat, subprocess, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "scripts"))
import native_check as N  # noqa: E402

P = F = 0


def check(c, what, info=""):
    global P, F
    if c:
        P += 1; print("PASS", what)
    else:
        F += 1; print("FAIL", what, info)


# ---- systemd-run --wait output, as systemd 255 prints it
ok = """Running as unit: run-u42.service; invocation ID: 1234
Finished with result: success
Main processes terminated with: code=exited/status=0
Service runtime: 3min 2.5s
CPU time consumed: 2min 50s
Memory peak: 4.3G
Memory swap peak: 0B"""
u = N.parse_systemd(ok)
check(u["result"] == "success" and u["code"] == "exited" and u["status"] == "0", "parses result and exit", u)
check(u["memory_peak_mib"] == 4403.2 and u["swap_peak_mib"] == 0, "parses memory and swap peaks in MiB", u)
oom = N.parse_systemd("Finished with result: oom-kill\nMain processes terminated with: code=killed/status=KILL\n"
                      "Memory peak: 13.0G\nMemory swap peak: 20.0G")
check(N.classify("nanoda", oom, None)[0] == "oom-killed", "an OOM kill is recorded as such, not as a missing number")
check("no verdict" in N.classify("nanoda", oom, None)[1], "an OOM kill has no verdict")
check(N.classify("con-ron", {"result": "timeout", "code": "killed", "status": "TERM"}, None)[0] == "timeout", "timeout")
check(N.classify("con-leche", {"result": "exit-code", "code": "exited", "status": "1"}, 1)[0] == "rejected", "exit 1 rejects")
check(N.classify("lean4lean", {"result": "success", "code": "exited", "status": "0"}, 0)
      == ("accepted", "lean4lean kernel accepts the solution"), "exit 0 accepts, with Lake's verdict wording")
check(N.classify("lean4lean", {"result": "exit-code"}, 0)[0] != "accepted", "exit 0 from a unit that failed is not accepted")
check(N.classify("lean4lean", {}, None)[0] == "error", "no exit status: error, never accepted")
check(N.mib("512.0M") == 512 and N.mib("7K") == round(7 / 1024, 1) and N.mib("bogus") is None, "sizes")

# ---- the plan: verified kernels first, nanoda last and skipped by default
pl = N.plan()
check([p["kernel"] for p in pl] == ["lean", "con-leche", "con-ron", "lean-paranoid", "lean4lean", "nanoda"], "order", pl)
check(pl[-1]["run"] is False and "33 GiB" in pl[-1]["skip_reason"], "nanoda skipped by default, with the requirement")
check(N.plan(True)[-1]["run"] is True, "nanoda runs when asked")

# ---- the commands are Lake's (bundledKernels / runExternalKernel)
c = N.command("lean-paranoid", "/b", "/e.ndjson")
check(c == ["/b/leanchecker-paranoid", "--silent", "--from-export", "/e.ndjson"], "Lean paranoid command", c)
check(N.command("lean4lean", "/b", "/e")[1:] == ["--import", "/e"], "lean4lean command")
check(N.command("nanoda", "/b", "/e", "/c.json") == ["/b/nanoda_bin", "/c.json"], "nanoda takes its config")
check(N.command("lean", "/b", "/e") == ["/b/lake", "check", "--from-export", "/e"], "lean is lake check --from-export")
check(N.command("con-ron", "/b", "/e", jobs=1) == ["/b/con-ron", "--jobs=1", "/e"], "con-ron --jobs, export still last")
check(N.command("lean4lean", "/b", "/e", jobs=1) == ["/b/lean4lean", "--import", "/e"], "--jobs only for con-leche and con-ron")

# ---- end to end with fake kernels: run, skip, report
with tempfile.TemporaryDirectory() as T:
    T = Path(T); b = T / "bin"; b.mkdir(); out = T / "out"
    exp = T / "export.ndjson"; exp.write_text('{"meta":{"exporter":{"name":"lean4export"}}}\n')
    def fake(name, body):
        f = b / name; f.write_text("#!/bin/sh\n" + body + "\n"); f.chmod(f.stat().st_mode | stat.S_IEXEC)
    fake("lake", 'echo "Lean default kernel accepts the solution"; echo "Uses axioms propext, Classical.choice, Quot.sound"; exit 0')
    fake("con-leche", 'echo "ok $1"; exit 0')
    fake("con-ron", 'echo "rejected"; exit 1')
    fake("leanchecker-paranoid", 'exit 0')
    fake("lean4lean", 'exit 0')
    cfg_seen = T / "cfg"
    fake("nanoda_bin", f'cp "$1" {cfg_seen}; exit 0')
    sha = N.sha256(exp)
    run = lambda *a: subprocess.run([sys.executable, "-I", str(REPO / "scripts/native_check.py"), *a],
                                    capture_output=True, text=True)
    for k in ("lean", "con-leche", "con-ron", "lean-paranoid", "lean4lean"):
        r = run("run", k, str(b), str(exp), str(out), "--no-systemd", "--project", str(T), "--export-sha256", sha)
        check(r.returncode == 0, f"run {k}", r.stderr)
    r = run("run", "nanoda", str(b), str(exp), str(out), "--no-systemd", "--export-sha256", "0" * 64)
    check(r.returncode == 3 and not (out / "nanoda.json").exists(), "a kernel refuses an export with the wrong digest")
    run("run", "nanoda", str(b), str(exp), str(out), "--no-systemd")
    cfg = json.loads(cfg_seen.read_text())
    check(cfg["export_file_path"] == str(exp) and cfg["permitted_axioms"] == N.STANDARD_AXIOMS, "nanoda's config", cfg)
    (out / "export.json").write_text(json.dumps({"ok": True, "sha256": sha}))
    res = N.report(out)
    st = {k["kernel"]: k["status"] for k in res["kernels"]}
    check(st == {"lean": "accepted", "con-leche": "accepted", "con-ron": "rejected", "lean-paranoid": "accepted",
                 "lean4lean": "accepted", "nanoda": "accepted"}, "statuses", st)
    check(res["conclusion"] == "failure" and "con-ron ✗" in res["title"], "a rejection fails the check", res["title"])
    lean = json.loads((out / "lean.json").read_text())
    check("axioms" in (lean.get("axioms_line") or ""), "lean's axiom line is kept", lean.get("axioms_line"))
    check(all(k.get("export_sha256") == sha for k in res["kernels"]) and res["same_export_everywhere"], "one export digest")

    # nanoda skipped, everything else accepted: success, and the title says skipped, never accepted
    fake("con-ron", 'exit 0'); run("run", "con-ron", str(b), str(exp), str(out), "--no-systemd")
    N.skip("nanoda", out, N.NANODA_NEEDS)
    res = N.report(out)
    check(res["conclusion"] == "success", "all accepted but nanoda skipped: success", res["conclusion"])
    check(res["title"] == "lean ✓ con-leche ✓ con-ron ✓ paranoid ✓ lean4lean ✓ nanoda skipped (needs >33 GiB)",
          "the title", res["title"])
    nan = next(k for k in res["kernels"] if k["kernel"] == "nanoda")
    check(nan["status"] == "skipped" and "accept" not in nan["verdict_line"], "skipped nanoda never says accepted")

    # an OOM-killed kernel leaves the evidence incomplete: neutral, not success and not failure
    rec = json.loads((out / "con-leche.json").read_text()); rec["status"] = "oom-killed"
    (out / "con-leche.json").write_text(json.dumps(rec))
    res = N.report(out)
    check(res["conclusion"] == "neutral" and "con-leche killed (OOM)" in res["title"], "OOM: neutral", res["title"])
    # a missing kernel file is never success
    (out / "lean4lean.json").unlink()
    check(N.report(out)["conclusion"] == "neutral", "a missing kernel: neutral")
    # a kernel that checked a different export spoils the run
    (out / "con-leche.json").write_text(json.dumps({**rec, "status": "accepted", "export_sha256": "f" * 64}))
    res = N.report(out)
    check(res["conclusion"] == "failure" and res["title"].startswith("EXPORT DIGESTS DIFFER"), "different exports")

# ---- on the server: root, a named unit user, extra properties, no sudo
import types  # noqa: E402
seen = {}
def fake_run(argv, **k):
    seen["argv"] = argv
    return types.SimpleNamespace(stdout="Finished with result: success\nMain processes terminated with: code=exited/status=0\n"
                                        "Memory peak: 1.0G\nMemory swap peak: 0B\n", returncode=0)
real_run, real_uid, real_chown = N.subprocess.run, N.os.getuid, N.shutil.chown
N.subprocess.run, N.os.getuid, N.shutil.chown = fake_run, (lambda: 0), (lambda *a, **k: None)
try:
    with tempfile.TemporaryDirectory() as T2:
        rec = N.run("con-ron", "/tc/bin", "/x/export.ndjson", T2, memory_max="7G", swap_max="4G", unit_user="cascade-lean",
                    unit_properties=["ProtectSystem=strict", "PrivateNetwork=yes"], env_extra=["ELAN_HOME=/e"])
finally:
    N.subprocess.run, N.os.getuid, N.shutil.chown = real_run, real_uid, real_chown
a_ = seen["argv"]
check(a_[0] == "systemd-run" and "sudo" not in a_, "as root: systemd-run directly, no sudo", a_[:3])
check("--uid=cascade-lean" in a_ and "--gid=cascade-lean" in a_, "the named unit user", a_)
check(a_[a_.index("ProtectSystem=strict") - 1] == "-p" and "PrivateNetwork=yes" in a_, "extra unit properties", a_)
check("MemoryMax=7G" in a_ and "MemorySwapMax=4G" in a_ and "--setenv=ELAN_HOME=/e" in a_, "caps and environment", a_)
check(a_[-2:] == ["/tc/bin/con-ron", "/x/export.ndjson"] and rec["status"] == "accepted", "Lake's command, last", a_[-4:])

print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
