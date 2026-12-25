"""E2: a foundation build records Lake's standard check in identity.json.   python3 CascadeServer/tests/foundation_lake_check_test.py"""
import importlib.util, json, os, stat, subprocess, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("fb", REPO / "CascadeServer/deploy/foundation_build.py")
fb = importlib.util.module_from_spec(spec); spec.loader.exec_module(fb)
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


T = Path(tempfile.mkdtemp()); b = T / "bin"; b.mkdir(); proj = T / "proj"; proj.mkdir()
def fake(body):
    f = b / "lake"; f.write_text("#!/bin/sh\n" + body + "\n"); f.chmod(f.stat().st_mode | stat.S_IEXEC)
env = {"PATH": f"{b}:/usr/bin:/bin", "HOME": str(T), "ELAN_HOME": str(T), "LANG": "C.UTF-8"}

fake('echo "Running Lean default kernel on solution"; echo "Lean default kernel accepts the solution"; '
     'echo "Uses axioms: propext, Quot.sound, Classical.choice"; exit 0')
r = fb.lake_check(proj, env, T / "a.log")
check(r["accepted"] and r["exit"] == 0 and r["axioms_line"].startswith("Uses axioms"), "an accepted check is recorded", r)
fake('echo "Lean default kernel rejects the solution"; exit 1')
r = fb.lake_check(proj, env, T / "b.log")
check(not r["accepted"] and r["exit"] == 1 and "rejects" in (r["verdict_line"] or ""), "a rejection is recorded, not accepted", r)
fake('echo "bwrap: Can\'t mkdir /root"; exit 1')
r = fb.lake_check(proj, env, T / "c.log")
check(not r["accepted"] and r["verdict_line"] is None and "bwrap" in r["tail"][-1], "no verdict line: not accepted", r)
fake('exit 0')
check(not fb.lake_check(proj, env, T / "d.log")["accepted"], "exit 0 without Lake's verdict line is not accepted")

fake('echo "Lean default kernel accepts the solution"; exit 0')
out = T / "o.json"
p = subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeServer/deploy/foundation_build.py"), "--lake-check",
                    str(proj), str(out)], env={**os.environ, **env}, capture_output=True, text=True)
rec = json.loads(out.read_text()) if out.exists() else {}
check(p.returncode == 0 and rec.get("accepted") and rec.get("backfilled"), "the step-50 backfill mode writes the record", p.stderr)
src = (REPO / "CascadeServer/deploy/50-foundations.sh").read_text()
check("--lake-check" in src and "lowerdir=$d/project" in src and "umount" in src, "step 50 backfills on an overlay")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
