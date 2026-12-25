"""sorry_warnings counts Lean 4.36's wording, on a clean build and on one with a known warning.
    python3 CascadeServer/tests/sorry_warnings_test.py   (no server: `lake` and `lean` are stand-ins that print
    what Lean 4.36 prints)

Lean 4.35 and later write "declaration uses `sorry`" (backticks). elab.py counted only "declaration uses 'sorry'",
so release_check and the library's lakefile build reported 0 on every 4.36 build.
"""
import importlib.util, json, os, shutil, stat, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="sorry-test-"))
(T / "sandbox").mkdir(); (T / "bin").mkdir(); (T / "foundation").mkdir()
shutil.copy(REPO / "CascadeServer/sandbox/elab.py", T / "sandbox/elab.py")
shutil.copy(REPO / "scripts/research-lean.py", T / "sandbox/research_lean.py")


def tool(name, body):
    f = T / "bin" / name
    f.write_text("#!/bin/sh\n" + body); f.chmod(f.stat().st_mode | stat.S_IXUSR)


tool("lean", 'echo "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7, Release)"\n')
CLEAN = ("✔ [3850/3852] Built Cascade.Reference (2.1s)\n✔ [3851/3852] Built Audit (0.4s)\n"
         "info: Audit.lean:12:0: axiom audit: propext, Classical.choice, Quot.sound\n"
         "Build completed successfully (3852 jobs).\n")
SORRY = ("⚠ [3850/3852] Built Cascade.Probe (1.0s)\nwarning: Cascade/Probe.lean:3:8: declaration uses `sorry`\n"
         "warning: Cascade/Probe.lean:7:8: declaration uses `sorry`\n" + CLEAN)
OLD = "warning: F.lean:3:8: declaration uses 'sorry'\n" + CLEAN
os.environ.update(PATH=f"{T/'bin'}:{os.environ['PATH']}", CASCADE_FOUNDATION=str(T / "foundation"),
                  CASCADE_WS_KIND="release", HOME=str(T))
spec = importlib.util.spec_from_file_location("elab", T / "sandbox/elab.py")
E = importlib.util.module_from_spec(spec); spec.loader.exec_module(E)

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""))


for label, log, want in (("clean build", CLEAN, 0), ("known warning (4.36 backticks)", SORRY, 2),
                         ("older quoted wording", OLD, 1)):
    (T / "log.txt").write_text(log)
    tool("lake", f'cat "{T}/log.txt"\n')
    r = E.release_check([])
    check(r["ok"] and r["sorry_warnings"] == want, f"release_check, {label}: sorry_warnings = {want}",
          {k: r[k] for k in ("ok", "sorry_warnings", "jobs")})
check(E.sorry_count("declaration uses `sorryAx`") == 0, "a longer name is not a sorry warning")

print(f"== {P} passed, {F} failed"); shutil.rmtree(T, ignore_errors=True); sys.exit(1 if F else 0)
