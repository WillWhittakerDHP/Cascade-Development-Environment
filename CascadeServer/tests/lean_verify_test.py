"""lean_verify (P1, 5 Dec): kernel replay of compiled research modules, and its receipts.
    python3 CascadeServer/tests/lean_verify_test.py
Fake `leanchecker` / `lean` / `git` on PATH; the live negative control (a False theorem added with the kernel check
off, accepted by elaboration and rejected by both replay checkers) ran on the server in workspace eng-libp01-101."""
import importlib.util, json, os, stat, subprocess, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp()); B = T / "bin"; B.mkdir(); W = T / "work"; W.mkdir(); FND = T / "fnd"; FND.mkdir()
os.environ.update(CASCADE_WORK=str(W), CASCADE_FOUNDATION=str(FND), HOME=str(T), CASCADE_BUILD_ID="1.0.1+lean4.36.0-x",
                  PATH=f"{B}:{os.environ['PATH']}")
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


def fake(name, body):
    f = B / name; f.write_text("#!/bin/sh\n" + body + "\n"); f.chmod(f.stat().st_mode | stat.S_IEXEC)


spec = importlib.util.spec_from_file_location("research_lean", REPO / "scripts/research-lean.py")
rl = importlib.util.module_from_spec(spec); spec.loader.exec_module(rl)
env = dict(os.environ)
fake("leanchecker", 'exit 0'); fake("leanchecker-paranoid", 'echo "leanchecker found a problem in $1"; exit 1')
r = rl.replay("Mod", env, FND, ("leanchecker",))
check(r["leanchecker"]["accepted"] and r["leanchecker"]["exit"] == 0, "an accepting replay", r)
r = rl.replay("Mod", env, FND, ("leanchecker", "leanchecker-paranoid"))
check(not r["leanchecker-paranoid"]["accepted"] and "found a problem" in r["leanchecker-paranoid"]["output_tail"][-1],
      "a rejecting replay is recorded with its output", r)
try:
    rl.replay("Mod", env, FND, ("lean4lean",)); check(False, "unknown checker refused")
except rl.Refused:
    check(True, "only leanchecker and leanchecker-paranoid replay research modules")
import inspect
check(inspect.signature(rl.compile_target).parameters["replay_kernels"].default == (),
      "the research runner replays nothing unless asked (CI unchanged)")

fake("lean", 'echo "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117b, Release)"')
fake("git", 'echo abc123')
es = importlib.util.spec_from_file_location("elab", REPO / "CascadeServer/sandbox/elab.py")
sys.modules["research_lean"] = rl
src = (REPO / "CascadeServer/sandbox/elab.py").read_text().replace(
    'Path(__file__).with_name("research_lean.py")', f'Path({str(REPO / "scripts/research-lean.py")!r})')
(T / "elab.py").write_text(src)
es = importlib.util.spec_from_file_location("elab", T / "elab.py")
E = importlib.util.module_from_spec(es); es.loader.exec_module(E)
row = {"path": "COMMISSIONS/B3-A99/X.lean", "module": "X", "sha256": "d" * 64, "ok": True,
       "axioms": {"axioms": ["propext"], "declarations": 3}, "replay": {"leanchecker": {"accepted": True, "secs": 1.0}}}
report = {"modules": [{"entry_point": "COMMISSIONS/B3-A99/X.lean", "rows": [row]},
                      {"entry_point": "COMMISSIONS/B3-A99/Bad.lean", "rows": [{**row, "ok": False}]}]}
old = E.receipt_path("COMMISSIONS/B3-A99/Bad.lean"); old.parent.mkdir(parents=True, exist_ok=True); old.write_text("{}")
written = E.write_receipts(report, ("leanchecker",))
rec = json.loads((W / written[0]).read_text())
check(written == ["RECEIPTS/verify/COMMISSIONS__B3-A99__X.json"], "a receipt per passing entry point", written)
check(rec["schema"] == "CASCADE-LEAN-VERIFY-1" and rec["modules"][0]["sha256"] == "d" * 64
      and rec["kernels"] == ["leanchecker"] and rec["foundation_build"].startswith("1.0.1") and rec["workspace_head"] == "abc123"
      and "4.36.0" in rec["lean"], "the receipt names files, build, Lean, kernels and head", rec)
check(not old.exists(), "a failing verify removes that entry point's older receipt")
src_app = (REPO / "CascadeServer/gateway/cascade_gateway/app.py").read_text()
check("async def lean_verify(" in src_app and '"lean_verify": (op_lean_verify, True)' in src_app, "lean_verify is an MCP tool and REST op")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
