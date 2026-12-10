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

# The axiom rule (CE-18): only propext, Classical.choice and Quot.sound; every other axiom is named, and a refused
# entry point loses its older passing receipt. The first case is CE-17's eng/VerifyBadAxiom.lean, which got a passing
# receipt (RECEIPTS/verify/eng__VerifyBadAxiom.json) before the rule.
def mod(ep, axs, path=None):
    return {"entry_point": ep, "rows": [{**row, "path": path or ep, "entry_point": ep,
                                         "axioms": {"axioms": axs, "declarations": 2}}]}
stale = E.receipt_path("eng/VerifyBadAxiom.lean"); stale.write_text('{"schema": "CASCADE-LEAN-VERIFY-1"}')
helper = {**row, "path": "eng/Helper.lean", "module": "Helper", "entry_point": "eng/Uses.lean",
          "axioms": {"axioms": ["propext", "Eng.myAxiom"], "declarations": 1}}
uses = mod("eng/Uses.lean", ["propext", "Eng.myAxiom"]); uses["rows"].insert(0, helper)
report = {"ok": True, "modules": [mod("eng/VerifyBadAxiom.lean", ["Eng.madeUp", "propext"]),
                                  mod("eng/TwoBad.lean", ["Classical.choice", "Lean.ofReduceBool", "Eng.other"]),
                                  mod("eng/Good.lean", ["propext", "Classical.choice", "Quot.sound"]),
                                  mod("eng/NoAxioms.lean", []), uses]}
E.enforce_axioms(report)
pol = report["axiom_policy"]
check(not report["ok"] and pol["allowed"] == ["propext", "Classical.choice", "Quot.sound"], "a forbidden axiom fails the verify", pol)
check(pol["rejected"].get("eng/VerifyBadAxiom.lean") == ["Eng.madeUp"], "CE-17's made-up axiom is named", pol)
check(pol["rejected"].get("eng/TwoBad.lean") == ["Eng.other", "Lean.ofReduceBool"], "two forbidden axioms are both named", pol)
check(pol["rejected"].get("eng/Uses.lean") == ["Eng.myAxiom"], "an axiom reached through an imported helper counts", pol)
check("eng/Good.lean" not in pol["rejected"] and "eng/NoAxioms.lean" not in pol["rejected"], "allowed axioms pass", pol)
bad = report["modules"][0]["rows"]
check(bad[0]["forbidden_axioms"] == ["Eng.madeUp"] and "Eng.madeUp" in bad[-1]["refused"], "the row and the refusal name it", bad)
written = E.write_receipts(report, ("leanchecker",))
check(not stale.exists(), "the refused entry point's stale passing receipt is removed")
check(sorted(written) == ["RECEIPTS/verify/eng__Good.json", "RECEIPTS/verify/eng__NoAxioms.json"],
      "only the allowed entry points get receipts", written)
good = json.loads((W / "RECEIPTS/verify/eng__Good.json").read_text())
check("Quot.sound" in good["meaning"] and good["modules"][0]["axioms"] == ["propext", "Classical.choice", "Quot.sound"],
      "the receipt states the rule and lists the axioms", good)
check("enforce_axioms(out)" in (REPO / "CascadeServer/sandbox/elab.py").read_text().split('elif cmd == "verify":')[1]
      .split("elif cmd")[0], "verify applies the rule before writing receipts; check and build do not")
src_app = (REPO / "CascadeServer/gateway/cascade_gateway/app.py").read_text()
check("async def lean_verify(" in src_app and '"lean_verify": (op_lean_verify, True)' in src_app, "lean_verify is an MCP tool and REST op")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
