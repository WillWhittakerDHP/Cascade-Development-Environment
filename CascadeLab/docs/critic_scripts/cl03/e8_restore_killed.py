"""E8: `bank branch` killed after the ledger is written but before `restored`/`branch_from` are appended (simulated
by os._exit at that point) leaves a complete, writable WD that calls itself branch 'main', has no branch marker,
passes status, and can draw.  The rmtree cleanup in restore() does not run on a kill."""
import sys, json, os, subprocess; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e8_main"); draw(main, "P0", "B0")
s0 = OUT / "tmp" / "e8_s0.json"; cl("bank", "export", main, s0, check=0)
tgt = fresh("e8_branch")
code = f"""
import os, sys; sys.path.insert(0, {str(LAB)!r})
from cascadelab.bank import workflow as w, portable as P
orig = w._locked
def killer(wd):
    os._exit(9)          # the process dies here (after _save_ledger, before the restored/branch_from events)
w._locked = killer
P.restore({str(s0)!r}, {str(tgt)!r}, branch="agentX")
"""
p = subprocess.run([sys.executable, "-I", "-c", code], env=ENV); print("killed rc", p.returncode)
rc, st, _ = cl("bank", "status", tgt)
print("status rc", rc, "ok", st["ok"], "branch", st["branch"], "last events", st["events"][-2:])
print("draw in the half-made branch:", draw(tgt, "PX", "BX", seed="x"))
