"""E12: the branch name is used unsanitised in a path on reconcile: prereg bytes are written outside the WD."""
import sys, json, os; sys.path.insert(0, "/home/claude/agents/critic/out")
from h import *
main = synth("e12_main"); s0 = OUT / "tmp" / "e12_s0.json"; cl("bank", "export", main, s0, check=0)
br = fresh("e12_br"); name = "x/../../../../../tmp/critic_escape_e12"
cl("bank", "branch", s0, br, "--branch", name, check=0)
prereg(br, "PB", "BB")
bs = OUT / "tmp" / "e12_b.json"; cl("bank", "export", br, bs, check=0)
print(cl("bank", "reconcile", main, bs)[0])
p = (main / "prereg" / f"branch-{name}" / "PB.json")
print("written at", os.path.realpath(p), os.path.exists(p))
