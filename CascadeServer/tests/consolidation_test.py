"""The gateway's pointers into the consolidation index (lab_status, inspect_definition, search_theorems).
    python3 CascadeServer/tests/consolidation_test.py      (needs the gateway's requirements)
The committed index (CascadeMemory/consolidation/index) is read as the server reads it: from the repository checkout.
"""
import json, os, shutil, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = tempfile.mkdtemp(prefix="consolidation-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw", CASCADE_REPO_SNAPSHOT=str(REPO))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, consolidation as CO, core as C  # noqa: E402
P = F = 0
def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))
INDEX = REPO / CO.DIR
meta = json.loads((INDEX / "META.json").read_text())
fams = {}
for name in meta["files"]:
    if name.startswith("families."):
        fams.update(json.loads((INDEX / name).read_text()))
check(meta["schema"] == CO.SCHEMA and fams, "the committed index is the format the gateway reads")
s = CO.status()
check(s and s["revision"] == meta["source"]["revision"] and s["foundation"] == meta["source"]["foundation"]
      and s["families"] == len(fams) and "existing.py" in s["ask"] and "read-only" in s["ask"]
      and 'consolidate.py" ["plan", TARGET]' in s["ask"],
      "lab_status: revision, build, size and how to ask", s)
check(A._structural_status().get("consolidation") == s, "lab_status carries it beside the structural index")
some = next(f for f in fams.values() if f.get("standing") and f.get("survivor"))
member = some["members"][0]["name"]
got = CO.for_name(member)
row = next(r for r in got["families"] if r["id"] == some["id"])
check(row["class"] == some["class"] and row["standing"] == some["standing"]["status"]
      and row["survivor"] == some["survivor"]["name"] and "existing.py" in got["next"],
      "inspect_definition: the family, its standing and survivor, and where to read more", got)
gone = json.loads((INDEX / "survivors.json").read_text())
if gone:
    g = CO.for_name(gone[0]["old"])
    check(g and g["deleted_in_consolidation"][0]["survivor"] == gone[0]["survivor"], "a deleted name gives its survivor", g)
check(CO.for_name("Nat.add_comm") is None, "a name in no family gets no field")
res = {"results": [{"name": member, "kind": "def"}, {"name": "Nat.add_comm", "kind": "theorem"}], "build": "x"}
before = json.loads(json.dumps(res))
CO.for_results(res)
check(list(res["consolidation"]["in_a_family"]) == [member] and {k: v for k, v in res.items() if k != "consolidation"} == before,
      "search_theorems: names the returned members and changes nothing else", res)
res = {"results": [{"name": "Nat.add_comm"}]}
CO.for_results(res)
check("consolidation" not in res, "a result with no member gets no field")
# a missing or foreign index adds nothing
empty = tempfile.mkdtemp(prefix="consolidation-none-")
C.REPO_SNAPSHOT = Path(empty)
check(CO.status() is None and CO.for_name(member) is None and "consolidation" not in A._structural_status(),
      "no index in the checkout: no field anywhere")
(Path(empty) / CO.DIR).mkdir(parents=True)
(Path(empty) / CO.DIR / "META.json").write_text(json.dumps({"schema": "SOMETHING-ELSE"}))
check(CO.status() is None and CO.for_name(member) is None, "an index of another format: no field")
C.REPO_SNAPSHOT = REPO
check(CO.for_name(member) is not None, "the index is read again when the checkout has it")
instr = A.mcp.instructions
check("existing.py" in instr and "read-only" in instr, "the server instructions name the route")
check('consolidate.py beside it (["plan", TARGET]' in instr, "and the call to make after a change")
tools = {t.name: t.description for t in A.mcp._tool_manager.list_tools()}
check("existing.py" in tools["python_script"] and 'consolidate.py with args ["plan", TARGET]' in tools["python_script"]
      and "consolidation" in tools["search_theorems"]
      and "consolidation" in tools["inspect_definition"], "the tool descriptions name it")
shutil.rmtree(T, ignore_errors=True); shutil.rmtree(empty, ignore_errors=True)
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
