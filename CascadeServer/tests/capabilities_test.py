"""lab_status reports the server's capabilities so a client can tell whether its cached tool list is current.
    python3 CascadeServer/tests/capabilities_test.py      (needs the gateway's requirements)
"""
import os, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = tempfile.mkdtemp(prefix="caps-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C  # noqa: E402
P = F = 0
def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:200]}]" if not c else ""))
names = sorted(t.name for t in A.mcp._tool_manager.list_tools())
A.PRINCIPAL.set(C.Principal("t1", "oauth:ChatGPT", ["inspect", "source", "experiment", "lean", "bank"]))
c = A.capabilities()
check(c["tools"] == len(names) and c["names"] == names and len(c["tools_digest"]) == 12, "reports every tool and a digest")
lack = c["needs_permissions_you_lack"]
check("research_record" in lack.get("memory", []) and "library_search" in lack.get("library", [])
      and "bank_draw" not in sum(lack.values(), []), "names the tools this connection's permissions don't cover", lack)
check(all(A.tool_scope(n) in C.SCOPES or A.tool_scope(n) == "any" for n in names), "every tool maps to a real permission")
mine = ["mcp__Cascade_Lab__" + n for n in names if n not in ("research_review", "bank_find")] + ["mcp__Cascade_Lab__gone"]
c = A.capabilities(mine)
check(c["missing_from_your_client"] == ["bank_find", "research_review"] and c["unknown_to_server"] == ["gone"]
      and c["current"] is False, "compares the client's own list: missing and stale tools", c)
check(A.capabilities(names)["current"] is True, "a current client is told so")
check("Refresh" in c["how_to_refresh"]["ChatGPT"], "says how to refresh")
check("--ops" in c["how_to_refresh"]["Claude"] and "new session" in c["how_to_refresh"]["Claude"], "Claude: a new session refreshes; a reconnect keeps ops only with a --ops code (notes S-9)")
A.PRINCIPAL.set(C.Principal("t2", "admin", ["admin"]))
check(A.capabilities()["needs_permissions_you_lack"] == {}, "an admin token lacks nothing")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
