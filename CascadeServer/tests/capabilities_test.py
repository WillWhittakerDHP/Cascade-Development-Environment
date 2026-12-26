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
check("review_declaration" in lack.get("memory", []) and "library_search" in lack.get("library", [])
      and "bank_draw" not in sum(lack.values(), []), "names the tools this connection's permissions don't cover", lack)
check(all(A.tool_scope(n) in C.SCOPES or A.tool_scope(n) == "any" for n in names), "every tool maps to a real permission")
mine = ["mcp__Cascade_Lab__" + n for n in names if n not in ("review_declaration", "bank_find")] + ["mcp__Cascade_Lab__gone"]
c = A.capabilities(mine)
check(c["missing_from_your_client"] == ["bank_find", "review_declaration"] and c["unknown_to_server"] == ["gone"]
      and c["current"] is False, "compares the client's own list: missing and stale tools", c)
check(A.capabilities(names)["current"] is True, "a current client is told so")
check("Refresh" in c["how_to_refresh"]["ChatGPT"], "says how to refresh")
check("Refresh tools list" in c["how_to_refresh"]["Claude"] and "Do not reconnect" in c["how_to_refresh"]["Claude"] and "Cascade Lab" in c["how_to_refresh"]["Claude"],
      "Claude: the connector's own refresh, never a reconnection")
check(not any(n.startswith("ops_") for n in names), "the Lab connector lists no operations tool")
# CE-21 L0: current names, obsolete parameters. A client that lists every tool but holds find_related_mathlib_results
# without `pattern` (the pre-CE-17 schema) is told so; one that does not list parameters is told what was compared.
fr = sorted([t for t in A.mcp._tool_manager.list_tools() if t.name == "find_related_mathlib_results"][0].parameters["properties"])
check("pattern" in fr, "the server's find_related_mathlib_results has `pattern`", fr)
old_schema = [n for n in names if n != "find_related_mathlib_results"] + [
    "mcp__Cascade_Lab__find_related_mathlib_results(" + ", ".join(p for p in fr if p != "pattern") + ")"]
c = A.capabilities(old_schema)
check(c["missing_from_your_client"] == [] and c["current"] is False
      and c["stale_parameters"] == {"find_related_mathlib_results": {"missing_from_your_client": ["pattern"],
                                                                     "unknown_to_server": []}}
      and "1 tool" in c["compared"] and "refresh" in c["stale_parameters_note"],
      "current names but an obsolete parameter list: not current, and names the missing parameter", c)
c = A.capabilities([n for n in names if n != "find_related_mathlib_results"]
                   + ["find_related_mathlib_results(" + ", ".join(fr) + ", gone_param)"])
check(c["stale_parameters"]["find_related_mathlib_results"]["unknown_to_server"] == ["gone_param"]
      and c["current"] is False, "a parameter the server no longer has is reported as unknown to the server", c)
c = A.capabilities([n for n in names if n != "find_related_mathlib_results"]
                   + ["find_related_mathlib_results(" + ", ".join(f"{p}: str" for p in reversed(fr)) + ")"])
check(c["current"] is True and c["stale_parameters"] == {},
      "parameter order and `name: type` annotations don't matter", c)
c = A.capabilities(names)
check(c["current"] is True and "names only" in c["compared"] and c["stale_parameters"] == {},
      "names alone: current, and says only names were compared (so `current` claims no more than that)", c)
check("name(param" in A.capabilities()["check"], "without my_tools, says how to compare parameters")
check(A.parse_my_tools(["mcp__Cascade_Lab__lab_status()", "x(a,b", 7]) == (["lab_status", "x(a,b"], {"lab_status": []}),
      "parsing: an empty parameter list counts; an unreadable entry is kept as given", A.parse_my_tools(["x(a,b"]))
A.PRINCIPAL.set(C.Principal("t2", "admin", ["admin"]))
check(A.capabilities()["needs_permissions_you_lack"] == {}, "an admin token lacks nothing")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
