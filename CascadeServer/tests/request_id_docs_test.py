"""Every MCP tool that takes a request id states the rule, and the rule matches what the services enforce.
    python3 CascadeServer/tests/request_id_docs_test.py      (needs the gateway's requirements)
"""
import asyncio
import os
import re
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = tempfile.mkdtemp(prefix="rid-docs-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C  # noqa: E402

passed = failed = 0


def check(cond, name):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name)


tools = asyncio.run(A.mcp.list_tools())
taking = [t for t in tools if A.REQUEST_ID_PARAMS & set(t.input_schema.get("properties", {}))]
check(len(taking) >= 25, f"{len(taking)} tools take a request id")
for t in taking:
    check(C.REQUEST_ID_RULE in t.description and t.description.count(C.REQUEST_ID_RULE) == 1,
          f"{t.name} states the request-id rule once")
others = [t.name for t in tools if t not in taking and "6-64" in (t.description or "")]
check(not others, "no other tool claims a request-id rule")
check(not any(re.search(r"6-64 (?:characters )?of \[A-Za-z0-9._-\]\)?[.;]", t.description) and
              "starting with a letter" not in t.description for t in tools),
      "no tool states the rule without its first-character condition")

# the stated rule is the enforced one, in every service
for svc in ("bank/cascade_bank_service.py", "research/cascade_research_service.py",
            "library/cascade_library_service.py"):
    src = (REPO / "CascadeServer" / svc).read_text()
    check(r'^[A-Za-z][A-Za-z0-9._-]{5,63}$' in src, f"{svc} enforces the same pattern")
R = C.REQUEST_ID_RE
for ok_id in ("b3a14-critic-001", "abcdef", "A" * 64, "x.y_z-1"):
    check(bool(R.match(ok_id)), f"accepted: {ok_id[:20]}")
for bad in ("1abcdef", "9b3a14-x", "abcde", "A" * 65, "-abcdef", ".abcdef", "has space", "slash/no", "colon:no", "ünïcode"):
    check(not R.match(bad), f"refused: {bad[:20]}")
print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
