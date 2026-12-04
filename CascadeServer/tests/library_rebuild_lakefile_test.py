# Local test of library_rebuild mode=lakefile's gateway-side checks (no server needed; resolves the release tag
# with git ls-remote): python3 -I library_rebuild_lakefile_test.py
# The sandbox side (elab.py lakebuild) needs a foundation and is tested on the server.
import sys, types, json, os, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(REPO, "CascadeServer", "gateway"))
import cascade_gateway  # package
core = types.ModuleType("cascade_gateway.core")
class GatewayError(Exception): pass
class NotFound(GatewayError): pass
class Forbidden(GatewayError): pass
import re as _re
core.GatewayError, core.NotFound, core.Forbidden = GatewayError, NotFound, Forbidden
core.REQUEST_ID_RE = _re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")   # library.py imports research.py, which reads it
W = tempfile.mkdtemp()
def put(p, text):
    os.makedirs(os.path.dirname(os.path.join(W, p)), exist_ok=True); open(os.path.join(W, p), "w").write(text)
put("C/P/lakefile.toml", 'name = "comp"\n[[require]]\nname = "mathlib"\ngit = "https://github.com/leanprover-community/mathlib4"\nrev = "56a005855ea17e0b0958f73ec801ae140b0a1679"\n')
put("C/P/Comp/A.lean", "")
put("C/P/bridge/lakefile.toml", 'name = "br"\n[[require]]\nname = "cascade"\ngit = "https://github.com/WillWhittakerDHP/Cascade"\nrev = "04b282e653fe54fe4cfa087ea5e3ea605a0f80c6"\nsubDir = "NATIVE/LEAN"\n\n[[require]]\nname = "comp"\npath = ".."\n')
put("C/P/bridge/Br/B.lean", "")
def read_file(ws, path):
    p = os.path.join(W, path)
    if not os.path.isfile(p): raise NotFound("no such file")
    return open(p).read()
core.read_file = read_file
core.versions = lambda: json.load(open(os.path.join(REPO, "VERSIONS.json")))
sys.modules["cascade_gateway.core"] = core
src = open(os.path.join(REPO, "CascadeServer/gateway/cascade_gateway/library.py")).read()
mod = types.ModuleType("cascade_gateway.library"); mod.__package__ = "cascade_gateway"
exec(compile(src, "library.py", "exec"), mod.__dict__)
L = mod
P = F = 0
def check(c, n, x=""):
    global P, F
    print(("PASS " if c else "FAIL ") + n, "" if c else x); P += c; F += (not c)
frm = {"lean": {"path": "C/P/Comp/A.lean"}, "build": {"lakefile": "C/P/lakefile.toml (requires Mathlib only)"}}
brg = {"lean": {"path": "C/P/bridge/Br/B.lean"}, "build": {}}
check(L._find_lakefile("ws", frm, None) == "C/P", "lakefile from record build.lakefile (with trailing note)")
check(L._find_lakefile("ws", brg, None) == "C/P/bridge", "lakefile found by climbing from the Lean file")
cl = L._closure("ws", "C/P/bridge")
check([d for d, _ in cl] == ["C/P/bridge", "C/P"], "closure follows path requires", cl)
pins = L._check_cascade_pin(cl, "1.0.0")
check(len(pins) == 1 and pins[0]["commit"] == "04b282e653fe54fe4cfa087ea5e3ea605a0f80c6", "cascade pin equals release tag v1.0.0 commit", pins)
check(L._check_cascade_pin(L._closure("ws", "C/P"), "1.0.0") == [], "companion has no cascade pin")
lf = W + "/C/P/bridge/lakefile.toml"; orig = open(lf).read()
open(lf, "w").write(orig.replace("04b282e653fe54fe4cfa087ea5e3ea605a0f80c6", "deadbeef"))
try: L._check_cascade_pin(L._closure("ws", "C/P/bridge"), "1.0.0"); check(False, "wrong cascade rev refused")
except GatewayError as e: check("pinned to deadbeef" in str(e), "wrong cascade rev refused", e)
open(lf, "w").write(orig.replace("WillWhittakerDHP/Cascade\"", "someone/Fork\""))
try: L._check_cascade_pin(L._closure("ws", "C/P/bridge"), "1.0.0"); check(False, "wrong cascade repo refused")
except GatewayError as e: check("not the release repository" in str(e), "wrong cascade repo refused", e)
open(lf, "w").write(orig.replace('path = ".."', 'path = "../../../.."'))
try: L._closure("ws", "C/P/bridge"); check(False, "path requirement leaving workspace refused")
except GatewayError as e: check("leaves the workspace" in str(e), "path requirement leaving the workspace refused", e)
open(lf, "w").write(orig)
print(f"{P} passed, {F} failed"); sys.exit(1 if F else 0)
