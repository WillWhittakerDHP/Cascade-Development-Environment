"""A synthetic laboratory for the tests of the gateway's tools: a bank, a Library and a commission store, each its own
service, a development repository with its mirror, and the gateway imported over them. Importing it starts them; `run(main)`
runs a test and stops them. Nothing here comes from a live store.
"""
import asyncio
import copy
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="synthetic-lab-"))
MARK = "PLANTED we suspect that the gauge lemma was never worth repairing"
subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeLab/bin/cascadelab"), "bank", "init-synthetic", str(root / "bank/wd"),
                "--cases", "80"], check=True, stdout=subprocess.DEVNULL, env={**os.environ, "HOME": str(root)})
(root / "bank/requests").mkdir()
for d in ("code", "library", "memory", "gw/workspaces", "srv/state"):
    (root / d).mkdir(parents=True)
for f in ("bank/cascade_bank_service.py", "library/cascade_library_service.py"):
    shutil.copy(REPO / "CascadeServer" / f, root / "code")
shutil.copy(REPO / "CascadeMemory/consolidation/resolver.py", root / "code/cascade_resolver.py")
ROWS = {n: {"name": n, "kind": "theorem", "sig": f"theorem {n} (g : Gauge) (h : oneSource g) (h1 : readOnce g) : calibrated g → settles g", "file": "T.lean", "line": 1, "digests": {k: (c + str(i)) * 16 for i, k in enumerate(("statement", "closure", "gloss"))}} for n, c in (("T.main", "a"), ("T.other", "b"))}
(root / "resolver.json").write_text(json.dumps({"schema": "CASCADE-RESOLVER-2", "present": {
    n: [["T", "T.lean", *(r["digests"][k] for k in ("statement", "closure", "gloss"))]] for n, r in ROWS.items()}}))
(root / "VERSIONS.json").write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
ENV = dict(CASCADE_BANK_ROOT=str(root / "bank"), CASCADE_BANK_SOCKET=str(root / "bank.sock"), CASCADE_BANK_LAB=str(REPO / "CascadeLab"),
           CASCADE_LIBRARY_ROOT=str(root / "library"), CASCADE_LIBRARY_SOCKET=str(root / "library.sock"), CASCADE_RESOLVER_TABLE=str(root / "resolver.json"),
           CASCADE_RESEARCH_ROOT=str(root / "memory"), CASCADE_COMMISSIONS_ROOT=str(root / "commissions"), CASCADE_RESEARCH_SOCKET=str(root / "research.sock"), CASCADE_RESEARCH_REMOTE="",
           CASCADE_VERSIONS_JSON=str(root / "VERSIONS.json"), CASCADE_REPO_SNAPSHOT=str(REPO),
           CASCADE_ROOT=str(root / "srv"), CASCADE_GW_STATE=str(root / "gw"), CASCADE_LESSONS_SOCKET=str(root / "none.sock"))
os.environ.update(ENV)
services = [subprocess.Popen([sys.executable, "-I", "-B", str(root / "code" / f)], stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
            for f in ("cascade_bank_service.py", "cascade_library_service.py")]
spec = importlib.util.spec_from_file_location("rsvc", REPO / "CascadeServer/research/cascade_research_service.py")
RS = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RS)
RS.init_commissions()
RS.log = lambda *a, **k: None
RS.Handler.log_message = lambda *a, **k: None
threading.Thread(target=RS.Server(RS.SOCK, RS.Handler).serve_forever, daemon=True).start()
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import access as AX, app as A, core as C, facts as F  # noqa: E402


class Facts:
    closures = property(lambda self: {r["digests"]["closure"]: [m for m, x in ROWS.items() if x["digests"]["closure"] == r["digests"]["closure"]]
                                      for r in ROWS.values()})
    get = staticmethod(lambda n: ROWS.get(n))
    stated_with = staticmethod(lambda d: [n for n, r in ROWS.items() if r["digests"]["statement"] == d])


F.load = lambda *a: (Facts(), None)
SCOPES = ["bank", "experiment", "inspect", "lean", "library", "memory", "source"]          # an investigator's
ME = C.Principal("t1", "oauth:Claude", SCOPES)
A.PRINCIPAL.set(ME)
COUNT = {"PASS": 0, "FAIL": 0}
N = iter(range(10 ** 6))


def ok(cond, name, extra=""):
    COUNT["PASS" if cond else "FAIL"] += 1
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:900]}]" if not cond else ""))


class Request:
    method = "POST"

    def __init__(self, op, body):
        self.path_params, self.body = {"op": op}, body

    async def json(self):
        return copy.deepcopy(self.body)


async def call(tool, args, rest=False):
    """(whether it was accepted, everything the caller is told)"""
    try:
        if rest:
            r = await asyncio.wait_for(A.rest(Request(tool, args)), 60)
            return r.status_code == 200, r.body.decode()
        r = await asyncio.wait_for((A.ops_mcp if tool in A.OPS_REST else A.mcp).call_tool(tool, copy.deepcopy(args)), 60)
        return not getattr(r, "is_error", False), json.dumps(getattr(r, "structured_content", None), default=str) + "".join(getattr(c, "text", "") for c in r.content)
    except Exception as e:  # noqa: BLE001 — a refusal is an answer too, and is searched like one
        return False, f"{type(e).__name__}: {e}" + (f" ({e.__cause__!r})" if type(e).__name__ == "UnexpectedToolError" else "")


async def offered():
    """Every tool, of both connectors: Cascade Lab and Cascade Ops."""
    return [*await A.mcp.list_tools(), *await A.ops_mcp.list_tools()]


def operator(name="engineering", scopes=("ops", "release"), owner=False, may=None):
    """A connection that operates the server, holding every permission (or `may`)."""
    AX.start("t-operator", name, dict.fromkeys(AX.KEYS if may is None else may), "test")
    return C.Principal("t-operator", name, [*SCOPES, *scopes], owner, "t-operator")


def origin():
    """A development repository, its mirror, and a host that makes checkouts as plain directories."""
    src, host = root / "origin", root / "host.sh"
    src.mkdir()
    g = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True)  # noqa: E731
    g("init", "-qb", "main")
    for d in ("CascadeMemory", "ci"):
        (src / d).mkdir()
    (src / "CascadeMemory/Old.lean").write_text(f"-- {MARK}\ntheorem old : True := trivial\n")
    g("add", "-A"); g("commit", "-qm", "an earlier tree, which does not say that it is served"); g("rm", "-q", "CascadeMemory/Old.lean")
    (src / "CascadeMemory").mkdir(exist_ok=True)
    (src / "CascadeMemory/A.lean").write_text("theorem a : True := trivial\n")
    (src / "ci/tree.json").write_text('{"served": true}\n')
    g("add", "-A"); g("commit", "-qm", "one")
    C.MIRROR.parent.mkdir(parents=True)
    subprocess.run(["git", "clone", "-q", "--bare", str(src), str(C.MIRROR)], check=True)
    for d in (C.WS_ROOT, C.STATE / "git"):
        d.mkdir(parents=True, exist_ok=True)
    host.write_text(f'set -eu\ncase "$1" in\nws-create*) mkdir -p "{C.WS_ROOT}/$2/repo";;\nws-retire) mv "{C.WS_ROOT}/$2" "{C.WS_ROOT}/retired-$2";;\nesac\n')
    C.JOB_CMD, C.REPO_URL = ["sh", str(host)], str(src)
    C.ordinary_build_name = lambda *a: "ordinary"
    C.foundation_identity = lambda *a: {"status": "verified-build", "release": "1.0.0", "build_id": "local", "toolchain": {"elan": "local"}}

    def push(ws, branch, head="HEAD"):
        subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "push", "-q", str(src), f"{head}:refs/heads/{branch}"], check=True)
        return {"pushed": True}
    C.push_branch = push


def run(main):
    try:
        for _ in range(100):
            if (root / "bank.sock").exists() and (root / "library.sock").exists():
                break
            time.sleep(0.1)
        asyncio.run(main())
    finally:
        for p in services:
            p.terminate()
        if not COUNT["FAIL"]:
            shutil.rmtree(root, ignore_errors=True)
    print(f"\n{COUNT['PASS']} passed, {COUNT['FAIL']} failed")
    sys.exit(bool(COUNT["FAIL"]))
