"""Working editions (CE-23): the gateway routes a Phase C commission's calls to its isolated edition of the research
memory, and production never sees them. Two throwaway memories (a production stand-in and an edition) run as
subprocesses on temporary sockets; nothing here touches a live memory.
    python3 CascadeServer/tests/editions_route_test.py      (needs the gateway's requirements and PyYAML)

Checks: a commission opened with store="edition:<name>" lives only there; reads and writes that name it (in the body,
or only as the call's attribution) reach the edition; an unrelated control commission and its card stay in
production, and an edition card is invisible to ordinary retrieval; a bad edition name and a stopped edition are
refused with a clear error; a successor opened in the edition continues its predecessor there.
"""
import asyncio
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="editions-test-"))
vj = root / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
SVC = REPO / "CascadeServer/research/cascade_research_service.py"
EDRUN = str(root / "run/cascade-research-edition")


def start(name, sock, edition=None):
    env = {**os.environ, "CASCADE_RESEARCH_ROOT": str(root / name), "CASCADE_RESEARCH_SOCKET": sock,
           "CASCADE_RESEARCH_REMOTE": "", "CASCADE_VERSIONS_JSON": str(vj), "CASCADE_RESEARCH_ORGANIZATION": "1",
           "CASCADE_RESEARCH_FORMAT": str(REPO / "CascadeServer/research/FORMAT.md"),
           **({"CASCADE_RESEARCH_EDITION": edition} if edition else {})}
    Path(sock).parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, "-I", "-B", str(SVC), "init"], env=env, check=True, stdout=subprocess.DEVNULL)
    p = subprocess.Popen([sys.executable, "-I", "-B", str(SVC)], env=env, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL)
    for _ in range(100):
        if Path(sock).exists():
            break
        time.sleep(0.1)
    return p


prod_sock = str(root / "run/cascade-research/research.sock")
ed_sock = f"{EDRUN}-c-trial-1/research.sock"
procs = [start("prod", prod_sock), start("edition", ed_sock, "c-trial-1")]
os.environ.update(CASCADE_RESEARCH_SOCKET=prod_sock, CASCADE_RESEARCH_EDITIONS_RUN=EDRUN,
                  CASCADE_RESEARCH_PILOT_SOCKET=str(root / "run/pilot/research.sock"))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import core as C  # noqa: E402
from cascade_gateway import research as R  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


class P:                       # a principal as the gateway passes it
    name, is_owner, scopes = "test", False, {"memory", "research", "bank", "library"}


def call(path, body=None, write=False, attributed=None):
    async def go():
        C.CALL.set(("test", "test", attributed))
        R._EDITION_COMS["at"] = 0.0
        try:
            return await R.call(P(), path, dict(body or {}), write=write)
        except Exception as e:  # noqa: BLE001
            return {"error": f"{type(e).__name__}: {e}"}
    return asyncio.run(go())


C.require = lambda principal, scope: None          # scopes are not under test here
try:
    ok(R.editions() == ["c-trial-1"], "the running edition is discovered from its socket", R.editions())
    r = call("/commission/open", {"commission": "CT-01", "text": "# Trial\n\nReconstruct a subject.",
                                  "store": "edition:c-trial-1"}, write=True)
    ok(r.get("phase") == "C" and r.get("store") == "edition:c-trial-1", "CT-01 opens in the edition", r)
    r = call("/commission/open", {"commission": "CE-90", "text": "# Control\n\nAn unrelated control."}, write=True)
    ok("error" not in r and r.get("store") is None, "a control commission opens in production", r)
    st = call("/commission/status", {"commission": "CT-01"})
    ok(st.get("store") == "edition:c-trial-1" and st["commission"]["id"] == "CT-01",
       "commission_status naming CT-01 reaches the edition", st)
    prod_ids = asyncio.run(R._request("POST", "/commission/list", {}, sock=prod_sock))[1]["ids"]
    ok("CT-01" not in prod_ids and "CE-90" in prod_ids, "production holds the control, not the edition's commission", prod_ids)
    card = {"kind": "note", "grade": "remarked", "title": "Edition-only remark",
            "claim": "A remark written inside the working edition.", "concepts": ["editionprobe"],
            "commission": "CT-01", "participant_id": "lead"}
    r = call("/create", card, write=True)
    ok(r.get("store") == "edition:c-trial-1" and r.get("id"), "a write under CT-01 lands in the edition", r)
    ed_id = r.get("id")
    r = call("/create", dict(card, title="Control remark", claim="A remark in production.", commission="CE-90"), write=True)
    ok(r.get("store") is None and r.get("id"), "a write under the control lands in production", r)
    ctl_id = r.get("id")
    on_prod = call("/on", {"concept": "editionprobe"})
    on_attr = call("/on", {"concept": "editionprobe"}, attributed="CT-01")
    txt_p, txt_a = json.dumps(on_prod), json.dumps(on_attr)
    ok(ed_id not in txt_p and ctl_id in txt_p, "ordinary retrieval sees the control, never the edition's card", txt_p[:300])
    ok(ed_id in txt_a and ctl_id not in txt_a and on_attr.get("store") == "edition:c-trial-1",
       "a read attributed to CT-01 (commission only on the call) reads the edition", txt_a[:300])
    r = call("/get", {"id": ed_id, "store": "production"}, attributed="CT-01")
    ok("error" in r, "store=production overrides the attribution: the edition card is not in production", r)
    r = call("/commission/open", {"commission": "CT-02", "text": "# Successor", "continues": "CT-01",
                                  "store": "edition:c-trial-1"}, write=True)
    ok(r.get("continues") == "CT-01" and r.get("store") == "edition:c-trial-1", "a successor continues CT-01 in the edition", r)
    st = call("/commission/status", {"commission": "CT-02"})
    ok((st.get("predecessor") or {}).get("commission") == "CT-01", "the successor sees its predecessor", st.get("predecessor"))
    r = call("/on", {"concept": "x", "store": "edition:Bad_Name"})
    ok("edition" in r.get("error", ""), "a malformed edition name is refused", r)
    r = call("/on", {"concept": "x", "store": "edition:c-gone"})
    ok("not running" in r.get("error", ""), "an edition that isn't running is said to be", r)
    async def bound():
        R._EDITION_COMS["at"] = 0.0
        return await R.bind(P(), "CT-01", "lead", "workspace_create")
    b = asyncio.run(bound())
    ok(b.get("commission") == "CT-01" and b.get("role") == "lead", "binding a workspace write to CT-01 checks it in the edition", b)
    st = asyncio.run(R._request("GET", "/status", {}, sock=ed_sock))[1]
    ok(st.get("edition") == "c-trial-1", "the edition's service says it is an edition", st.get("edition"))
finally:
    for p in procs:
        p.terminate()
print(f"\n{passed} passed, {failed} failed  ({root})")
sys.exit(1 if failed else 0)
