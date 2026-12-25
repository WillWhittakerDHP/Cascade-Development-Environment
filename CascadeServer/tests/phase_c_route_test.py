"""Phase C commissions at the gateway: each opens on one revision of the corpus, reads that revision alone, and
writes nothing into the bank or the Library when it is a trial. The registry is a throwaway instance of the real service.
    python3 CascadeServer/tests/phase_c_route_test.py      (needs the gateway's requirements and PyYAML)
"""
import asyncio, json, os, subprocess, sys, tempfile, time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="phase-c-test-"))
vj = root / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
SVC, sock = REPO / "CascadeServer/research/cascade_research_service.py", str(root / "s.sock")
(root / "r").mkdir()
env = dict(CASCADE_RESEARCH_ROOT=str(root / "r"), CASCADE_COMMISSIONS_ROOT=str(root / "c"), CASCADE_RESEARCH_SOCKET=sock, CASCADE_VERSIONS_JSON=str(vj))
proc = subprocess.Popen([sys.executable, "-I", "-B", str(SVC)], env={**os.environ, **env}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
for _ in range(100):
    if Path(sock).exists():
        break
    time.sleep(0.1)
os.environ.update(env, CASCADE_ROOT=str(root / "srv"), CASCADE_GW_STATE=str(root / "gw"))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import consolidation as CO, core as C, edition as ED, research as R, trials as TR  # noqa: E402

passed = failed = 0
P = C.Principal("t1", "test", ["admin"])
REV = "ab" * 20


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:500]}]" if not cond and extra else ""))


def said(coro):
    try:
        return asyncio.run(coro)
    except Exception as e:  # noqa: BLE001
        return {"error": f"{type(e).__name__}: {e}"}


def call(path, body=None, write=False): return said(R.call(P, path, dict(body or {}), write=write))
def opened(cid, **k): return call("/commission/open", {"commission": cid, "text": "# T", **k}, write=True)


async def gated(name, **a):
    await TR.gate(name, a)
    return ED.PIN.get()


try:
    for cid in ("CT-01", "C001"):
        ok("on a revision of the corpus" in opened(cid).get("error", ""), f"{cid} without a revision is refused")
    ok("error" in opened("CT-10", store="corpus:abc") and "error" in opened("CT-10", store="edition:c-trial-1"), "a revision is a full commit, and nothing else is a store")
    ok("error" in opened("CE-92", store="corpus:" + REV), "an ordinary commission does not open on one")
    ok(call("/commission/list")["open"] == [], "nothing was written")
    ok(opened("CE-90").get("phase") == "E", "an ordinary one opens")
    r = opened("CT-10", store="corpus:" + REV)
    ok(r.get("store") == "corpus:" + REV and r.get("phase") == "C", "CT-10 opens on a corpus revision", r)
    ok(json.loads(TR.PINS.read_text())[REV]["commissions"] == ["CT-10"], "and the refresh job is asked for its edition")
    ok("already registered" in opened("CT-10", store="corpus:" + "cd" * 20).get("error", ""), "it is not opened again on another")
    st = call("/commission/status", {"commission": "CT-10"})
    ok(st.get("store") == "corpus:" + REV and st["commission"]["corpus_revision"] == REV, "its record says which", st)
    ok(said(gated("landscape", commission="CT-10")) == REV and said(gated("landscape", commission="CE-90")) is None, "a corpus tool reads the pinned revision, for it alone")

    async def ask():
        await TR.gate("existing", {"commission": "CT-10"})
        return CO.for_name("Cascade.Relational.comp") or await CO.ask("name", ["--", "Cascade.Relational.comp"])
    ok("not read in its place" in str(said(ask())), "without its edition, not the committed index either")
    for name, more in (("sweep_candidates", {}), ("library_register", {}), ("bank_draw", {}), ("search_theorems", {"match": "loogle"}),
                       ("search_theorems", {"population": "adopted"}), ("a_new_tool", {})):
        ok("Unrouted" in str(said(gated(name, commission="CT-10", **more))), f"{name} {more or ''} is refused under it")
    ok("Unrouted" in str(said(gated("landscape", commission="CT-77"))), "and everything under one nobody opened")
    # one opened before revisions were kept: only its record
    R._register("CT-02", "edition:c-old")
    ok("Unrouted" in str(said(gated("landscape", commission="CT-02"))) and said(gated("commission_status", commission="CT-02")) is None, "one without a revision has its record alone")

    b = lambda op: said(R.bind(P, "CT-10", "lead", op))  # noqa: E731
    ok(all("never writes the real bank" in b(x).get("error", "") for x in ("bank_draw", "bank_note", "library_register:source")), "a trial draws nothing, and writes nothing into bank or Library")
    ok(b("bank_open").get("commission") == "CT-10" and b("workspace_create").get("role") == "lead", "it may open a case for reference, and make a workspace")

    dg = {"name": "X.t", "statement": "a" * 32, "closure": "b" * 32, "gloss": None}
    rv = lambda com, **k: call("/decl/review", {"declarations": [dg], "verdict": "stands", "text": "read", "commission": com, "participant_id": "lead", **k}, write=True)  # noqa: E731
    seen = lambda com: [x["commission"] for x in call("/decl/reviews", {"names": ["X.t"], "viewer": com})["reviews"]]  # noqa: E731
    r = rv("CT-10"); time.sleep(1.1); rv("CE-90")
    ok(r.get("review_id") and seen("CE-90") == seen(None) == ["CE-90"], "production never sees a trial's review", (r, seen(None)))
    ok(seen("CT-10") == ["CT-10"], "the trial sees its own, and nothing filed in production after it opened", seen("CT-10"))
    ok("not one this commission can see" in rv("CE-90", answers=[r["review_id"]]).get("error", ""), "nor can production answer it")
finally:
    proc.terminate(); proc.wait()
ok("not running" in call("/commission/list").get("error", "") and "error" in said(R.bind(P, "CE-90", "lead", "bank_draw")), "with the registry down, reads say so and writes are refused")
print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
