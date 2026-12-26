"""Deleting a commission through the gateway, over a synthetic bank, Library and registry: what the tool shows, what it asks
of the connection, that everything depending on a commission stops it and is listed, and that nothing of it is left.
    python3 CascadeServer/tests/commission_delete_test.py      (needs the gateway's requirements and PyYAML)
The registry's own part (replayed requests, interruption at each step) is research/commissions_test.py's.
"""
import json
import types

from synthetic_lab import A, C, N, RS, call, ok, run
from cascade_gateway import deletion as DE, leads as LE, library as L, ops as OP, pointofuse as PU, research as R, trials as TR

HELD = {"read", "commissions"}


def require(principal, capability, resource=None):
    if capability not in HELD:
        raise C.GatewayError(f"this connection does not hold {capability}")
    return {}


OP.AX = types.SimpleNamespace(require=require)              # what a connection holds is access's own matter
C.UNIT_ACTIVE = ["false"]
PHONE = C.Principal("t9", "Will's phone", ["ops"])
REV = "ab" * 20


async def tool(commission, digest=None, rest=False):
    token = A.PRINCIPAL.set(PHONE)
    try:
        done, r = await call("ops_commission_delete", {"commission": commission, **({"digest": digest} if digest else {})}, rest)
        return json.loads(r)["result"] if done and rest else json.JSONDecoder().raw_decode(r.removeprefix("null"))[0] if done else r
    finally:
        A.PRINCIPAL.reset(token)


async def registry(path, **k):
    code, r = await R._request("POST", path, {"principal": "t", "owner": True, "commissioner": True, "request_id": f"setup-{next(N):05d}", **k})
    assert code == 200, r
    return r


async def ended(cid, **k):
    await registry("/commission/open", commission=cid, text="# Opened by mistake", **k)
    await registry("/commission/state", commission=cid, state="closed")


def put(path, doc):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc))
    return path


async def main():
    names = {t.name for t in await A.ops_mcp.list_tools()}
    ok("ops_commission_delete" in names and "ops_commission_delete" in A.REST, "it is on the Cascade Ops connector and over REST")

    # ---- a mistaken commission, from preview to nothing
    await registry("/commission/open", commission="CE-49", text="# Opened by mistake")
    r = await tool("CE-49")
    ok(r["deletable"] is False and "is open" in r["refused_because"][0], "an open one is shown and not deletable", r)
    await registry("/commission/state", commission="CE-49", state="stopped")
    LE.assign("CE-49", "architect-1", "", None, None)
    r = p = await tool("CE49")
    ok(r["deletable"] and r["commission"]["id"] == "CE-49" and r["dependents"] == [] and r["goes_with_it"] == ["opening leads of architect-1"] and "Git history" in r["retained"] and r["digest"] in r["next"],
       "the preview: the record, what depends on it, what goes with it and what is retained", r)
    told = [put(PU._file("told", f"{x}"), {"notices": []}) for x in ("CE49--critic-2", "CE-49--lead", "CE-490--lead", "connection--CE-49")]
    r = await tool("CE-49")
    ok(r["deletable"] and sorted(r["goes_with_it"][1:]) == ["the related results critic-2 was told of", "the related results lead was told of"] and all(x.exists() for x in told),
       "which related results its participants were told of goes with it, however its number was written", r)
    HELD.discard("commissions")
    ok("does not hold commissions" in str(await tool("CE-49", p["digest"])) and (await tool("CE-49"))["deletable"], "without `commissions` a connection previews and does not delete")
    HELD.clear()
    ok("does not hold read" in str(await tool("CE-49")), "and without `read` it does not preview")
    HELD.update(("read", "commissions"))
    async with C_down("BANK_SOCK"):
        r = await tool("CE-49", p["digest"])
    ok("could not say" in str(r) and (await tool("CE-49"))["deletable"], "a bank that does not answer stops it", r)
    sock, L.SOCK = L.SOCK, "/none"
    r = await tool("CE-49", p["digest"])
    L.SOCK = sock
    ok("library service is not available" in str(r) and (await tool("CE-49"))["deletable"], "so does a Library that does not", r)
    r = await tool("CE-49", p["digest"])
    ok(r["deleted"] and r["committed"] and len(r["removed_with_it"]) == 3 and not list(LE.ROOT.glob("CE-49--*")) and [x.exists() for x in told] == [False, False, True, True], "it is deleted, with what the gateway kept of it alone", r)
    same = [(await call("commission_status", {"commission": x}))[1].replace(x, "N") for x in ("CE-49", "CE-48")]
    ok(same[0] == same[1] and "not open in the commission registry" in same[0], "its status is that of a number never used", same)
    ok("CE-49" not in (await call("commission_status", {"commission": "list"}))[1] and not RS._cdir("CE-49").exists(), "and it is in no list")
    r = await call("file_write", {"workspace": "x", "path": "a.lean", "content": "x", "commission": "CE-49", "participant_id": "lead"})
    ok(not r[0] and "not open in the commission registry" in r[1], "nothing is written under it", r)
    r = await tool("CE-49", p["digest"], rest=True)
    ok("not open in the commission registry" in str(r), "deleting it again deletes nothing", r)

    # ---- an interruption between the registry and the gateway's own records
    await ended("CE-47")
    LE.assign("CE-47", "architect-1", "", None, None)
    p, real = await tool("CE-47"), DE._with_it

    def dies(cid, remove=False):
        raise OSError("the gateway stops here")
    DE._with_it = dies
    await tool("CE-47", p["digest"])
    DE._with_it = real
    left, shown = list(LE.ROOT.glob("CE-47--*")), str(await tool("CE-47"))
    r = await tool("CE-47", p["digest"])
    ok(left and "is still here" in shown and r["deleted"] and not list(LE.ROOT.glob("CE-47--*")), "cut off after the registry, the same call removes the rest", (left, r))

    # ---- a workspace whose creation was allowed before the deletion and ends after it
    C.prepare_checkout, C.git, C.leave_out_prose = lambda ws, staged, url, branch, *a: ("0" * 40, False, branch, None), lambda *a, **k: "0" * 40, lambda *a: None
    C.job_cmd, C.foundation_identity = lambda *a: ["true"], lambda f: {"status": "verified-build", "build_id": "b", "toolchain": {"elan": "x"}}
    lean, asks = C.Principal("t8", "lead", ["lean"]), R._request

    def create(cid):
        try:
            return C.create_ws(lean, "cascade-research-3", build="b", bound={"commission": cid, "participant_id": "lead"})["ws"]
        except C.GatewayError as e:
            return str(e) if not any(x.exists() for x in (C.ws_meta_path("cascade-research-3"), C.ws_gitdir("cascade-research-3"))) else f"left behind: {e}"

    async def meanwhile(method, path, body=None, **k):
        """The registry, with the workspace registered after the gateway has looked and before the registry has answered."""
        if path == "/commission/delete" and body["digest"]:
            during.append(create(body["commission"]))
            if silent:
                raise R.Unavailable("no answer")
        return await asks(method, path, body, **k)
    for cid, silent in (("CE-41", False), ("CE-42", True)):
        during = []
        await ended(cid)
        digest = (await tool(cid))["digest"]
        R._request = meanwhile
        r = await tool(cid, digest)
        R._request = asks
        ok("is being deleted" in during[0] and (("no answer" in r and "is being deleted" in create(cid)) if silent else r["deleted"]), f"one registered while {cid} is being deleted is undone", (during, r))
        if silent:
            r = await tool(cid, digest)
        ok(r["deleted"] and "is not open in the commission registry" in create(cid), "and so is one registered after", r)
        sock, R.SOCK = R.SOCK, "/none"
        ok("could not say" in create(cid), "or while the registry cannot say")
        R.SOCK = sock
        await registry("/commission/open", commission=cid, text="# Another matter")
        ok(create(cid) == "cascade-research-3", "the number's next commission makes its workspaces as any other")
        await registry("/commission/state", commission=cid, state="closed")
        r = await tool(cid, (await tool(cid))["digest"])
        ok("workspace cascade-research-3" in r and create(cid) == "cascade-research-3", "and one that stands refuses the deletion, which changes nothing", r)
        C.ws_meta_path("cascade-research-3").unlink()
        C.ws_gitdir("cascade-research-3").rmdir()

    # ---- a Phase C commission: its pin goes too, another's on the same revision stays
    for cid in ("CT-80", "CT-81"):
        await ended(cid, corpus_revision=REV)
        R._register(cid, f"corpus:{REV}")
        TR.pin(REV, cid)
    r = await tool("CT-80")
    r = await tool("CT-80", r["digest"])
    ok(r["deleted"] and R._registry() == {"CT-81": f"corpus:{REV}"} and json.loads(TR.PINS.read_text())[REV]["commissions"] == ["CT-81"], "its revision and pin go, and another's stay", r)
    r = await tool("CT-81", (await tool("CT-81"))["digest"])
    ok(r["deleted"] and json.loads(TR.PINS.read_text()) == {}, "with the last one, the revision is asked for no more", r)

    # ---- everything that depends on one stops it, is listed, and stays
    await ended("CE-46")
    S = C.STATE
    of = {"commission": "CE-46"}
    plant = {"workspace eng-a": (S / "workspaces/eng-a.json", {"ws": "eng-a", **of}), "workspace eng-b": (S / "workspaces/eng-b.json", {"ws": "eng-b", "retired_at": "x", "commission": None, "retired_under": of}),
             "workspace handed on or retired ws1": (S / "handed-on/ws1/u/workspace.json", {"ws": "ws1", **of}), "published commit " + "c" * 40: (S / "published" / ("c" * 40 + ".json"), of),
             "release receipt r1": (S / "release-receipts/w/r1.json", {"workspace_commission": "CE-46"}), "question Q-1": (S / "questions/Q-1.json", {"commission": None, "sent": [of]}),
             "comparison comparisons": (S / "questions/comparisons.jsonl", {"commission": "CE46"}), "question record that cannot be read questions/Q-2.json": (S / "questions/Q-2.json", None)}
    for what, (path, doc) in plant.items():
        put(path, doc)
        if doc is None:
            path.write_text("{")
        r = await tool("CE-46")
        cut = await tool("CE-46", r["digest"])
        ok(not r["deletable"] and [f"{x['kind']} {x['id']}" for x in r["dependents"]] == [what] and what in str(cut) and path.exists(), f"stops it: {what}", (r, cut))
        path.unlink()
    put(S / "workspaces/eng-c.json", {"ws": "eng-c", "commission": "CE-460", "note": "CE-46"})
    ok((await tool("CE-46"))["deletable"], "a record of another commission does not")
    t = C.Ticket("w", "elab", "engineering", "x", "CE-46", "lean_check", 1)
    C.ADMISSION.waiting.append(t)
    r = await tool("CE-46")
    C.ADMISSION.waiting.remove(t)
    ok([x["kind"] for x in r["dependents"]] == ["running or waiting job"], "stops it: a job", r)
    C.ADMISSION.before = [{"job": "j", "workspace": "w", "commission": "CE-46"}]
    r = [await tool("CE-46")]
    C.UNIT_ACTIVE = ["true"]
    r.append(await tool("CE-46"))
    C.ADMISSION.before = []
    ok([x["deletable"] for x in r] == [True, False], "a job of the gateway before this one, while it still runs", r)

    # ---- the bank's and the Library's own records
    for cid, op, args in (("CE-45", "bank_find", {"topic": "gauge"}),
                          ("CE-44", "library_register", {"record_type": "source", "record": {"kind": "paper", "title": "T", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"},
                                                                                              "access": {"provenance": "p", "license": "CC-BY"}}})):
        await registry("/commission/open", commission=cid, text="# x")
        done = await call(op, {**args, "commission": cid, "participant_id": "lead", "request_id": f"dep-{cid}"})
        await registry("/commission/state", commission=cid, state="closed")
        r = await tool(cid)
        kinds = {x["kind"].split()[0] for x in r["dependents"]}
        ok(done[0] and not r["deletable"] and kinds == {op.split("_")[0]} and "depend on it" in str(await tool(cid, r["digest"])), f"stops it: {op}", (done, r))
    ok((await tool("CE-46", (await tool("CE-46"))["digest"]))["deleted"], "with nothing left, it goes")
    ok(all(["commission number" in str(await tool(x)) for x in ("list", "../x", "")]), "a commission is named by its number")


class C_down:
    """One of the gateway's sockets, away for a moment."""
    def __init__(self, name):
        self.name = name

    async def __aenter__(self):
        self.was = getattr(C, self.name)
        setattr(C, self.name, "/none")

    async def __aexit__(self, *_):
        setattr(C, self.name, self.was)


run(main)
