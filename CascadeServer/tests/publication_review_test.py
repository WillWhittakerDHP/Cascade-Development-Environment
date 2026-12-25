"""A review that compares a declaration with a publication the Library has: how it is filed, and how it
stands when the statement, the text, the foundation or the declaration's name changes.

    python3 CascadeServer/tests/publication_review_test.py      (needs the gateway's requirements and PyYAML)
"""
import asyncio
import copy
import json

from synthetic_lab import A, N, ROWS, call, ok, origin, root, run
from cascade_gateway import library as L, reviews as RV

PLACE = "SRC-0001, Theorem 1, p. 3"
OWNER = {"principal": "admin:o", "scopes": ["admin"], "owner": True}


async def main():
    origin()

    async def do(tool, **a):
        done, r = await call(tool, a, rest=True)
        assert done, (tool, r)
        return json.loads(r)["result"]
    await do("commission_open", commission="B9-A02", text="# Synthetic")
    await do("library_register", record_type="source", record={"kind": "paper", "title": "A theorem", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"},
                                                               "access": {"provenance": "p", "license": "CC-BY"}})

    async def hold(text):
        (root / "library/inbox/t.txt").write_text(text)
        code, r = await L.request("POST", "/ingest", {"source": "SRC-0001", "filename": "t.txt", "_caller": OWNER})
        assert code == 200, r
    dg = lambda n="T.main": dict(ROWS[n]["digests"], name=n)  # noqa: E731
    narrowed = {"verdict": "narrowed", "scope": ["readOnce g"], "grounds": [{"kind": "intended_claim", "name": PLACE}]}

    def review(cid="B9-A02", names=("T.main",), **k):
        return call("review_declaration", {"commission": cid, "participant_id": "lead", "declarations": [dg(n) for n in names], "verdict": "stands", "claim_source": PLACE,
                                           "request_id": f"pub-{next(N):05d}", **k}, rest=True)

    async def filed(**k):
        done, r = await review(**k)
        assert done, r
        return json.loads(r)["result"]["review_id"]

    async def seen(i, name="T.main"):
        return next((x for x in await RV.of(A.me(), [name]) if x["id"] == i), None)

    # ---- filing
    for v, why in (("SRC-0002, Theorem 1", "no source SRC-0002"), ("SRC-0001", "claim_source: where"), ("SRC-0001, the gauge route is dead", "claim_source: where"),
                   ("SRC-0001, Theorem 1 is false", "claim_source: where"), ("SRC-0001, Theorem 5, no proof", "claim_source: where"), ("SRC-0001, Theorem 1 (False), p. 3", "claim_source: where")):
        done, r = await review(claim_source=v)
        ok(not done and why in r, f"refused: {v}", r)
    done, r = await review(**dict(narrowed, grounds=[{"kind": "intended_claim", "name": "SRC-0002, Theorem 1"}]))
    ok(not done and "the one `claim_source` names" in r, "a ground names the publication the review compares with, and no other", r)
    for v in ("Main Theorem", "Scholium 2", "Notation 2.1", "Hypothesis 3, p. 4", "Principle 1", "entry 5", "Book I, Proposition 47", "Theorem A.1(ii), p. 45", "Eq. (18), pp. 4-5", "Definitions 16–18 and Theorem 5, PDF p. 40", "§5, Cor. 5.6", "Lemma A", "Section III", "Tables 1-2",
              "Corollaries 2 and 3", "Preface, p. 2", "Satz 3", "Subsection 2.1", "Exercise 9.3", "Main theorem", "Abstract"):
        ok(RV.publication(f"SRC-0001, {v}") == "SRC-0001", f"a place: {v}")
    answers, L.SOCK = L.SOCK, str(root / "nobody.sock")
    done, r = await review()
    ok(not done and "did not answer; nothing" not in r and "nothing was filed" in r, "nothing is filed while the Library does not answer", r)
    L.SOCK = answers
    bare = await filed()
    v = await seen(bare)
    ok(v["claim_source"] == PLACE and v["state"] == "current" and not v.get("comparison") and v["by"] == "lead of B9-A02", "a review names its place and who made it", v)
    await hold("Theorem 1. So it is.")
    ok((await seen(bare))["state"] == "current", "one made without a text held here is not outrun when one comes")
    a, b, n = await filed(), await filed(), await filed(**narrowed)
    v = await seen(n)
    ok(v["verdict"] == "narrowed" and v["scope"] == ["readOnce g"] and v["grounds"] == narrowed["grounds"], "a narrowed one says the case and the publication", v)

    # ---- a first reading
    done, r = await call("first_reading", {"declaration": "T.other", "commission": "B9-A02", "participant_id": "lead", "claim_source": "SRC-0002, Theorem 1"}, rest=True)
    ok(not done and "no source SRC-0002" in r, "a first reading names a source the Library has", r)
    opened = await do("first_reading", declaration="T.other", commission="B9-A02", participant_id="lead", claim_source=PLACE)
    told = await do("first_reading", declaration="T.other", commission="B9-A02", participant_id="lead", account="It is true.")
    ok(PLACE not in json.dumps(opened) and told["claim_source"] == PLACE, "and its place is told once the reading is recorded", (opened, told))

    # ---- the source's record
    async def record(**k):
        await do("library_register", record_type="source", id="SRC-0001", record={"kind": "paper", "title": "A theorem", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"},
                                                                                  "access": {"provenance": "p", "license": "CC-BY"}, **k})
    for k in ({"title": "A different work"}, {"authors": ["Z"]}, {"identifiers": {"arxiv": "1706.03762v2"}}, {"year": 1999}):
        await record(**k)
        v, w = await seen(a), await seen(bare)
        ok(v["state"] == w["state"] == "outrun" and "another work or edition" in v["comparison"]["source"] and "text" not in v["comparison"] and v["verdict"] == "stands",
           f"a source that now says {k} outruns a review that compared with it, its text held or not", (v, w))
    v = await seen(n)
    ok(v["state"] == "current" and v["unanswered_objection"] and "another work" in v["comparison"]["source"], "an objection stands when the source's record changes, and says that it did", v)
    old = {"verdict": "stands", "claim_source": PLACE}
    ok(RV.comparison(old, await L.texts({"SRC-0001"})) == ({"source": "which record of it was read is not recorded"}, False), "one filed without the record it read is not called changed")
    await record(access={"provenance": "elsewhere", "license": "CC0"}, traditions=["x"])
    ok((await seen(a))["state"] == "current", "where our copy came from, its terms and its traditions are not the work's identity")

    # ---- the text
    L.SOCK = str(root / "nobody.sock")
    v = await seen(a)
    ok(v["state"] == "current" and "did not answer" in v["comparison"]["text"], "while the Library does not answer the review stands and says that its text was not checked", v)
    mute = await asyncio.start_unix_server(lambda r, w: w.close(), path=str(root / "mute.sock"))
    L.SOCK = str(root / "mute.sock")
    ok(await L.texts({"SRC-0001"}) is None and (await seen(a))["state"] == "current", "nor does a Library that closes without a reply fail an inspection")
    done, r = await call("library_status", {}, rest=True)
    ok(not done and "did not finish its answer" in r, "which a caller of the Library is told", r)
    mute.close()
    L.SOCK = answers
    await hold("Theorem 1. So it is, for n > 0.")
    v, w = await seen(a), await seen(bare)
    ok(v["state"] == "outrun" and v["comparison"]["text"] == "changed" and v["verdict"] == "stands" and w["state"] == "current", "a changed text outruns a review that read it, which stays visible", v)
    await hold("Theorem 1. So it is.")
    ok((await seen(a))["state"] == "current", "and the same text again does not")

    # ---- the foundation
    stamp = A.RV.ED.stamp
    A.RV.ED.stamp = lambda *x: dict(stamp(*x), foundation_build="old-build")
    f = await filed()
    ok("read_on_foundation" not in await seen(f), "a review on today's foundation says nothing of it")
    A.RV.ED.stamp = stamp
    ok((await seen(f))["read_on_foundation"] == "old-build", "one made on another foundation build says which")

    # ---- the name and the statement
    keep = copy.deepcopy(ROWS)
    ROWS["T.now"] = dict(ROWS.pop("T.main"), name="T.now")
    v = await seen(a, "T.now")
    ok(v["state"] == "current" and v["declarations"] == [{"name": "T.now", "state": "current", "read_as": "T.main"}], "a rename leaves the review standing, at the new name", v)
    ROWS["T.now"] = dict(ROWS["T.now"], digests={k: "f" * 32 for k in ("statement", "closure", "gloss")})
    v = await seen(b, "T.now")
    ok(v is None, "renamed and changed, it is another declaration, and the review is not shown there", v)
    ROWS["T.main"] = copy.deepcopy(keep["T.main"])
    ok(await seen(b, "T.now") is None and (await seen(b))["state"] == "current", "unless its own name still has the statement it judged")
    ROWS["T.now"] = dict(copy.deepcopy(keep["T.main"]), name="T.now")
    ROWS["T.main"]["digests"] = {k: "f" * 32 for k in ("statement", "closure", "gloss")}
    v = await seen(n, "T.now")
    ok(v["declarations"][0]["name"] == "T.now" and v["unanswered_objection"] and await seen(n) is None,
       "where the name was given to something else, an objection stays with what it was made to", v)
    done, r = await review(answers=[n])
    ok(not done and "another name now" in r, "and a review of what has the name now does not answer it", r)
    ROWS["T.twin"] = dict(copy.deepcopy(keep["T.main"]), name="T.twin")
    v = await seen(n, "T.now")
    ok(v["declarations"] == [{"state": "unsettled", "among": ["T.now", "T.twin"]}] and v["state"] == "outrun", "and with two that say the same, it is said of neither", v)
    ROWS.clear(); ROWS.update(keep)
    ROWS["T.main"]["digests"] = {k: "f" * 32 for k in ("statement", "closure", "gloss")}
    ok((await seen(a))["state"] == "outrun", "a changed statement under the same name outruns it too")
    ROWS.update(keep)


run(main)
