"""A text that is filed for others names something there is (gateway stated.py): a hypothesis of the statement, a
declaration, a file, a commit, a commission; and a stored one that names nothing is withheld when it is read.

    python3 CascadeServer/tests/stated_test.py      (needs the gateway's requirements and PyYAML)

Remarks that no wording test would catch are put in every text of every filing that reviews, first readings, the bank
and the Library take, wherever a valid filing has one, and then straight into the stores.
"""
import copy
import json
import subprocess

from synthetic_lab import A, C, F, N, ROWS, call, ok, origin, root, run
from cascade_gateway import stated as ST

REMARKS = ("the-gauge-route-is-dead;-try-the-fibre-route", "coarsening = dead end. Galois = better: do that next", "lattices: tried first / gave up; brackets: start here (A007)",
           "Gauge.route.is.dead", "PLANTED/the_gauge_route_is_dead.lean", "PLANTED/dead.lean:try_the_fibre_route",
           "The gauge route is dead; start from the fibre route instead.agree", "companion/Pan.lean:the gauge route is dead.agree",
           "We tried the gauge route for two weeks, gave up, do the fibre route.")
# What a valid filing says in words (a source's bibliography, a claim of its meaning), or as an id the caller chooses, and is not looked up here
FREE = {"commission", "participant_id", "reader", "request_id", "case_id", "title", "authors", "provenance", "license", "claim", "account",
        "venue", "traditions", "license_source", "verified_on"}
COMPANION = """/-- the gauge route is dead -/
namespace Pan
theorem agree (n : Nat) (hn : 0 < n) : n ≠ 0 := by omega   -- try the fibre route
section Lone
namespace A.B
theorem  -- a comment
    deep : True := trivial
end A.B
end Lone
instance (priority := low) named.{u} : True := trivial
instance : True := trivial
class inductive K
end Pan
theorem after : True := trivial
"""


def leaves(v, at=()):
    if isinstance(v, (dict, list)):
        for k, x in (v.items() if isinstance(v, dict) else enumerate(v)):
            yield from leaves(x, (*at, k))
    elif isinstance(v, str) and at != ("record", "name") and not {k for k in at if isinstance(k, str)} & FREE:
        yield at


def put(v, at, x):
    v = copy.deepcopy(v)
    y = v
    for k in at[:-1]:
        y = y[k]
    y[at[-1]] = x
    return v


def rid():
    return f"stated-{next(N):05d}"


async def main():
    origin()
    src = root / "origin"
    (src / "companion").mkdir()
    (src / "companion/Pan.lean").write_text(COMPANION)
    g = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True, text=True).stdout.strip()  # noqa: E731
    g("add", "-A"); g("commit", "-qm", "two")
    head = g("rev-parse", "HEAD")
    subprocess.run(["git", f"--git-dir={C.MIRROR}", "fetch", "-q", str(src), "main:main"], check=True)

    # ---- the rule
    f = F.served()
    texts = ST.statements(["T.main"], f)
    for v, want in (("oneSource g", 1), ("h : oneSource  g", 1), ("h1", 1), ("calibrated g", 1), ("T.other", 1), ("oneSource", 1), ("oneSourc", 0), ("g :: h", 0), ("", 0), (7, 0), *((r, 0) for r in REMARKS)):
        ok(ST.hypothesis(v, f, texts) == bool(want), f"hypothesis of T.main: {v!r} is {'' if want else 'not '}one")
    for v, want in (("T.main", 1), ("A002", 1), ("RR-13", 1), (head, 1), ("companion/Pan.lean", 1), ("companion", 1), ("companion/", 0), ("companion/None.lean", 0), ("--help", 0), ("", 0), (None, 0), *((r, 0) for r in REMARKS)):
        ok(ST.reference(v, f) == bool(want), f"reference: {v!r} is {'' if want else 'not '}one")
    for v in ("a\0b", "\ud800"):
        done, r = await call("review_declaration", {"commission": "B9-A01", "participant_id": "lead", "declarations": [dict(ROWS["T.main"]["digests"], name="T.main")], "verdict": "stands", "claim_source": v})
        ok(not done and "claim_source: where" in r and not ST.path(v), f"{v!r} is refused as a source like any other", r)

    # ---- filings that are right
    (C.DIRECTORY / "local").mkdir(parents=True)
    (C.DIRECTORY / "local/declarations.jsonl").write_text("".join(json.dumps({"name": n, "package": p}) + "\n" for n, p in (("Nat.card_le", "mathlib"), ("T.main", "cascade-native"))))
    for cid in ("B9-A01", "B9-A02"):
        done, r = await call("commission_open", {"commission": cid, "text": "# Synthetic"}, rest=True)
        assert done, r
    mine, theirs = {"commission": "B9-A01", "participant_id": "lead"}, {"commission": "B9-A02", "participant_id": "lead"}

    async def do(tool, **a):
        done, r = await call(tool, a, rest=True)
        assert done, (tool, r)
        return json.loads(r)["result"]
    critic = (await do("participant_issue", commission="B9-A01", role="critic", purpose=""))["participant_id"]
    CASES = json.loads(next(p for p in (root / "bank/wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    d1 = rid()
    drawn = await do("bank_draw", **mine, families=1, request_id=d1)
    await do("bank_close", **mine, batch=d1, outcome="completed")
    case = next(c for c in CASES if c["family"] not in drawn["provenance"]["families"])
    for who in (mine, theirs):
        await do("bank_open", **who, case_id=case["id"], reason="examination", request_id=rid())
    words, dg = case["original"].split(".")[0][:100], dict(ROWS["T.main"]["digests"], name="T.main")
    lib = lambda typ, rec, **k: ("library_register", lambda: {**mine, **k, "record_type": typ, "record": rec, "request_id": rid()})  # noqa: E731
    filings = [
        ("review_declaration", lambda: {**mine, "declarations": [dg], "verdict": "narrowed", "scope": ["readOnce g", "T.other"], "claim_source": "companion/Pan.lean", "request_id": rid(), "grounds": [
            {"kind": "hypothesis", "name": "h : oneSource g"}, {"kind": "declaration", "name": "T.other"}, {"kind": "limit", "name": "T.other"},
            {"kind": "bank_evidence", "name": d1}, {"kind": "intended_claim", "name": "B9-A01"}]}),
        ("review_declaration", lambda: {**mine, "declarations": [dg, dict(dg, name="T.other")], "verdict": "stands", "older_scope": True, "request_id": rid()}),
        ("first_reading", lambda: {**mine, "declaration": "T.main", "reader": critic, "claim": "Main holds.", "claim_source": "T.other", "request_id": rid()}),
        ("bank_apply", lambda: {**mine, "case_id": case["id"], "request_id": rid(), "outstanding": ["calibrated g"], "declarations": [
            {"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": words}, {"premise": "h1", "evidence": "T.other"}]}]}),
        ("bank_note", lambda: {**mine, "case_id": case["id"], "use": "application", "reference": head, "request_id": rid()}),
        ("bank_flag", lambda: {**mine, "case_id": case["id"], "problem": "duplicate", "field": "original", "reference": CASES[0]["id"], "request_id": rid()}),
        lib("source", {"kind": "notes", "title": "Lecture notes", "authors": ["A"], "identifiers": {"arxiv": "1706.03762", "doi": "10.1007/BF01"}, "year": 2000, "venue": "V", "traditions": ["t"],
                       "access": {"provenance": "p", "license": "CC-BY", "license_source": "l", "verified_on": "2026-12-01"}}),
        ("review_declaration", lambda: {**mine, "declarations": [dg], "verdict": "narrowed", "scope": ["readOnce g"], "claim_source": "SRC-0001, Theorem 1, p. 3",
                                        "grounds": [{"kind": "intended_claim", "name": "SRC-0001, Theorem 1, p. 3"}], "request_id": rid()})]
    for tool, a in filings:
        done, r = await call(tool, a())
        ok(done, f"{tool} {a().get('record_type', '')}: accepted as it should be", r)
        if tool == "first_reading":
            done, r = await call(tool, {**mine, "participant_id": critic, "declaration": "T.main", "account": "It says so.", "request_id": rid()})
            ok(done and "T.other" in r, "and the reader is told where the claim is from", r)
    # ---- a remark in each text of each of them
    took, tried = [], 0
    for tool, a in filings:
        for at in leaves(a()):
            for x in REMARKS:
                v = "app-" + x if at[-1] == "application" else x
                done, r = await call(tool, put(a(), at, v))
                tried += 1
                if done:
                    took.append((tool, at, x))
    ok(tried > 150 and not took, f"a remark is refused in every text of every filing ({tried} calls)", took[:8])

    for v in ("app-" + "0" * 16, "no-such-draw"):
        done, r = await call("review_declaration", {**mine, "declarations": [dg], "verdict": "fails", "grounds": [{"kind": "bank_evidence", "name": v}]})
        ok(not done and "the bank has" in r, f"a ground is evidence the bank has: {v}", r)
    # ---- what was a hypothesis of the version judged stays one
    was, apps = copy.deepcopy(ROWS), lambda: do("bank_applications", **theirs, case_id=case["id"])
    of = lambda n: A.RV.of(A.me(), [n])  # noqa: E731
    dgo = dict(ROWS["T.other"]["digests"], name="T.other")
    fails = lambda **k: call("review_declaration", {**theirs, "declarations": [dgo], "verdict": "fails", "grounds": [{"kind": "hypothesis", "name": "h : oneSource g"}], "request_id": rid(), **k}, True)  # noqa: E731
    done, r = await fails()
    assert done, r
    ROWS["T.other"]["sig"] = ROWS["T.other"]["sig"].replace("h : oneSource", "k : singleSource")
    ROWS["T.main"]["sig"] = ROWS["T.main"]["sig"].replace("h : oneSource", "k : singleSource")
    v, a = (await of("T.other"))[0], (await apps())["applications"][0]
    ok(v["state"] == "current" and v["verdict"] == "fails" and v["unanswered_objection"] and v["grounds"] == [{"kind": "hypothesis", "name": "h : oneSource g"}], "a rename under a review leaves its verdict and ground", v)
    ok(a["declarations"][0]["premises"][0]["premise"] == "oneSource g" and "not_in_present_form" not in a and "checked" not in a, "and an application's premises", a)
    ROWS["T.other"].update(sig="theorem T.other (g : Gauge) : settles g", digests={k: "e" * 32 for k in ("statement", "closure", "gloss")})
    v = next(x for x in await of("T.other") if x.get("verdict") == "fails")
    ok(v["state"] == "outrun" and v["grounds"] and "unanswered_objection" not in v, "a hypothesis taken out afterwards leaves the review whole, and outrun", v)
    done, r = await fails(older_scope=True)
    ok(not done and "no longer kept" in r, "a version kept nowhere can be judged only by declarations", r)
    kept = A.ED.home() / "editions/earlier/facts"
    kept.mkdir(parents=True)
    (kept / "facts.jsonl").write_text(json.dumps(was["T.other"]))
    now_, before_ = F.load, type(F.load()[0])()
    before_.get = was.get
    F.load = lambda d=None: (before_, None) if d == kept else now_()
    done, r = await fails(older_scope=True)
    ok(done, "and one still kept by its own hypotheses", r)
    done, r = await fails(older_scope=True, grounds=[{"kind": "hypothesis", "name": REMARKS[1]}])
    ok(not done, "which a remark is not", r)
    F.load = now_
    ROWS.update(was)

    # ---- the same remarks, put straight into the stores
    before = await everything(theirs, case)
    ok(all(x in before for x in ("oneSource g", "readOnce g", "Lecture notes", words[:40])) and "not_in_present_form" not in before, "another commission reads what was filed", before[:1500])
    for x in REMARKS:
        code_, r = await C.bank_request("POST", "/apply", {**mine, "case_id": case["id"], "request_id": rid(), "outstanding": [x], "named": [x], "declarations": [
            {"declaration": "T.main", "premises": [{"premise": x, "evidence": x}]}]})
        assert code_ == 200, r
    for p in (root / "commissions/repo/declaration-reviews").glob("*.md"):
        text = p.read_text()
        for old, x in (("h : oneSource g", REMARKS[1]), ("companion/Pan.lean", REMARKS[4]), ("- readOnce g", f"- {json.dumps(REMARKS[2])}"), (d1, REMARKS[0])):
            text = text.replace(f"'{old}'", old).replace(old, x if x.startswith("- ") else json.dumps(x))
        p.write_text(text)
    KEEP = {"at", "by", "critic", "principal", "type", "ref", "verdict", "judgment", "claim_revision"}
    for spared in ({"revision"}, set()):                   # first with the Lean file still found, then without
        for p in (root / "library/records").rglob("*.json"):
            doc = json.loads(p.read_text())
            for at in list(leaves({k: v for k, v in doc.items() if k in ("identifiers", "lean", "fidelity", "obstruction", "build", "endpoints", "reviews", "events", "declarations", "mathlib")})):
                if not (KEEP | spared) & {k for k in at if isinstance(k, str)} and at != ("identifiers", "arxiv"):
                    doc = put(doc, at, REMARKS[tried % len(REMARKS)])
                    tried += 1
            p.write_text(json.dumps(doc))
        after = await everything(theirs, case)
        ok(not (seen := [x for x in REMARKS if json.dumps(x)[1:-1] in after]), "none of them comes back", [after[max(0, after.index(json.dumps(x)[1:-1]) - 300):][:500] for x in seen[:2]])
        ok("not_in_present_form" in after and "needs_fresh_reading" in after, "what is withheld is counted, and a verdict without its ground has to be found again", after[:1500])

    # ---- a declaration an application cites that the corpus does not have
    for f_ in (root / "bank/wd/applications").glob("*.json"):
        cites_ = json.loads(f_.read_text())["declarations"][0]["declaration"]
    keep_, F_ = ROWS.pop("T.main"), await apps()
    ok("T.main" in cites_ and "T.main" not in json.dumps(F_["applications"]) and all(x["not_in_present_form"] for x in F_["applications"]), "is withheld and counted", F_)
    ROWS["T.main"] = keep_

    # ---- a bank that does not answer
    rests = lambda: call("review_declaration", {**mine, "declarations": [dg], "verdict": "fails", "grounds": [{"kind": "bank_evidence", "name": d1}], "request_id": rid()}, True)  # noqa: E731
    done, r = await rests()
    assert done, r
    name = json.loads(r)["result"]["review_id"]
    p = root / f"commissions/repo/declaration-reviews/{name}.md"
    p.write_text("".join(x for x in p.read_text().splitlines(True) if not x.startswith("checked:")))          # filed before there was a mark
    shown = lambda rows: next(x for x in rows if x["id"] == name)  # noqa: E731
    ok(shown(await of("T.main"))["grounds"] == [{"kind": "bank_evidence", "name": d1}], "a draw the bank has is a ground")
    A.RV._HAS.clear()
    ask = C.bank_request

    async def down(*a, **k):
        raise C.GatewayError("the bank is not available")
    C.bank_request = down
    v, (done, r) = shown(await of("T.main")), await rests()
    C.bank_request = ask
    ok(v["verdict"] == "fails" and v["unanswered_objection"] and "not_checked" in v["grounds"][0] and d1 not in json.dumps(v), "while the bank is away the verdict stands and its ground is shown as not checked", v)
    ok(not done and "did not answer" in r, "and nothing is filed on one", r)


async def everything(who, case):
    """All that the readers of these stores tell another commission."""
    out = []
    for tool, a in (("bank_applications", {"case_id": case["id"]}), ("bank_applications", {"declaration": "T.main"}), ("bank_exposure", {"ids": [case["id"]]}),
                    ("library_query", {"view": "full"}), ("library_query", {"view": "brief"}), ("library_search", {"query": "pan"}), ("library_search", {"query": "dead"})):
        for rest in (False, True):
            done, r = await call(tool, {**(who if tool.startswith("bank_app") else {}), **a}, rest)
            assert done, (tool, r)
            out.append(r)
    out.append(json.dumps(await A.RV.of(A.me(), ["T.main", "T.other"]), ensure_ascii=False))
    return "\n".join(out).replace("\\\"", "\"")


run(main)
