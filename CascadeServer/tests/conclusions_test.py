"""Conclusions about the world, recorded in the case bank (GUIDANCE/README.md, Conclusions and resolution; CE-40): a
conclusion stands as provisional until a qualifying draw and a review from another line of work both hold, and
whatever undoes either withdraws it. A synthetic bank, a throwaway commission store and a small corpus, on temporary
sockets; nothing here touches a live store.
    python3 CascadeServer/tests/conclusions_test.py      (needs the gateway's requirements and PyYAML)
"""
import asyncio
import importlib.util
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="conclusions-test-"))
subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeLab/bin/cascadelab"), "bank", "init-synthetic", str(root / "wd"),
                "--cases", "80"], check=True, stdout=subprocess.DEVNULL, env={**os.environ, "HOME": str(root)})
(root / "requests").mkdir(); (root / "code").mkdir()
shutil.copy(REPO / "CascadeServer/bank/cascade_bank_service.py", root / "code")
shutil.copy(REPO / "CascadeMemory/consolidation/resolver.py", root / "code/cascade_resolver.py")   # as step 60 installs it
TABLE, BSOCK = root / "resolver.json", str(root / "bank.sock")
ROWS = {}


class Facts:                             # what reviews are compared with; the bank reads the same digests from its table
    closures = property(lambda self: {r["digests"]["closure"]: [n] for n, r in ROWS.items()})
    get = staticmethod(lambda n: ROWS.get(n))
    stated_with = staticmethod(lambda n: [])


def corpus(**over):
    """The served corpus: two declarations, `over` naming a digest of T.main that has changed."""
    ROWS.clear()
    for n, c in (("T.main", "a"), ("T.other", "b")):
        d = {"statement": c * 32, "closure": (c + "1") * 16, "gloss": (c + "2") * 16}
        ROWS[n] = {"name": n, "sig": f"theorem {n} (h : oneSource g) (h1 : readOnce g) : calibrated g", "digests": dict(d, **(over if n == "T.main" else {}))}
    serve()


def serve():
    TABLE.write_text(json.dumps({"schema": "CASCADE-RESOLVER-2", "present": {
        n: [["T", "T.lean", *(r["digests"][k] for k in ("statement", "closure", "gloss"))]] for n, r in ROWS.items()}}))


corpus()
bank = subprocess.Popen([sys.executable, "-I", "-B", str(root / "code/cascade_bank_service.py")], stdout=subprocess.DEVNULL,
                        stderr=subprocess.STDOUT, env={**os.environ, "CASCADE_BANK_ROOT": str(root), "CASCADE_BANK_SOCKET": BSOCK,
                                                       "CASCADE_BANK_LAB": str(REPO / "CascadeLab"), "CASCADE_RESOLVER_TABLE": str(TABLE)})
vj = root / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
(root / "r").mkdir()
os.environ.update(CASCADE_RESEARCH_ROOT=str(root / "r"), CASCADE_COMMISSIONS_ROOT=str(root / "c"), CASCADE_RESEARCH_SOCKET=str(root / "research.sock"),
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_BANK_SOCKET=BSOCK,
                  CASCADE_ROOT=str(root / "srv"),
                  CASCADE_GW_STATE=str(root / "gw"), CASCADE_LIBRARY_SOCKET=str(root / "no-library.sock"))
spec = importlib.util.spec_from_file_location("rsvc", REPO / "CascadeServer/research/cascade_research_service.py")
RS = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RS)
RS.init_commissions()
threading.Thread(target=RS.Server(RS.SOCK, RS.Handler).serve_forever, daemon=True).start()
for _ in range(100):
    if os.path.exists(BSOCK):
        break
    time.sleep(0.1)
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C, facts as F, reviews as RV  # noqa: E402

F.load = lambda *a: (Facts(), None)
ADMIN = C.Principal("t00000000", "conclusions-test", ["admin"])
A.PRINCIPAL.set(ADMIN)
passed = failed = 0


def check(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:700]}]" if not cond else ""))


def run(coro):
    try:
        return asyncio.run(coro)
    except C.GatewayError as e:
        return {"refused": str(e)}


def svc(path, **body):
    s = socket.socket(socket.AF_UNIX); s.connect(RS.SOCK)
    raw = json.dumps(dict(body, principal="owner", request_id=f"setup-{time.time_ns()}")).encode()
    s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


n = 0


def draw(com, outcome="completed", who="lead", **k):
    """A draw's request id and one case it holds."""
    global n
    n += 1
    rid = f"evidence-{n:04d}"
    r = run(A.op_bank_draw(2, com, who, request_id=rid, **k))
    assert "refused" not in r, r
    if outcome:
        c = run(A.op_bank_close(rid, outcome, com, who))
        assert c.get("closed") or c.get("exit") == 0, c
    fam = r["provenance"]["families"][0]
    return rid, next(c["id"] for c in CASES if c["family"] == fam)


def apply(case, evidence=(), com="B002", opened=True, **k):
    if opened:
        run(A.op_bank_open(case, "examination", com, "lead"))
    k = {"concludes": True, **k}
    return run(A.bank_apply(case, [{"declaration": "T.main", "premises": []}], com, "lead", evidence=list(evidence), **k))


def look(case, com="B003", who="lead"):
    r = run(A.bank_applications(case_id=case, commission=com, participant_id=who))
    return r["applications"][0] if r.get("applications") else r


def dg(name="T.main"):
    return {"name": name, **ROWS[name]["digests"]}


def review(app, com="B003", verdict="stands", decls=None, **k):
    if verdict != "stands":
        k.setdefault("grounds", [{"kind": "hypothesis", "name": "oneSource g"}])
    return run(A.review_declaration(decls or [dg()], verdict, com, "lead",
                                    application=app, **k))


st = lambda a: a["conclusion_standing"]  # noqa: E731
lacks = lambda a: {m.split(":")[0] for m in st(a).get("missing", [])}  # noqa: E731
try:
    CASES = json.loads(next(p for p in (root / "wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    for cid, cont in (("B001", None), ("B002", "B001"), ("B003", None), ("B004", "B002"), ("B005", None)):
        r = svc("/commission/open", commission=cid, text="# T", **({"continues": cont} if cont else {}))
        assert r["ok"], r
    free = iter([c["id"] for c in CASES][::-1])

    good, inside = draw("B002")
    _, elsewhere = draw("B005")
    case = elsewhere

    # ---- what a conclusion has to say
    r = apply(case, [good], concludes=False)
    check("concludes=true" in r.get("refused", ""), "evidence without a conclusion is refused", r)
    plain = run(A.bank_apply(case, [{"declaration": "T.main"}], "B002", "lead"))
    check("application_id" in plain and "conclusion_standing" not in plain, "an application without a conclusion needs neither", plain)

    # ---- draws only, review only, both
    a = apply(case, [good])
    check(st(a)["standing"] == "provisional" and lacks(a) == {"review"} and st(a)["evidence"][0]["request_id"] == good,
          "draws only: provisional, and what is missing is the review", a)
    aid = a["application_id"]
    got = review(aid)
    check("has read no present application" in got.get("refused", ""),
          "a reviewer who has not read the application is refused", got)
    seen = look(case)
    check(seen["application_id"] == aid and st(seen)["standing"] == "provisional", "bank_applications shows it as provisional", seen)
    r1 = review(aid)
    check(r1.get("application") == aid, "a review names the application", r1)
    seen = look(case)
    check(st(seen)["standing"] == "concluded" and "missing" not in st(seen) and st(seen)["reviews"] == [r1["review_id"]],
          "a draw of its own line and a review from another: concluded", seen)

    second = next(free)
    b = apply(second)
    check(lacks(b) == {"evidence", "review"}, "neither: both are missing", b)
    look(second); review(b["application_id"])
    check(lacks(look(second)) == {"evidence"}, "review only: provisional", look(second))

    # ---- draws that do not count
    def with_draw(rid):
        c = next(free)
        a = apply(c, [rid])
        look(c); review(a["application_id"])
        return look(c)
    x = with_draw(draw("B005")[0])
    check(lacks(x) == {"evidence"} and "outside B002" in st(x)["evidence_not_counted"][0]["why"], "an unrelated commission's draw", x)
    x = with_draw(draw("B002", "withdrawn")[0])
    check(lacks(x) == {"evidence"}, "a withdrawn draw", x)
    x = with_draw(draw("B002", None)[0])
    check(lacks(x) == {"evidence"}, "a draw still open", x)
    x = with_draw("no-such-draw-1")
    check(lacks(x) == {"evidence"}, "an id the ledger does not have", x)
    a = apply(inside, [good])
    look(inside); review(a["application_id"])
    x = look(inside)
    check(lacks(x) == {"evidence"} and "own family" in st(x)["evidence_not_counted"][0]["why"], "a draw that holds the applied family", x)
    other, _ = draw("B002")
    a = apply(inside, [good, other], replaces=a["application_id"])
    look(inside); review(a["application_id"])
    x = look(inside)
    check(st(x)["standing"] == "concluded" and [e["request_id"] for e in st(x)["evidence"]] == [other],
          "with another draw of the line, only that one is counted", x)

    seal = run(A.op_bank_seal("B002", "every such case has one source", "lead"))["seal_id"]
    blind = svc("/commission/participant", commission="B002", role="banker")["participant_id"]
    rid, _ = draw("B002", None, blind, seal_id=seal)
    steps = [run(A.op_bank_answers(rid, "yes; yes", "B002", blind)), run(A.op_bank_unseal(seal, rid, "B002", blind))]
    check(not any("refused" in x for x in steps), "setup: a sealed examination is answered and unsealed", steps)
    r = run(A.verified_evidence([rid]))
    check(r[0]["kind"] == "sealed-examination", "a concluded sealed examination qualifies", r)
    run(A.op_bank_close(rid, "withdrawn", "B002", blind))
    r = run(A.verified_evidence([rid]))
    check(r[0].get("rejected"), "one that was withdrawn afterwards does not", r)

    # ---- reviews that do not count
    third = next(free)
    a = apply(third, [good])
    look(third, "B002"); look(third, "B004")
    review(a["application_id"], "B002"); review(a["application_id"], "B004")
    x = look(third)
    check(lacks(x) == {"review"} and len(x["reviews"]) == 2, "its own commission's review, or a successor's, is shown and does not count", x)
    r = run(A.review_declaration([dg()], "stands", "B003", "lead"))
    check(lacks(look(third)) == {"review"}, "a review of the declaration alone does not count", r)
    r = review(a["application_id"], decls=[dg("T.other")])
    check("missing T.main" in r.get("refused", ""), "a review names every declaration the application cites", r)
    r = review(a["application_id"], older_scope=True)
    check("present digests" in r.get("refused", ""), "and at the present digests", r)

    # ---- what withdraws a conclusion
    look(case, "B005")
    f = review(aid, "B005")
    check(st(look(case))["standing"] == "concluded", "a second review that stands changes nothing", f)
    f = review(aid, "B005", "fails")
    x = look(case)
    check(st(x)["standing"] == "provisional" and lacks(x) == {"reviews"}, "a failing review withdraws it", x)
    a = apply(case, [good], replaces=aid)
    x = look(case)
    check(x["application_id"] != aid and lacks(x) == {"review"}, "a replacement starts without the earlier one's reviews", x)
    check("no present application" in review(aid).get("refused", ""), "the replaced one takes no more reviews")
    r2 = review(a["application_id"], verdict="narrowed", scope=["readOnce g"])
    x = look(case)
    check(st(x)["standing"] == "concluded" and st(x)["narrowed_to"] == [["readOnce g"]], "a narrowing review stands, at its scope", x)
    for k, over in (("statement", {"statement": "9" * 32, "closure": "8" * 32}), ("closure", {"closure": "9" * 32}),
                    ("gloss", {"gloss": "9" * 32})):       # a statement's own change is always in its closure too
        corpus(**over)
        x = look(case)
        check(st(x)["standing"] == "provisional" and lacks(x) == {"current declarations", "review"}, f"a changed {k} digest withdraws it", x)
    r3 = review(a["application_id"])
    check(lacks(look(case)) == {"current declarations"}, "a new review does not carry the old assessment over", look(case))
    corpus(statement="7" * 32)                 # as a rename of it and of a constant its statement names leaves the digests
    ROWS["T.now"] = dict(ROWS.pop("T.main"), name="T.now")
    serve()
    x = look(case)
    check(st(x)["standing"] == "concluded" and x["declarations"][0]["declaration"].startswith("T.now@"),
          "new names for it and for what it is stated with withdraw nothing and withhold nothing", x)
    corpus()
    check(st(look(case))["standing"] == "concluded", "computed each time: nothing was stored", look(case))

    # ---- a review whose verdict was not kept: it does not count, and holds the conclusion until an outside one answers it
    r4 = review(a["application_id"], "B005", "fails")
    f0 = next(RS.CREPO.glob(f"{RS.DECL_REVIEWS}/{r4['review_id']}.md")); was = f0.read_text()
    f0.write_text(was.split("verdict: ")[0] + "needs_fresh_reading: true\n" + was.split("verdict: ")[1].split("\n", 1)[1])
    x = look(case)
    held = next(r for r in x["reviews"] if r["id"] == r4["review_id"])
    check(st(x)["standing"] == "provisional" and lacks(x) == {"reviews"} and held["needs_fresh_reading"] and not {"verdict", "text", "scope"} & set(held),
          "one that needs a fresh reading shows no verdict, and holds the conclusion", [st(x), x["reviews"]])
    review(a["application_id"], answers=[r4["review_id"]])
    check(st(look(case))["standing"] == "concluded", "until a review from another line answers it", look(case))

    # ---- nothing about the case leaves the bank, and nothing about proofs changes
    page = run(RV.of(ADMIN, ["T.main"]))
    check(page and not any("gauge" in json.dumps(r) or "app-" in json.dumps(r) for r in page),
          "the declaration's page shows no review of an application", page)
    r = run(A.review_declaration([dg()], "stands", "B003", "lead", answers=[r2["review_id"]]))
    check("is not about a declaration alone" in r.get("refused", ""), "nor can a review of the declaration answer one", r)
    kept = [json.dumps({k: v for k, v in r.items() if k != "text"}, default=str) for r in RS._store(RS.DECL_REVIEWS) if r.get("application")]
    check(kept and not any(c["id"] in k for c in CASES for k in kept), "the review store holds the application's id, never the case's")
    blob = "".join(p.read_text(errors="ignore") for p in (root / "wd").glob("*") if p.is_file())
    check(aid in blob and '"conclusion": "T.main' not in blob, "the ledger keeps identities and digests, not the conclusion's text")
    A.PRINCIPAL.set(C.Principal("t1", "bank-only", ["bank"]))
    x = look(case)
    A.PRINCIPAL.set(ADMIN)
    check(st(x)["standing"] == "provisional" and "could not be read" in str(st(x)["missing"]), "where the reviews cannot be read, nothing is concluded", x)

    # ---- a recovery draw counts for the claim it named, and the refusal names this route
    app = {"application_id": "app-x", "commission": "RR-13", "scope": "s", "evidence": [{"request_id": "r", "holds_applied_family": False}],
           "declarations": [{"declaration": "T.main@" + "a" * 32, "standing": "current"}]}
    ev = lambda claim: [{"request_id": "r", "kind": "closed-draw", "commission": "RR-13", "claim_record": claim}]  # noqa: E731
    j = {"line": ["RR-13"], "reviews": [{"id": "1", "independent": True, "verdict": "stands", "state": "current"}]}
    check((RV.conclusion(app, ev("T.main"), j)["standing"], RV.conclusion(app, ev("T.other"), j)["standing"],
           RV.conclusion(app, ev(None), j)["standing"]) == ("concluded", "provisional", "provisional"), "a recovery draw is tied to its claim")
finally:
    bank.terminate()
print(f"\n{passed} passed, {failed} failed")
raise SystemExit(bool(failed))
