"""Mathematical orientation and the review of declarations through the gateway.
    python3 CascadeServer/tests/orientation_test.py
Without a server: views and facts are built from a few rows by CascadeMemory/consolidation/views.py, the commissions
are a throwaway instance of the real service, and calls go through the gateway's own dispatch, so what a reader with
an open first reading is refused is what the server refuses.
"""
import asyncio
import hashlib
import importlib.util
import json
import os
import sys
import tempfile
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
T = Path(tempfile.mkdtemp(prefix="orientation-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state/gateway"), CASCADE_REPO_SNAPSHOT=str(REPO),
                  CASCADE_CORPUS_DIR=str(T / "corpus"), CASCADE_RESEARCH_ROOT=str(T / "r"), CASCADE_COMMISSIONS_ROOT=str(T / "c"),
                  CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_VERSIONS_JSON=str(vj))
(T / "r").mkdir()
(T / "state/gateway").mkdir(parents=True)
sys.path[:0] = [str(HERE.parent / "gateway"), str(REPO / "CascadeMemory/consolidation")]
from cascade_gateway import app as A, core as C, edition as ED, facts as F, inspect as I, orientation as OR, research as R, reviews as RV  # noqa: E402
import views  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:600]}]" if not cond and extra != "" else ""))


def row(name, kind="theorem", refs=(), proof=(), closure="a", gloss="b", **kw):
    area = name.split(".")[1]
    return {"name": name, "kind": kind, "module": f"CascadeMemory.{area}.Basic", "file": f"CascadeMemory/{area}/Basic.lean",
            "line": 1, "tier": "research", "refs": {"statement": list(refs), "proof": list(proof)}, "size": [3, 9],
            "established": "proved" if kind == "theorem" else "-", "sig": f"{name} : Stated", "binders": [], "outside": [],
            "digests": {"statement": hashlib.md5(name.encode()).hexdigest(), "closure": closure * 32, "gloss": gloss * 32}, **kw}


def lead(kind, text, names, key, score=1.0, area="Pan"):
    return {"kind": kind, "names": names, "files": [f"CascadeMemory/{area}/Basic.lean"], "text": text, "score": score, "key": key}


LEADS = [lead("import", "Pan imports Stove", [], "i1"), lead("family", "pot = kettle", ["Cascade.Pan.Pot"], "f1"),
         lead("names", "pot, kettle", ["Cascade.Pan.Pot"], "n1"), lead("family", "heats = warms", ["Cascade.Stove.heats"], "f2", area="Stove")]


def serve(key, rows, wanted=None, leads=LEADS, since=None, headers=None):
    """Publish an edition of these rows and point `current` at it, as the refresh does."""
    d = T / "corpus/editions" / key
    (d / "facts").mkdir(parents=True)
    raw = {"facts.jsonl": "".join(json.dumps(r) + "\n" for r in rows), "wanted.json": json.dumps(wanted or {}),
           **({"headers.json": json.dumps(headers)} if headers else {})}
    for n, t in raw.items():
        (d / "facts" / n).write_text(t)
    (d / "facts/FACTS.json").write_text(json.dumps(
        {"schema": F.SCHEMA, "files": {n: hashlib.sha256(t.encode()).hexdigest() for n, t in raw.items()}}))
    views.build(d / "facts", d / "views", log=lambda *_: None)
    (d / "leads").mkdir()
    (d / "leads/leads.json").write_text(json.dumps({"leads": leads}))
    if since:
        (d / "comparison").mkdir()
        (d / "comparison/since.json").write_text(json.dumps(since))
        (d / "comparison/edition.json").write_text(json.dumps(dict(since, key=since["key"] + "e", questions=[], edition="1.0.0", revision=f"rev-{key}")))
    (d / "EDITION.json").write_text(json.dumps({"schema": ED.SCHEMA, "revision": f"rev-{key}", "foundation_build": "B",
                                                "built_at": "2026-12-22T00:00:00Z"}))
    (T / "corpus/wanted.json").write_text(json.dumps({"key": key}))
    tmp = T / "corpus/next"
    tmp.symlink_to(d)
    os.replace(tmp, T / "corpus/current")


def base(**heats):
    return [row("Cascade.Pan.Pot", "structure", doc="SECRETGLOSS the pot.", parts=["w : Nat"], closure="1"),
            row("Cascade.Pan.full", "definition", ["Cascade.Pan.Pot"], value="3 < p.w", closure="2"),
            row("Cascade.Pan.holds", refs=["Cascade.Pan.full"], doc="SECRETDOC", closure="3"),
            row("Cascade.Pan.not_all_full", refs=["Cascade.Pan.full"], roles=["limit"], closure="4"),
            row("Cascade.Stove.heats", refs=["Cascade.Pan.Pot"], proof=["Cascade.Pan.holds"], closure="5", **heats)]


async def call(tool, **args):
    """Through the gateway's own dispatch; returns the answer or the refusal's text."""
    try:
        res = await A.mcp.call_tool(tool, args)
    except Exception as e:  # noqa: BLE001
        return f"REFUSED {e}"
    out = getattr(res, "structured_content", None)
    if out is None:                     # a tool without an output schema answers with its JSON as text
        texts = [getattr(c, "text", "") for c in res.content]
        try:
            out = json.loads(texts[0])
            for t in texts[1:]:             # opening leads come as a block of their own
                out.update(json.loads(t))
        except ValueError:
            out = "".join(texts)
    return f"REFUSED {out}" if getattr(res, "is_error", False) else out


async def absent(name, build=None, release=None):
    raise C.NotFound(f"{name} is not a declaration of the active build")


async def absent_trace(name, *a, **k):
    raise C.NotFound(f"{name} is not a declaration of the active build")


async def main():
    spec = importlib.util.spec_from_file_location("svc", REPO / "CascadeServer/research/cascade_research_service.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    m.Handler.log_message = lambda *a, **k: None
    m.init_commissions()
    threading.Thread(target=m.Server(m.SOCK, m.Handler).serve_forever, daemon=True).start()
    A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["inspect", "memory", "lean"]))
    I.inspect_definition = absent

    ok("no generated views" in str(await call("landscape")), "without an edition the landscape says none is served")
    serve("one", base(), headers={"CascadeMemory/Pan/Basic.lean": "Kitchenware, after SRC-0001."})
    r = await call("landscape")
    ok("**Pan**" in r["landscape"] and r["from"]["revision"] == "rev-one" and r["from"]["current"], "the landscape and its stamp", r)
    ok(len((await call("landscape", detail="extended"))["landscape"]) > len(r["landscape"]), "the extended level")
    r = await call("development", name="pan")
    ok("Cascade.Pan.full" in r["view"] and r["development"] == "Pan", "a development, whatever the case of its name", r)
    ok((await call("development", name="Pan/Handles"))["development"] == "Pan", "a part, as the word search names it, opens its development")
    r = await call("development", name="Pan", group="full")
    ok("Cascade.Pan.holds" in r["view"] and "Cascade.Pan.Pot :" not in r["view"], "the statements about one construction", r)
    ok("there are: Pan, Stove" in str(await call("development", name="../facts")), "an unknown name lists the developments")

    # ranked words: the words of names, docstrings and constants, whatever their form
    r = await call("search_theorems", query="is every pot holding heat", match="words")
    ok([x["name"] for x in r["results"]][0] in ("Cascade.Pan.holds", "Cascade.Stove.heats") and r["population"]["current"],
       "word search finds declarations by the words of a question", r)
    names, A.I.search_theorems = A.I.search_theorems, lambda *a, **k: {"results": []}      # the fixture has no build to read
    r = await call("search_theorems", query="two zeppelins")
    A.I.search_theorems = names
    ok(r["results"] == [] and 'match="words"' in r.get("next", ""), "a phrase asked of names only is sent to the word search", r)
    r = await call("search_theorems", query="zeppelins", match="words")
    ok(r["results"] == [] and r["words_nothing_has"] == ["zeppelins"], "and names the words nothing has", r)
    ok("REFUSED" in str(await call("search_theorems", query="pot", match="words", population="adopted")), "it reads one population")
    # many who ask at once of an edition nobody has read yet: it is read once and indexed once
    F._CACHE.clear()
    read, made, real, index = [], [], F._read, A.W.Index
    F._read = lambda d: (read.append(d), time.sleep(.05), real(d))[-1]
    A.W.Index = lambda f: (made.append(f), time.sleep(.05), index(f))[-1]
    got = await asyncio.gather(*(asyncio.to_thread(A.W.search, "pot") for _ in range(8)))
    F._read, A.W.Index = real, index
    ok((len(read), len(made)) == (1, 1) and all(g == got[0] and g["results"] for g in got), "eight who ask at once wait for one index", (len(read), len(made)))
    # a file's opening comment finds the file's declarations and the part they are in, behind a word of their own
    f, _ = F.load()
    with_header = F.Facts(f.path, f.meta, f.rows, f.wanted, {"CascadeMemory/Stove/Basic.lean": "# A griddle and a pot (B072)"})
    ix = A.W.Index(with_header)
    hits, unknown, _ = ix.search("griddle")
    ok([n for _, n, _ in hits] == ["Cascade.Stove.heats"] and not unknown, "word search reads the opening comment of a file", hits)
    ok(A.W.by_part(hits, dict(zip(ix.names, ix.parts))) == ["Stove/Basic"], "and names the part it is about")
    ok(ix.search("pot")[0][0][1] == "Cascade.Pan.Pot", "a declaration's own words weigh more")
    ok(ix.search("B072")[1] != [], "a commission's number is not a word of the mathematics")
    r = await call("search_theorems", query="holding heat", match="words")
    ok(r["parts"][:1] in (["Pan/Basic"], ["Stove/Basic"]), "the answer names the parts too, headers or none", r)

    # existing: the script's own answer (over the committed index here; no edition index in this fixture)
    r = await call("existing", residuals=True, limit=2)
    ok(len(r["families"]) == 2 and r["next_offset"] == 2, "existing: what is unsettled, a page at a time", r)
    ok("not in the index" in (await call("existing", name="--help"))["note"], "a name is never read as an option")
    ok("REFUSED" in str(await call("existing", name="x", coverage=True)), "one question at a time")

    # the lead starts with the landscape, whoever opened the commission and however many led it before
    ok("orientation" not in await call("commission_open", commission="B1-A93", text="# Pots"), "whoever opens a commission is not given it")
    ok("orientation" not in await call("commission_status", commission="B1-A93"), "nor a call that is not the lead's")
    want = await call("landscape")
    r = [await call("commission_status", commission="B1-A93", participant_id="lead") for _ in range(2)]
    ok("**Stove**" in want["landscape"] and [x["orientation"] for x in r] == [want, want], "the lead is, each time", r)

    # a declaration outside the adopted build
    v = (await call("inspect_definition", name="Cascade.Pan.full"))["corpus"]
    ok(v["value"] == "3 < p.w" and v["stated_with"] == ["Cascade.Pan.Pot"] and v["limits_involving_it"] == ["Cascade.Pan.not_all_full"]
       and v["home"] == "CascadeMemory/Pan/Basic.lean:1", "a research declaration has its view", v)
    ok("SRC-0001" in v["file_opens"], "with the opening of its file, where a publication is cited", v)
    c = A.OR.citing(["SRC-0001", "SRC-0002"])
    ok(list(c) == ["SRC-0001"] and any("SRC-0001" in x["passage"] and x["file"] == "CascadeMemory/Pan/Basic.lean" for x in c["SRC-0001"]),
       "and a publication's record can say where it is cited", c)
    asked, A.L.call = A.L.call, lambda p, path, body: asyncio.sleep(0, {"view": "full", "records": [{"id": "SRC-0001"}, {"id": "SRC-0002"}]})
    r = await A.L.op_query(None, ids=["SRC-0001", "SRC-0002"])
    ok([bool(x["cited_in"]) for x in r["records"]] == [True, False], "which library_query does for the sources it is asked for", r)
    A.L.call = asked
    ok("REFUSED" in str(await call("inspect_definition", name="Cascade.Pan.nothing")), "an unknown one is still refused")
    r = str(await call("inspect_definition", name="Pan.full"))
    ok("REFUSED" in r and "Did you mean: Cascade.Pan.full" in r, "with the name it may have meant", r)

    # tracing: a research declaration in the corpus, and an adopted one's research users beside the release's answer
    real_trace, I.trace_dependencies = I.trace_dependencies, absent_trace
    r = await call("trace_dependencies", name="Cascade.Pan.Pot", direction="used_by")
    ok(r["answered_from"] == "corpus" and [x["name"] for x in r["used_by"]] == ["Cascade.Pan.full", "Cascade.Stove.heats"]
       and r["from"]["current"], "who uses a research declaration", r)
    r = await call("trace_dependencies", name="Cascade.Stove.heats", transitive=True)
    ok({x["name"]: x["distance"] for x in r["uses"]} == {"Cascade.Pan.Pot": 1, "Cascade.Pan.holds": 1, "Cascade.Pan.full": 2}, "what it rests on, all the way", r)
    ok((await A.REST["trace_dependencies"][0](name="Cascade.Pan.Pot", direction="used_by"))["answered_from"] == "corpus", "the same over REST")
    ok("Did you mean" in str(await call("trace_dependencies", name="Pan.holds")), "an unknown name is refused with its likely meaning")

    async def release_only(name, direction="uses", *a):
        return {"name": name, "direction": direction, "complete": True, "used_by": [], "count": 0}
    I.trace_dependencies = release_only
    r = await call("trace_dependencies", name="Cascade.Pan.full", direction="used_by")
    ok(r["count"] == 0 and r["corpus"]["count"] == 2, "nothing in the release is not nothing in the corpus", r)
    ok("corpus" not in await call("trace_dependencies", name="Cascade.Pan.full", direction="used_by", build="b"), "a named build answers for itself")
    I.trace_dependencies = real_trace

    # first reading
    who = dict(commission="B1-A93")
    critic = (await call("participant_issue", role="critic", purpose="reads it", **who))["participant_id"]
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id="lead", reader=critic,
                   claim="SECRETCLAIM", claim_source="Cascade.Pan.holds", **who)
    ok(r["reader"] == critic and "SECRET" not in str(r), "the lead opens it for the reader", r)
    r = await call("inspect_definition", name="Cascade.Pan.Pot", participant_id=critic, **who)
    ok("first reading of Cascade.Pan.holds open" in str(r) and "SECRET" not in str(r), "other tools are refused to the reader", r)
    for tool, a in (("search_theorems", {"query": "pot", "match": "words"}),
                    ("existing", {"name": "Cascade.Pan.Pot"}), ("commission_status", {}), ("landscape", {})):
        ok("REFUSED" in str(await call(tool, participant_id=critic, **{**who, **a})), f"{tool} too")
    ok("corpus" in await call("inspect_definition", name="Cascade.Pan.Pot", participant_id="lead", **who), "not to anyone else")
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id=critic, **who)
    ok("Cascade.Pan.holds : Stated" in r["statement"] and any("3 < p.w" in x for x in r["stated_with"]) and len(r["stated_with"]) == 2
       and "SECRET" not in str(r), "the reader sees the statement and its definitions, without a word about them", r)
    RV._OPEN.clear()                                        # a gateway restart forgets nothing the registry holds
    ok("REFUSED" in str(await call("landscape", participant_id=critic, **who)), "still refused after a restart")
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id=critic, account="Every pot is full.", **who)
    ok(r["intended_claim"] == "SECRETCLAIM" and "SECRETDOC" in str(r["glosses"]) and "SECRETGLOSS" in str(r["glosses"]),
       "recording it discloses the claim and the glosses", r)
    dig = r["declaration"]
    ok("corpus" in await call("inspect_definition", name="Cascade.Pan.Pot", participant_id=critic, **who), "and opens the rest")

    # reviews
    rev = dict(verdict="fails", grounds=[{"kind": "declaration", "name": "Cascade.Pan.Pot"}], participant_id=critic, **who)
    ok("changed since: gloss" in str(await call("review_declaration", declarations=[dict(dig, gloss="f" * 32)], **rev)),
       "a judgment of another version is refused")
    ok("REFUSED" in str(await call("review_declaration", declarations=[dig], **dict(rev, grounds=None))), "a verdict against names its ground")
    r = await call("review_declaration", declarations=[dig], **rev)
    ok("review_id" in r, "a review is filed", r)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]["reviews"]
    ok(len(v) == 1 and v[0]["state"] == "current" and v[0]["unanswered_objection"], "shown with the declaration, unanswered", v)
    moved = base()
    moved[2] = dict(moved[2], name="Cascade.Pan.holds_always")
    serve("three", moved)
    v = (await call("inspect_definition", name="Cascade.Pan.holds_always"))["corpus"]["reviews"]
    ok(v[0]["state"] == "current" and v[0]["declarations"][0]["read_as"] == "Cascade.Pan.holds", "it follows a rename", v)
    changed = base()
    changed[2]["digests"]["closure"] = "9" * 32
    serve("four", changed)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]["reviews"]
    ok(v[0]["state"] == "outrun" and "unanswered_objection" not in v[0], "a changed statement outruns it", v)
    ok("REFUSED" in str(await call("review_declaration", declarations=[dig], **rev)), "the older version is not judged unawares")
    r = await call("review_declaration", declarations=[dig], older_scope=True, **rev)
    ok("review_id" in r, "but can be, when the reviewer says so", r)

    # opening leads: beside a specialist's first answer, whatever it calls, and afterwards only what is new
    async def issue(role, **kw):
        return (await call("participant_issue", role=role, **{**who, **kw}))["participant_id"]
    arch = await issue("architect", purpose="how Cascade.Pan.Basic is built")
    r = await call("lab_status", participant_id=arch, **who)
    g = r.get("opening_leads") or {}
    ok(g.get("leads") == ["pot = kettle", "Pan imports Stove"] and g["from"]["revision"] == "rev-four" and g["scope"] == ["Cascade.Pan.Basic"],
       "an architect starts with its leads, in the scope its purpose names, stamped", r)
    ok("opening_leads" not in await call("landscape", participant_id=arch, **who), "once")
    ok("unchanged" in await call("opening_leads", participant_id=arch, **who), "asked again, the same scope has nothing new")
    r = await call("opening_leads", participant_id=arch, scope=["Pan", "Stove", "Cascade.Nowhere"], **who)
    ok(r["leads"] == ["heats = warms"] and r["not_in_the_corpus"] == ["Cascade.Nowhere"], "a wider scope gives what it adds", r)
    serve("five", changed, leads=LEADS + [lead("not_compiled", "Pan does not compile", [], "c1")])
    r = await call("opening_leads", participant_id=arch, **who)
    ok(r["leads"] == ["Pan does not compile"], "a new revision, what changed", r)
    r = await call("opening_leads", participant_id=arch, kind="family", scope=[], **who)
    ok(r["family"] == ["heats = warms", "pot = kettle"], "one kind in full, told or not", r)
    lex = await issue("lexicographer")
    r = await call("search_theorems", query="pot", match="words", participant_id=lex, **who)
    ok(r["opening_leads"]["leads"] == ["pot, kettle"] and r["opening_leads"]["scope"] == "the whole corpus" and r["results"],
       "a lexicographer gets its own kinds, with any call", r)
    for kw in ({"purpose": "JUDGE the proposed replacement"}, {"purpose": "look at Pan", "independent": True}):
        j = await issue("architect", **kw)
        r = [await call("landscape", participant_id=j, **who), await call("opening_leads", participant_id=j, **who)]
        ok("opening_leads" not in r[0] and list(r[1]) == ["withheld"], "a juror gets none, nor how many there are", r)
    ok("opening_leads" not in await call("landscape", participant_id=critic, **who), "other specialists get none")
    j = await issue("architect", purpose="reads a statement")
    await call("first_reading", declaration="Cascade.Pan.holds", participant_id=j, **who)
    ok("opening_leads" not in await call("lab_status", participant_id=j, **who), "nor does anyone during a first reading")
    ok("REFUSED" in str(await call("opening_leads", participant_id="architect-99", **who)), "an id nobody issued is refused")

    # residual questions: raised by the served edition's comparison, kept until settled, sent once
    eng = {"commission": "CE-90"}
    r = await call("commission_open", commission="CE-90", title="engineering", text="Repairs.")
    ok(not isinstance(r, str), "an engineering commission", r)

    def question(key, asks, kind, *names, evidence=None):
        return {"key": key * 16, "asks": asks, "kind": kind, "what": f"{kind} here.", "declarations": list(names), "count": len(names),
                "modules": ["M"], "evidence": evidence or {}, "successors": [], "evidence_digest": key * 16}

    def compared(key, *questions):
        return {"key": key, "execution": {"status": "completed"}, "inputs": {"a": {"revision": "r1"}, "b": {"revision": "r2"}},
                "classes": {"M0": 10, "M1": 2, "M2": 0, "M3": 1}, "additions": 3, "coverage": {"unresolved": len(questions)},
                "refused": [], "questions": list(questions)}
    pot, kettle, stove = (question("a", "Lexicographer", "migration_evidence_missing", "Cascade.Pan.holds"),
                          question("b", "Formalizer", "recovery_chain_broken", "Cascade.Pan.full"),
                          question("c", "Migration Assistant", "build_failed", "Cascade.Stove.heats", "Cascade.Stove.warms"))
    serve("six", changed, since=compared("cmp1", pot, kettle, stove))
    ka, kb, kc = ("Q-" + c * 16 for c in "abc")
    for tool in ("commission_status", "lab_status"):
        q = (await call(tool, participant_id="lead", **eng)).get("questions") or {}
        ok(q.get("unsettled") == 3 and any("lexicographer" in x and "Cascade.Pan.holds" in x for x in q["questions"]), f"{tool} shows what is unsettled", q)
        ok("questions" not in await call(tool, participant_id="lead", **who), f"{tool}: main's questions are not a mathematical commission's")
    ok("questions" not in await call("lab_status", participant_id=critic, **eng), "nor a specialist's")
    b = await A.session_brief("CE-90")
    ok(b["packet"]["key"] == ka and b["packet"]["dispatch"]["issue"]["purpose"] == ka, "what the session hook injects", b)
    r = await call("commission_open", commission="CE-91", title="engineering", text="More.", continues="CE-90")
    b = await A.session_brief("CE-91")
    ok("CE-90" not in str(b) and "quiet" not in b, "and nothing of the commission it continues", b)
    heard, A.U.last_calls = A.U.last_calls, lambda: {}
    b = await A.session_brief("CE-91")
    A.U.last_calls = heard
    ok(b["quiet"]["commissions"] == [R.canonical(who["commission"]), "CE-90"], "the open commissions nobody has worked in for a day", b)
    ok("questions" not in await A.session_brief(who["commission"]), "and nothing of it to a mathematical commission")
    p = await call("residual_questions", key=ka, **eng)
    ok(p["dispatch"]["issue"]["role"] == "lexicographer" and "Stated" in p["declarations"][0]["now"] and ka in p["dispatch"]["tell_it"], "one with its evidence and its brief", p)
    ok("REFUSED" in str(await call("residual_questions", key=ka, **who)), "outside the view there is no such question")
    issue_q = lambda role, key, **kw: call("participant_issue", role=role, purpose=f"Question {key}", **{**eng, **kw})  # noqa: E731
    ok("asks for the lexicographer" in str(await issue_q("critic", ka)), "the wrong specialist is refused")
    one = (await issue_q("lexicographer", ka))["participant_id"]
    ok("already sent" in str(await issue_q("lexicographer", ka)), "and a second one")
    q = (await call("lab_status", **eng))["questions"]
    ok(q["awaiting_a_specialist"] == 2 and q["unsettled"] == 3, "sent, it stays visible and is not offered again", q)
    back = lambda who_, key, response, disposition="open", **kw: call("question_answer", participant_id=who_, key=key,  # noqa: E731
                                                                      response=response, disposition=disposition, **{**eng, **kw})
    r = await back(one, ka, "deterministic remedy", "settled")
    ok(r["disposition"] == "settled" and r["recorded"] == {"response": "deterministic remedy", "disposition": "settled"}, "an answer is two labels", r)
    ok((await back(one, ka, "deterministic remedy", "settled")).get("replayed"), "and is taken once")
    ok("REFUSED" in str(await back(one, ka, "It is a renaming.", "settled")) and "REFUSED" in str(await back(one, ka, "premise disputed", "done")), "a sentence is not one of them")
    ok("REFUSED" in str(await back(one, ka, "premise disputed", text="why")), "nor is there anywhere to put it")
    form = (await issue_q("formalizer", kb))["participant_id"]
    ok("REFUSED" in str(await back(form, ka, "premise disputed")), "only the participant sent for a question answers it")
    r = await back(form, kb, "judgment-dependent", refer="critic")
    ok(r["asks"] == "critic", "a referral hands it on", r)
    crit = (await issue_q("critic", kb))["participant_id"]
    r = await back(crit, kb, "judgment-dependent", refer="formalizer")
    ok(r == {"question": kb, "state": "answered", "recorded": {"response": "judgment-dependent", "disposition": "open"}, "disposition": "open"},
       "but never back, and a judgment settles nothing by itself", r)
    mig = (await issue_q("migration-assistant", kc))["participant_id"]
    r = await back(mig, kc, "premise disputed")
    ok(r["disposition"] == "open", "a disputed premise leaves it open", r)
    again = [question("d", "Lexicographer", "migration_evidence_missing", "Cascade.Pan.Pot"), question("e", "Migration Assistant", "build_failed", "Cascade.Stove.heats")]
    serve("seven", changed, since=compared("cmp2", pot, *again))
    q = await call("residual_questions", **eng)
    ok([ka in str(q), kb in str(q), kc in str(q), "Q-" + "e" * 16 in str(q)] == [False, True, False, True],
       "a settled one is not raised again on the same evidence; other evidence supersedes", q)
    here = {"detail": {"candidates": [{"name": "Cascade.Pan.holds"}, {"name": "Cascade.Pan.full"}]}}
    gone = {"detail": {"proposed": {"name": "Cascade.Pan.vanished"}}}
    kept = [{"kind": "migration_evidence_missing", "count": 1, "declarations": [n], "evidence": x}
            for n, x in (("Cascade.Pan.holds", here), ("Cascade.Pan.vanished", gone), ("Cascade.Pan.holds", gone))]
    corpus = A.Q.F.load()[0]
    ok([A.Q._stands(x, corpus) for x in kept] == [True, False, False], "a declaration that is still there is no question; one that is not, or has another successor, is", kept)
    lex2 = (await issue_q("lexicographer", "Q-" + "d" * 16))["participant_id"]
    await back(lex2, "Q-" + "d" * 16, "deterministic remedy", "settled")
    r = await call("residual_questions", report=True, **eng)
    e = r["since_the_last_edition"]
    ok(e["edition"] == "1.0.0" and e["revision"] == "rev-seven" and e["classes"]["M3"] == 1, "the corpus against the last edition, stamped with both", e)
    ok(r["questions"]["all"] == 5 and r["questions"]["disposition"] == {"open": 2, "settled": 2, "superseded": 1} and len(r["judgments"]) == 2
       and r["by_application"]["integration"]["settled_mechanically"] == 26, "every question is counted once", r["questions"])


asyncio.run(main())
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
