"""Reviews of declarations and first readings in the commission registry: evidence is written once, at
the digests given, beside the commissions; a reader's account comes before what it is compared with.
    python3 CascadeServer/research/declaration_reviews_test.py
"""
import importlib.util, json, os, socket, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="decl-reviews-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_COMMISSIONS_ROOT=str(T / "c"), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"),
                  CASCADE_VERSIONS_JSON=str(vj))
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.init_commissions()
srv = m.Server(m.SOCK, m.Handler)
threading.Thread(target=srv.serve_forever, daemon=True).start()
n = passed = failed = 0


def call(path, body):
    global n
    n += 1
    body = dict(body, principal="test", **({} if "request_id" in body else {"request_id": f"req-{n:06d}"}))
    s = socket.socket(socket.AF_UNIX); s.connect(m.SOCK)
    raw = json.dumps(body).encode()
    s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


def dg(name, c="c"):
    return {"name": name, "statement": "a" * 32, "closure": c * 32, "gloss": "e" * 32}


C = "B1-A92"
call("/commission/open", {"commission": C, "text": "# Readings"})
ACC = "a1" * 32
critic = call("/commission/participant", {"commission": C, "role": "critic", "purpose": "p"})["participant_id"]
other = call("/commission/participant", {"commission": C, "role": "formalizer", "purpose": "p"})["participant_id"]
as_ = lambda p, **k: {"commission": C, "participant_id": p, **k}

# a first reading: opened by the lead for a reader, claim held back, recorded once
r = call("/decl/reading/open", as_("lead", reader=critic, declaration=dg("X.t"), claim="every tree has a root", claim_source="brief"))
ok(r["ok"] and r["participant_id"] == critic and "claim" not in r, "the lead opens a reading and the claim is not in the answer", r)


def kept(words):
    """Where the service's stores hold these words: its files, and everything its repository ever committed."""
    return sorted(str(p.relative_to(T)) for p in T.rglob("*") if p.is_file() and ".git" not in p.parts and words in p.read_text(errors="ignore")) \
        + (["git"] if words in m.cgit("log", "--all", "-p").stdout else [])


ok(kept("every tree has a root") == [f"c/held-claims/{r['reading']}"], "until it is recorded the claim is held in one file, neither journalled nor committed", kept("every tree has a root"))
st = call("/decl/reading/state", as_(critic))
ok(st["open"]["declaration"] == "X.t" and "claim" not in json.dumps(st), "the state names the declaration and never the claim", st)
ok(call("/decl/reading/state", as_("lead"))["open"] is None, "nobody else has it open")
ok(not call("/decl/reading/open", as_("lead", reader=critic, declaration=dg("X.u")))["ok"], "one reading at a time")
ok(not call("/decl/reading/open", as_(other, reader=critic, declaration=dg("X.u")))["ok"], "only the lead opens one for someone else")
ok(not call("/decl/reading/record", as_(other, account_sha256=ACC))["ok"], "nobody records another's reading")
ok(not call("/decl/reading/record", as_(critic, text="It says trees have roots."))["ok"], "the account itself is not taken, only its digest")
rec = call("/decl/reading/record", as_(critic, account_sha256=ACC, request_id="rec-000001"))
ok(rec["ok"] and rec["claim"] == "every tree has a root" and rec["digests"]["closure"] == "c" * 32, "recording discloses the claim", rec)
ok(kept("every tree has a root") == [], "and afterwards nowhere: not the journal, not a commit", kept("every tree has a root"))
ok(call("/decl/reading/record", as_(critic, account_sha256=ACC, request_id="rec-000001"))["reading"] == rec["reading"],
   "the same request answers the same")
ok(not call("/decl/reading/record", as_(critic, account_sha256="e" * 64))["ok"], "an account is not rewritten")

# judgments
G = [{"kind": "hypothesis", "name": "Nonempty X"}]
r1 = call("/decl/review", as_(critic, declarations=[dg("X.t")], verdict="fails", grounds=G))
ok(r1["ok"], "a review is filed", r1)
ok(not call("/decl/review", as_(critic, declarations=[dg("X.t")], verdict="narrowed", grounds=G))["ok"], "narrowed needs its scope")
ok(not call("/decl/review", as_(critic, declarations=[dg("X.t")], verdict="fails"))["ok"], "fails names its ground")
ok(not call("/decl/review", as_(critic, declarations=[dg("X.t")], verdict="fine"))["ok"], "an unknown verdict is refused")
ok(not call("/decl/review", as_(critic, declarations=[{"name": "X.t"}], verdict="stands"))["ok"], "digests are required")
ok(not call("/decl/review", as_("critic-9", declarations=[dg("X.t")], verdict="stands"))["ok"], "a stranger cannot file")
ok(not call("/decl/review", as_(other, declarations=[dg("Y.z", "d")], verdict="stands", answers=[r1["review_id"]]))["ok"],
   "an answer is about the same declaration")
r2 = call("/decl/review", as_(other, declarations=[dg("X.t")], verdict="narrowed", scope=["Nonempty X"], grounds=G, text="So restrict it.",
                              answers=[r1["review_id"]]))
ok(r2["ok"], "another participant answers it", r2)
got = call("/decl/reviews", {"names": ["X.t"]})
by = {r["id"]: r for r in got["reviews"]}
ok(by[r1["review_id"]]["answered_by"] == [r2["review_id"]] and by[r1["review_id"]]["first_readings"] == [rec["reading"]],
   "it lists who answered and the reader's own first reading", got)
ok(len(got["first_readings"]) == 1 and got["first_readings"][0]["account_sha256"] == ACC and "text" not in got["first_readings"][0], "that a reading was given comes with them, without its words", got)
ok(len(call("/decl/reviews", {"names": ["Moved.t"], "closures": ["c" * 32]})["reviews"]) == 2, "found by closure under another name")
ok(call("/decl/reviews", {"names": ["X.other"]})["reviews"] == [], "nothing for another declaration")
cites = call("/decl/cites", {})
ok({"name": "X.t", "closure": "c" * 32} in cites["citations"] and set(cites) <= {"ok", "citations"} and all(set(c) == {"name", "closure"} for c in cites["citations"]),
   "the integration check gets the reviewed names with their closure digests, and nothing else", cites)
f = m.CREPO / m.DECL_REVIEWS / f"{r1['review_id']}.md"
ok(not any(w in p.read_text() for p in m.CREPO.rglob("*.md") for w in ("So restrict it", "every tree has a root") if "commissions" not in str(p.relative_to(m.CREPO)).split("/")[:1]),
   "neither the claim nor a commentary is kept once recorded")
ok(f.exists() and "X.t" in f.read_text() and not m.cgit("status", "--porcelain").stdout.strip(), "kept as a committed file")

print(f"\n{passed} passed, {failed} failed")
raise SystemExit(bool(failed))
