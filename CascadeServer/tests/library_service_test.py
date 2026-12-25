# Local test of the CascadeLibrary service (no root needed): python3 library_service_test.py ../library/cascade_library_service.py
import json, os, socket, subprocess, sys, time, tempfile
root = tempfile.mkdtemp(); sock = root + "/l.sock"
here = os.path.dirname(os.path.abspath(__file__))
service = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "../library/cascade_library_service.py")
env = dict(os.environ, CASCADE_LIBRARY_ROOT=root, CASCADE_LIBRARY_SOCKET=sock)
svc = subprocess.Popen([sys.executable, "-I", "-B", service], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
for _ in range(50):
    if os.path.exists(sock): break
    time.sleep(0.1)
OWNER = {"principal": "admin:will", "scopes": ["admin"], "owner": True}
INV = {"principal": "oauth:Claude", "scopes": ["library", "inspect"], "owner": False}
OTHER = {"principal": "x", "scopes": ["inspect"], "owner": False}
def call(path, body=None, who=INV, method="POST"):
    b = dict(body or {}, _caller=who); raw = json.dumps(b).encode()
    s = socket.socket(socket.AF_UNIX); s.connect(sock)
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: l\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)): d += c
    head, _, payload = d.partition(b"\r\n\r\n"); return int(head.split()[1]), json.loads(payload)
P = F = 0
def check(cond, name, extra=""):
    global P, F
    if cond: P += 1; print("PASS", name)
    else: F += 1; print("FAIL", name, extra)
def reg(t, rec, part="lead", who=INV, id=None, rid=None, com="B3-A14", binding=True):
    # the gateway passes the commission binding it checked (design #79 step 3): commission, participant, role
    role = part if part in ("lead", "owner") else part.rsplit("-", 1)[0]
    b = {"record_type": t, "record": rec, "participant_id": part, "id": id, "request_id": rid}
    if binding:
        b["_binding"] = {"commission": com, "participant_id": part, "role": role}
    return call("/register", b, who)

src = {"kind": "paper", "title": "Universal coalgebra: a theory of systems", "authors": ["J.J.M.M. Rutten"], "year": 2000, "identifiers": {"doi": "10.1016/S0304-3975(00)00056-6"},
       "traditions": ["coalgebra-bisimulation"], 
       "access": {"provenance": "CWI institutional repository, final version", "license": "publisher copyright; author-deposited final version",
                  "license_source": "https://ir.cwi.nl/pub/48"}}
c, r = reg("source", src); check(c == 200 and r["id"] == "SRC-0001", "register source", r)
check(r["record"]["access"]["delivery"]["passages"] == "owner" and r["record"]["access"]["holding"] == "record-only", "defaults: owner-only passages, record-only")
c, r = reg("source", dict(src, access=dict(src["access"], delivery={"passages": "any-authenticated"}))); check(c == 400, "investigator cannot set delivery inside a source", r)
c, r = reg("source", src, rid="req-abcdef1"); c2, r2 = reg("source", src, rid="req-abcdef1")
check(r2.get("replayed") and r2["id"] == r["id"], "idempotent request id")
c, r = reg("source", dict(src, title="other"), rid="req-abcdef1"); check(c == 409, "reused request id with different params refused")

# hold a text (owner ingest) -- text file with distinctive sentences
txt = ("Page one. A bisimulation between two systems is a relation that is itself the carrier of a system such that both projections are homomorphisms of systems.\f"
       "Page two. Every system has a largest bisimulation which is an equivalence relation called bisimilarity on its states.")
open(root + "/inbox/f.bin", "w").write(txt)
c, r = call("/ingest", {"source": "SRC-0001", "filename": "f.bin"}, INV); check(c == 403, "investigator cannot ingest")
c, r = call("/ingest", {"source": "SRC-0001", "filename": "f.bin"}, OWNER); check(c == 200 and r["pages"] == 2, "owner ingests text", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 1}, INV); check(c == 403, "owner-only delivery: investigator cannot read", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 1}, OWNER); check(c == 200 and "bisimulation" in r["pages"][0]["text"], "owner can read")
c, r = call("/search", {"query": "largest bisimulation"}, INV)
check(c == 200 and r["texts"] and r["texts"][0]["snippets"] is None and r["texts"][0]["pages"] == [2, 1], "search shows matching pages, best first, but no snippet text", r)
c, r = reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "none", "basis": "test"}); check(c == 403, "investigator cannot set delivery")
c, r = reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "none", "basis": "author-deposited version; consultation only"}, part="owner", who=OWNER)
check(c == 200, "owner sets delivery", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 2}, INV); check(c == 200, "investigator reads after owner widens passages")
c, r = call("/read", {"source": "SRC-0001", "first_page": 2}, OTHER); check(c == 403, "token without library scope cannot read commissioned-investigators text")
c, r = call("/search", {"query": "largest bisimulation"}, INV); check(r["texts"][0]["snippets"] is None, "snippets still withheld (snippets=none)")
reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "same-as-passages", "basis": "b"}, part="owner", who=OWNER)
c, r = call("/search", {"query": "largest bisimulation"}, INV); check(r["texts"][0]["snippets"] and "largest" in r["texts"][0]["snippets"][0]["text"], "snippets once allowed")

# search: a result need not have every word, and the rarest words decide the order
more = lambda n, title, **k: reg("source", dict(src, title=title, identifiers={"arxiv": f"2001.0000{n}"}, traditions=[], **k))[1]["id"]
s2, s3, s4 = more(1, "Limits in categories of systems"), more(2, "Categories for everyone", kind="book"), more(3, "Systems of categories and bisimulation of categories")
c, r = call("/search", {"query": "bisimulation categories nowhere-to-be-found"})
check(c == 200 and r["records"][0]["id"] == s4 and {x["id"] for x in r["records"]} >= {s2, s3}, "partial matches are ranked, the one with most of the words first", r["records"])
c, r = call("/search", {"query": "limits categories"}); check(r["records"][0]["id"] == s2, "and a rare word counts more than a common one", r["records"])
c, r = call("/search", {"query": "zzz"}); check(r["records"] == [] and r["texts"] == [], "nothing is found where no word is")
c, r = call("/search", {"query": "largest homomorphisms absentword"})
check(sorted(r["texts"][0]["pages"]) == [1, 2] and r["texts"][0]["snippets"], "texts likewise, page by page", r["texts"])

# a snippet shows the rarest word of the query that the page has, where most of the others stand with it
S = {}
exec(open(os.path.join(here, "../library/cascade_library_service.py")).read().split("# ------------------------------------------------------------------------------------------- HTTP")[0], S)
page = "the start of it all and nothing of note. " * 20 + "A bisimulation. " + "the end of it. " * 40 + "the largest bisimulation is defined"
order, weight = S["ranked"]([page, "the other page of the text", "the largest of all"], ["the", "of", "largest", "bisimulation", "absent"])
check("the largest bisimulation is defined" in S["snippet"](page, weight), "a snippet is centred on the rarest word, not on the first common one", S["snippet"](page, weight))
check("bisimulation" in S["snippet"](page, {"the": 0.1, "bisimulation": 1}), "with one rare word too")

# the record types there are, and no other
for t in ("card", "formalization", "bridge", "review", "assessment", "question"):
    c, r = reg(t, {"source": "SRC-0001"}); check(c == 400 and r["error"] == "record_type must be one of ['source', 'delivery']", f"{t}: an unknown record type", r)
for i in ("CARD-0001", "FRM-0001", "BRG-0001", "../x"):
    c, r = call("/read", {"source": i}); check(c == 400 and "not a source's id" in r["error"], f"{i} is no source's id", r)
c, r = call("/query", {"record_type": "card"}); check(c == 400 and "no field record_type" in r["error"], "a filter there is not is refused", r)
for path in ("/export", "/record_build", "/cites"):
    check(call(path)[0] == 404, f"no route {path}")
c, r = reg("source", src, binding=False); check(c == 403 and "binding" in r["error"], "a write without the gateway's commission binding is refused", r)
c, r = reg("source", dict(src, our_reading="R")); check(c == 400 and "no field our_reading" in r["error"], "a field a record does not have is refused", r)

# correcting a record, listings, and what a review is checked against
c, r = reg("source", dict(src, title="Universal coalgebra"), id="SRC-0001")
check(c == 200 and r["action"] == "updated" and r["record"]["access"]["holding"] == "stored" and r["record"]["access"]["delivery"]["passages"] == "commissioned-investigators"
      and r["record"]["access"].get("sha256"), "a correction keeps the text, its digest and its delivery", r)
c, r = call("/query", {}); check(r["view"] == "brief" and all("passages" in x and "held" in x for x in r["records"]), "listings are brief and say who may read", r)
c, r = call("/query", {"kind": "book"}); check([x["id"] for x in r["records"]] == [s3], "by kind", r)
c, r = call("/query", {"tradition": "coalgebra-bisimulation"}); check("SRC-0001" in [x["id"] for x in r["records"]], "by tradition")
c, r = call("/query", {"ids": ["SRC-0001"]}); check(r["view"] == "full" and r["records"][0]["identifiers"], "naming ids returns the full record")
check(call("/query", {"view": "summary"})[0] == 400, "view is brief or full")
import hashlib
c, r = call("/texts", {"ids": ["SRC-0001", s2, "SRC-0999"]})
kept = {i: r["sources"][i].pop("record") for i in ("SRC-0001", s2)}
check(c == 200 and r["sources"] == {"SRC-0001": {"held": True, "sha256": hashlib.sha256(txt.encode()).hexdigest()}, s2: {"held": False, "sha256": None}}, "the digest of a held text, and no text", r)
of_record = lambda: call("/texts", {"ids": ["SRC-0001"]})[1]["sources"]["SRC-0001"]["record"]
reg("source", dict(src, title="Universal coalgebra", access=dict(src["access"], provenance="another copy")), id="SRC-0001")
same = of_record(); reg("source", dict(src, title="Another work"), id="SRC-0001"); differs = of_record()
check(same == kept["SRC-0001"] != kept[s2] and differs != same, "the digest of a record is of the work and edition it names, and of nothing else")
reg("source", dict(src, title="Universal coalgebra"), id="SRC-0001")

# numbers are never reused
last = more(4, "To be removed"); os.remove(root + f"/records/source/{last}.json")
n1 = more(5, "After a removal"); check(int(n1[4:]) == int(last[4:]) + 1, "a removed record's number is not reissued", n1)
os.remove(root + "/ids.json"); os.remove(root + f"/records/source/{n1}.json")
n2 = more(6, "After the counter was lost"); check(int(n2[4:]) == int(n1[4:]) + 1, "nor after the counter file is lost", n2)
c, r = call("/status", method="GET"); check(set(r) == {"ok", "service", "sources", "texts_held"} and r["texts_held"] == 1, "status", r)

# the root command: it sets delivery, ingests and withdraws through the service
cli = lambda *a: subprocess.run(["bash", os.path.join(here, "../sbin/cascade-library"), *a], env=env, capture_output=True, text=True)
p = cli("delivery", "SRC-0001", "owner", "none", "the publisher's terms")
check(p.returncode == 0 and call("/read", {"source": "SRC-0001"})[0] == 403, "cascade-library delivery sets it", p.stdout + p.stderr)
p = cli("delivery", s2, "everyone", "none", "b"); check(p.returncode != 0, "and refuses a setting there is not")

c, r = call("/withdraw", {"source": "SRC-0001", "reason": "test"}, OWNER); c2, r2 = call("/read", {"source": "SRC-0001"}, OWNER); check(c == 200 and c2 == 404, "withdrawn text no longer readable")

# a source is outside literature: an identifier it has there, or a text held here
own = {"kind": "notes", "title": "Working notes PLANTED-OWN-NOTES", "authors": ["an investigator"], "access": {"provenance": "own notes", "license": "none"}}
notes = {"doi": "the gauge route is dead", "url": "https://github.com/WillWhittakerDHP/Cascade/blob/main/notes.md", "arxiv": "the-gauge-route-is-dead/1234567", "isbn": "978-0-521-80311-4", "mr": "the gauge route 1234567", "handle": "the/gauge"}
for ids_ in ({}, *({k: v} for k, v in notes.items()), {"arxiv": "1706.03762", "note": "PLANTED-OWN-NOTES"}):
    c, r = reg("source", dict(own, identifiers=ids_)); check(c == 400 and "identifiers" in r["error"], f"a source known nowhere outside is refused: {ids_}", r)
for ids_ in ({"arxiv": "1706.03762"}, {"arxiv": "math/0205241v2"}, {"doi": "https://doi.org/10.1007/BF01"}, {"isbn": "978-0-521-80311-3"}, {"isbn": "ISBN 0-19-853453-1"}, {"mr": "MR1234567"}, {"pmid": "PMID: 12345678"}, {"hdl": "hdl:2027/mdp.39015"}, {"hal": "hal-01234567v2"}, {"semanticscholar": "https://www.semanticscholar.org/paper/1"}, {"site": "https://example.org"},
             {"catalogue": "https://catalogue.example.org/record/123"}):
    c, r = reg("source", dict(own, title="Lecture notes", identifiers=ids_)); check(c == 200, f"lecture notes that are: {ids_}", r)
c, r = reg("source", own, part="owner", who=OWNER); bare_ = r.get("id"); check(c == 200, "the Owner may register one whose text is to be given", r)
sees = lambda: json.dumps([call("/query", {"view": "full", "limit": 500})[1], call("/search", {"query": "PLANTED-OWN-NOTES"})[1]["records"]])
check("PLANTED-OWN-NOTES" not in sees(), "one that is neither known outside nor held is not served")
check(call("/texts", {"ids": [bare_]})[1]["sources"] == {}, "nor compared with")
open(root + "/inbox/g.txt", "w").write("An old text."); call("/ingest", {"source": bare_, "filename": "g.txt"}, OWNER)
check("PLANTED-OWN-NOTES" in sees(), "and it is once its text is held")
# what an older record holds beyond its fields comes back by no route
mark = "PLANTED-LIBRARY-REMARK"
p = root + "/records/source/SRC-0001.json"; x = json.load(open(p)); x.update(notes=mark, bears_on=[mark], stance=mark); json.dump(x, open(p, "w"))
ask = [call("/query", {"view": v, "limit": 500})[1] for v in ("full", "brief")] + [call("/query", {"ids": ["SRC-0001"]})[1], call("/search", {"query": mark})[1]["records"]]
check(mark not in json.dumps(ask), "no route returns or finds it")
print(f"\n{P} passed, {F} failed")
svc.terminate(); sys.exit(1 if F else 0)
