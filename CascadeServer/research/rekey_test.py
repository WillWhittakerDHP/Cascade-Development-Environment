"""Card keys and the rekey migration (CE-09), on a throwaway memory with production's mechanisms switched on.

    python3 CascadeServer/research/rekey_test.py

A memory written with dated ids (relations of every kind, a carry-over, a conclusion with its independent review, a
deleted card that a dependent still names, references in text and inside URLs, a card created with a key before the
migration) is rekeyed through the service. Checked: the dry run is deterministic and writes nothing; applying needs
the head the dry run read; afterwards no dated id remains, the typed relation graph, every revision, the reviews
that count, settlements, exposure and retirement are as before under the map; history follows each card (creation,
revisions, changes, commission log, validate since); a former id reads its card and a write naming it is refused; a
pinned view from before reads as it was; a second run has nothing to do; creation, retry and retitling keep keys.
"""
import importlib.util, json, os, socket, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="rekey-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.1", "releases": {"1.0.1": {"source": "1.0.1"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"),
                  CASCADE_RESEARCH_ORGANIZATION="1")
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.init_repo(); m.ensure_skeleton()
srv = m.Server(m.SOCK, m.Handler)
threading.Thread(target=srv.serve_forever, daemon=True).start()
n = 0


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


passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:900]}]" if not cond else ""))


C, R, E = "B1-A80", "B1-A81", "CE-90"
for cid in (C, R, E):
    call("/commission/open", {"commission": cid, "text": "# Rekey fixture"})
critic = call("/commission/participant", {"commission": R, "role": "critic"})["participant_id"]
W, V, L = {"commission": C, "participant_id": "lead"}, {"commission": R, "participant_id": critic}, \
    {"commission": E, "participant_id": "lead"}
URL = "https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/" + "a" * 40


def dated(rid, kind, title, claim, **fm):
    """A card written before the migration: a dated id, committed by the service as a create under C."""
    p = m.REPO / m.RECS / f"{rid}.md"
    p.write_text(m.render({"id": rid, "kind": kind, **({"grade": "argued"} if kind in m.GRADED else {}),
                           "version": "1.0.1", **({"state": "open"} if kind in m.STATEFUL else {}), **fm},
                          f"# {title}\n\n{claim}"))
    res = m.commit([p], "create", rid, title, None, "test", bound={"commission": C, "participant_id": "lead"})
    assert res.get("committed"), res
    return rid


A = dated("2026-12-01-base-account", "finding", "Base account", "The base claim.", grade="formal",
          lean=[{"decl": "Cascade.base", "build": "1.0.1+lean4.36.0"}])
B = dated("2026-12-02-dependent", "finding", "Dependent",
          f"Rests on {A} (see `{A}` and [{A}](../records/{A}.md)); the source is {URL}/RESEARCH/records/{A}.md.",
          relations=[{"depends_on": A, "note": f"needs {A}"}])
B2 = dated("2026-12-02-dependent-2", "note", "A name that extends another", f"Not {B} but {B}-draft, a name nobody gave.",
           relations=[{"relates": B}])
Q = dated("2026-12-03-concluded", "hypothesis", "The base holds", "A claim made on 2026-12-01 about the base.",
          grade="formal", lean=[{"decl": "Cascade.holds", "build": "1.0.1+lean4.36.0"}])
G = dated("2026-12-04-gone", "note", "Soon deleted", "Deleted below.")
H = dated("2026-12-04-holder", "hypothesis", "Holder", f"Rests on {G}, which will be deleted.",
          relations=[{"depends_on": G}])
OLD = dated("2026-12-05-old-account", "finding", "Old account", "Earlier wording.")
NEW = dated("2026-12-06-new-account", "finding", "New account", "Better wording.",
            relations=[{"carries": OLD, "part": "all", "preserves": "as_stated", "complete": True},
                       {"supports": A}])
r = call("/review", dict(V, id=A, verdict="stands", text="Independent check."))
r = r if not r.get("ok") else call("/review", dict(V, id=Q, verdict="stands", text="Independent check."))
ok(r.get("ok"), "a review of a dated card", r)
r = call("/settle", dict(W, id=Q, state="settled", settled_by=A, reason="answered", conclusion=True,
                        claim_type="formal", scope="as stated"))
ok(r.get("ok"), "a conclusion settled by a dated card, with its independent review", r)
r = call("/maintain", dict(W, id=G, delete="redundant fixture", reason="fixture"))
ok(r.get("ok") and G in m.deleted(), "a dated card deleted; its dependent still names it", r)
K = call("/create", dict(W, kind="note", title="Made with a key", claim=f"Before the migration it cites {B}.",
                         relations=[{"relates": NEW}]))
ok(K.get("ok") and m.KEY_RE.match(K["id"]) and K["name"] == f"{K['id']} — Made with a key",
   "a card created before the migration already gets a key", K)
K = K["id"]
r = call("/validate", {})
ok(r["valid"], "the mixed memory is valid before the migration", r)

before_recs = m.load_all()[0]
before = {rid: m.revision_of(x["fm"], x["body"]) for rid, x in before_recs.items()}
before_get = {rid: call("/get", {"id": rid})["record"] for rid in before_recs}
assert before_get[A]["reviews"] and before_get[Q]["reviews"]
before_exposed = {rid: m.exposure(rid, m.load_read()) for rid in before_recs}
pre_head = m.head()

# ------------------------------------------------------------------ dry run
d1 = call("/rekey", dict(L, include_map=True))
d2 = call("/rekey", dict(L, include_map=True))
ok(d1.get("ok") and d1["dry_run"] and m.head() == pre_head and not m.git("status", "--porcelain").stdout,
   "the dry run writes nothing", d1)
D = d1
km = D["key_map"]["map"]
ok(km == d2["key_map"]["map"] and len(km) == 7 and len(set(km.values())) == 7
   and all(m.KEY_RE.match(k) for k in km.values()), "the map is one-to-one, keys only, and the same on a second run", D)
ok(not D["exceptions"] and D["counts"]["renamed"] == 7 and D["counts"]["review_folders"] == 2, "no exceptions", D)
ok(D["unresolved_dated_references"] == {f"{B}-draft": [km[B2]]}, "a dated-looking name that is no card is reported", D)
ok(D["counts"]["references_in_urls_kept"] >= 1 and D["references_to_deleted_cards_kept"] == {G: [km[H]]},
   "references inside URLs and to the deleted card are kept and reported", D)
ok(D["sample"][0]["name"] == f"{km[A]} — Base account", "the sample shows former id → key — title", D["sample"])
r = call("/rekey", dict(L, dry_run=False, expected_head="0" * 40))
ok(not r.get("ok") and "dry run" in r["error"] and m.head() == pre_head, "applying needs the head the dry run read", r)
r = call("/rekey", dict(W | {"participant_id": critic, "commission": R}, dry_run=False, expected_head=pre_head))
ok(not r.get("ok") and "lead or the Owner" in r["error"], "only a lead or the Owner rekeys", r)

# ------------------------------------------------------------------ apply
rq = "rekey-apply-0001"
r = call("/rekey", dict(L, dry_run=False, expected_head=D["head"], request_id=rq))
ok(r.get("ok") and r["committed"], "the migration applies in one commit", r)
post = m.head()
ok(m.git("rev-parse", "HEAD^").stdout.strip() == pre_head, "one commit on top of the dry run's head")
recs = m.load_all()[0]
ok(sorted(recs) == sorted(km.get(x, x) for x in before_recs) and not any(m.DATED_ID_RE.match(x) for x in recs),
   "every card has a key; no dated id remains", sorted(recs))
v = call("/validate", {"since": pre_head})
ok(v["valid"] and not v["changed_outside_rules"], "valid, and nothing changed outside the rules", v)
ok(len([x for x in v["changed_by_service"] if "renamed to its key" in x["change"]]) == 7,
   "validate since reads the rekey as seven address changes", v["changed_by_service"])
F = lambda x: km.get(x, x)  # noqa: E731
ok(all(m.revision_of(recs[F(x)]["fm"], recs[F(x)]["body"]) == before[x] for x in before_recs),
   "every revision digest is unchanged")
ok(m._graph(before_recs, F) == m._graph(recs), "the typed relation graph is the same under the map")
b = recs[km[B]]
ok(f"Rests on {km[A]} (see `{km[A]}` and [{km[A]}](../records/{km[A]}.md))" in b["body"]
   and f"{URL}/RESEARCH/records/{A}.md" in b["body"] and b["fm"]["relations"][0] == {"depends_on": km[A], "note": f"needs {km[A]}"},
   "exact references rewritten; a URL's path left alone", b)
ok(f"Not {km[B]} but {B}-draft, a name nobody gave." in recs[km[B2]]["body"],
   "references are whole tokens: a longer name is never rewritten by its prefix", recs[km[B2]]["body"])
ok("made on 2026-12-01 about" in recs[km[Q]]["body"], "a genuine date is untouched")
ok(recs[km[H]]["fm"]["relations"] == [{"depends_on": G}], "a dependence on a deleted card keeps the deleted card's id")
ok(recs[km[Q]]["fm"]["settled_by"] == km[A] and recs[km[Q]]["fm"]["resolution"]["as"] == "conclusion",
   "the conclusion stands, settled by the key")
after_get = {rid: call("/get", {"id": F(rid)})["record"] for rid in before_recs}
ok(all([x["review_id"] for x in after_get[x0].get("reviews", [])] == [y["review_id"] for y in before_get[x0].get("reviews", [])]
       and after_get[x0]["revision"] == before_get[x0]["revision"] for x0 in before_recs),
   "every card keeps its reviews at the same revision")
ok(call("/grounds", {"id": km[H]})["exposed"] is not None and
   {F(k): bool(v) for k, v in before_exposed.items()} == {k: bool(m.exposure(k, m.load_read())) for k in recs},
   "exposure is unchanged (the holder of a deleted dependency stays exposed, nothing else becomes exposed)")
ok(m.retired(km[OLD], m.load_read()) and not m.retired(km[NEW], m.load_read()), "retirement follows the carry-over")
ok(not (m.REPO / m.REVIEWS / A).exists() and (m.REPO / m.REVIEWS / km[A]).is_dir(), "the review folder moved")
ok(G in m.deleted() and not any(x in m.deleted() for x in km), "the deleted card stays deleted; no rekeyed card reads as deleted")
keys = json.loads((m.REPO / m.KEYS_FILE).read_text())
ok(keys["keys"] == km and keys["migrations"][0]["before"] == pre_head, "the key map is kept in the memory", keys)

# ------------------------------------------------------------------ history follows the card
cr = m.creations()
ok(all(cr[km[x]]["commission"] == C for x in km) and cr[K]["commission"] == C,
   "creation attribution follows the rename (the rekey created nothing)", {k: cr.get(km[k]) for k in km})
ok(all(m.creator_commission(km[x]) == C for x in km), "creator commission through the former path")
srch = call("/search", {"query": "Base account", "origin_commission": C})["results"]
ok(any(x["id"] == km[A] for x in srch), "origin_commission search still finds rekeyed cards", srch)
revs = call("/get", {"id": km[A], "section": "revisions"})["revisions"]
ok(revs[-1]["current"] and revs[-1]["reviews"], "revisions read across the rename keep their reviews", revs)
ch = call("/changes", {"focus": km[B]})
evs = [e["event"] for e in ch["events"]]
ok(evs[:2] == ["created", "relation added"] and "renamed" in evs and "deleted" not in evs,
   "changes: created once, renamed (an address change), never deleted and recreated", ch["events"])
ok(ch["events"][0]["record"] == km[B] and ch["events"][0]["commission"] == C, "early events read in today's names")
log = call("/commission/log", {"commission": C})
ok(km[A] in log["records_created"] and A not in log["records_created"] and log["former_ids"][A] == km[A],
   "an old commission's log names its cards by key, with their former ids", log.get("former_ids"))
elog = call("/commission/log", {"commission": E})
ok(not elog["records_created"] and all("records_added" not in e for e in elog["events"]),
   "the rekey commission's log claims no card as created", elog)
out = call("/view", {"name": "outrun"})
ok(out.get("ok") and m._last_revised(km[A], m.load_read(), "HEAD")["commit"] != post,
   "the rekey commit is not a card's last revision", m._last_revised(km[A], m.load_read(), "HEAD"))
g = call("/get", {"id": A})
ok(g.get("ok") and g["record"]["id"] == km[A] and g["resolved_from"]["former_id"] == A
   and g["record"]["former_ids"] == [A], "a former id reads its card and says so", g)
w = call("/relate", dict(W, id=A, relation="relates", target=km[B]))
ok(not w.get("ok") and km[A] in w["error"] and "former name" in w["error"], "a write naming a former id is refused with the key", w)
w = call("/relate", dict(W, id=K, relation="relates", target=A))
ok(not w.get("ok"), "a relation to a former id is refused", w)
pinned = call("/between", {"a": A, "b": B, "at": pre_head})
ok(pinned.get("ok") and A in pinned["cards"] and pinned["cards"][A]["current_key"] == km[A],
   "a pinned view from before reads the history it identifies, with today's keys beside", pinned)

# a failed apply leaves the checkout clean, even after commit() has staged everything
h0 = m.head()
m.git("checkout", "-q", "-b", "scratch-rollback", h0)
m.git("reset", "-q", "--hard", pre_head)
m._KEYS.clear(); m._READ.clear(); m._CREATED.clear()
real_git = m.git
def failing_git(*a, **k):
    if a[:1] == ("-c",) and "commit" in a:
        raise m.Bad("injected commit failure")
    return real_git(*a, **k)
m.git = failing_git
failure = ""
try:
    dd = m.rekey(dict(L, principal="test", request_id="rekey-fail-0001"))
    m.rekey(dict(L, principal="test", request_id="rekey-fail-0002", dry_run=False, expected_head=dd["head"]))
except m.Bad as e:
    failure = str(e)
m.git = real_git
ok("injected commit failure" in failure, "the injected failure struck at the commit", failure)
ok(m.head() == pre_head and not m.git("status", "--porcelain").stdout, "a failed apply leaves the checkout clean")
m.git("checkout", "-q", m.BRANCH)
m.git("branch", "-q", "-D", "scratch-rollback")
m.git("reset", "-q", "--hard", h0)
m._KEYS.clear(); m._READ.clear(); m._CREATED.clear(); m._AT.clear()
ok(m.head() == h0 and m.key_map() == km, "back to the migrated memory")

# ------------------------------------------------------------------ retry, idempotence, second run
r = call("/rekey", dict(L, dry_run=False, expected_head=D["head"], request_id=rq))
ok(r.get("ok") and r.get("replayed") and m.head() == post, "the same apply request replays", r)
r = call("/rekey", dict(L))
ok(r["nothing_to_do"] and r["counts"]["renamed"] == 0, "a second migration has nothing to do", r)
r = call("/rekey", dict(L, dry_run=False, expected_head=post))
ok(r.get("ok") and r["nothing_to_do"] and m.head() == post, "and applying it writes nothing", r)

# ------------------------------------------------------------------ creation, retry, retitle after the migration
c1 = call("/create", dict(W, kind="finding", title="After the migration", claim=f"Depends on {km[A]}.",
                          relations=[{"depends_on": km[A]}], request_id="post-create-0001"))
c2 = call("/create", dict(W, kind="finding", title="After the migration", claim=f"Depends on {km[A]}.",
                          relations=[{"depends_on": km[A]}], request_id="post-create-0001"))
ok(c1.get("ok") and c2["replayed"] and c1["id"] == c2["id"]
   and m.KEY_RE.match(c1["id"]) and c1["id"] not in km.values(), "creation and its retry: one key", c1)
cid = c1["id"]
rv = call("/revise", dict(W, id=cid, title="Retitled after the migration", reason="a better title", substantive=False))
gg = call("/get", {"id": cid})["record"]
ok(rv.get("ok") and gg["id"] == cid and gg["name"] == f"{cid} — Retitled after the migration",
   "a retitle keeps the key; the name follows the title", gg)
ok(call("/create", dict(W, kind="note", title="x", claim="y", date="2026-12-09")).get("error", "").startswith(
    "the service issues"), "a creation naming a date is refused")
reg = (m.REPO / m.VIEWS / "register.md").read_text()
ok(f"[{km[A]} — Base account](../records/{km[A]}.md)" in reg, "views name cards as key — title")
ok(call("/validate", {})["valid"], "valid at the end")
dropped = m.REPO / m.RECS / f"{km[A]}.md"
fm, body = m.parse(dropped.read_text())
dropped.with_name(f"{A}.md").write_text(m.render(dict(fm, id=A), body)); dropped.unlink()
ok(any("dated ids were replaced" in e for e in m.validate_all()), "after the migration a dated id is invalid")
m.git("checkout", "-q", "--", m.RECS); m.git("clean", "-q", "-fd", "--", m.RECS)

srv.shutdown()
print(f"{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
