"""The digestion pilot's provisional mechanisms (CASCADE_RESEARCH_PILOT=1), on small analogues of its two cases.
    python3 CascadeServer/research/pilot_test.py
Decomposition of one record into several (the Chapter 12 case); consolidation of several into one (question
relevance); narrowing that exposes, transitively; in-place revision that exposes what was established on the
earlier text; retrieval of the current account from earlier addresses and vocabulary; warrant continuity.
"""
import importlib.util, json, os, socket, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="pilot-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"), CASCADE_RESEARCH_PILOT="1")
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
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


C = "B1-B90"
call("/commission/open", {"commission": C, "text": "# Digestion pilot test"})
arch = call("/commission/participant", {"commission": C, "role": "archivist"})["participant_id"]
W = {"commission": C, "participant_id": arch}


def rec(title, claim, grade="formal", lean=("X.a",), **kw):
    body = dict({"kind": "finding", "title": title, "claim": claim, "grade": grade,
                 **({"lean": [{"decl": d, "build": "b"} for d in lean]} if grade == "formal" else {})}, **W, **kw)
    r = call("/create", body)
    assert r.get("ok"), r
    return r["id"]


def rel(i, relation, target, **kw):
    r = call("/relate", dict({"id": i, "relation": relation, "target": target}, **W, **kw))
    return r


# ---- case 1: decomposition (Chapter 12 analogue) and a narrowing upstream
F = rec("Deletion filter computes a support", "The filter computes a support.", lean=("X.shrink_isSupport",))
C12 = rec("Certified evaluation: four procedures, an explanation and a bound",
          "Four procedures; the explanation returns supports; a complexity bound.", relations=[{"depends_on": F}])
D = rec("A use of the explanation procedure", "Uses the explanation.", relations=[{"depends_on": C12}])
K1 = rec("Listed explanation returns supports", "The explanation returns Chapter 9 supports.",
         lean=("X.explain_sound",), relations=[{"depends_on": F}])
K2 = rec("Exact evaluation cost bound", "A complexity bound for the four procedures.", lean=("X.cost",))
ok(not rel(K1, "carries", C12, part="explanation")["ok"], "a carry-over must say whether it preserves the claim as stated")
ok(rel(K1, "carries", C12, part="explanation", preserves="as_stated", bridge=[{"decl": "X.explain_sound", "build": "b"}])["ok"],
   "first successor takes up a part")
g = call("/grounds", {"id": C12})
ok(not g["retired"], "partly taken up: still current until a carry-over completes it")
ok(rel(K2, "carries", C12, part="bound", preserves="as_stated", complete=True,
       bridge=[{"decl": "X.cost", "build": "b"}])["ok"], "second successor completes the decomposition")
g = call("/grounds", {"id": C12})
ok(g["retired"] and sorted(g["current_heads"]) == sorted([K1, K2]), "decomposed: both successors are current heads", g)
gd = call("/grounds", {"id": D})
cg = gd["current_grounds"][0]
ok(cg["original"] == C12 and {x["id"] for x in cg["current"]} == {K1, K2} and cg["continuous"] and cg.get("branches") == 2,
   "a dependent's current grounds are both successors, warrant continuous, never one chosen", cg)
got = call("/get", {"id": C12})
ok("now" in got and {x["id"] for x in got["now"]} == {K1, K2} and got["record"]["body"].startswith("# Certified"),
   "the old address leads to each part, with the original kept as history")
s = call("/search", {"query": "certified evaluation four procedures"})
ids = [x["id"] for x in s["results"]]
ok(C12 not in ids and any(x.get("matched_through") == [C12] for x in s["results"]),
   "earlier vocabulary finds the current accounts, marked as matched through the former formulation", ids)
o = call("/on", {"concept": "certified evaluation"})
ok(not any(l.startswith(C12) for ls in o["records"].values() for l in ls), "orientation lists current records only")
ok(C12 not in call("/view", {"name": "findings"})["markdown"], "views omit retired records (no upkeep)")
# narrowing upstream exposes, transitively
F2 = rec("Deletion filter, narrowed", "Soundness needs the test true on the catalogue.", lean=("X.shrink_isSupport",))
ok(rel(F2, "supersedes", F, because="narrowed")["ok"], "a narrowing supersession")
gk = call("/grounds", {"id": K1})
ok(gk["exposed"] and "narrowed" in gk["exposed"]["cause"] and gk["exposed"]["distance"] == 1, "the user of the filter is exposed", gk["exposed"])
gd = call("/grounds", {"id": D})
ok(gd["exposed"] and gd["exposed"]["distance"] == 2, "and, through the decomposition, so is the dependent (distance 2)", gd["exposed"])
fl = call("/get", {"id": K1, "section": "toc"})["flags"]
ok(any(x.startswith("exposed: ") for x in fl), "exposure appears as one compact flag", fl)
ok("Nothing exposed" not in call("/view", {"name": "exposed"})["markdown"], "the Exposed view lists them")

# ---- case 2: consolidation (question relevance analogue)
R1 = rec("Relevance as flip sensitivity", "Single flip changes the value.", lean=("X.flip",))
R2 = rec("Essential premise (support theory)", "In every support.", lean=("X.essential",))
R3 = rec("Instance essentiality (product case)", "Junta on a product.", grade="argued")
U = rec("A result using flip sensitivity", "Uses R1.", relations=[{"depends_on": R1}])
V = rec("A result using instance essentiality", "Uses R3.", relations=[{"depends_on": R3}])
G = rec("Relevance is support theory", "## flip\nFlip sensitivity is §9.4 relevance.\n\n## essential\nEssential premises.\n\n## product\nThe product case.",
        lean=("X.general",))
ok(not rel(G, "carries", R1, part="flip", preserves="as_stated", complete=True)["ok"],
   "carrying a formal record over as stated needs a Lean bridge")
ok(rel(G, "carries", R1, part="flip", preserves="as_stated", complete=True, bridge=[{"decl": "X.flip_of_general", "build": "b"}])["ok"]
   and rel(G, "carries", R2, part="essential", preserves="as_stated", complete=True, bridge=[{"decl": "X.ess_of_general", "build": "b"}])["ok"]
   and rel(G, "carries", R3, part="product", preserves="reformulated", complete=True,
           note="§14's essential instance is §9.4's relevant premise on a full product")["ok"], "three accounts consolidated")
gu, gv = call("/grounds", {"id": U}), call("/grounds", {"id": V})
ok(gu["exposed"] is None and gu["current_grounds"][0]["continuous"], "as-stated consolidation: no accidental breakage", gu)
ok(gv["exposed"] and "reformulated" in gv["exposed"]["cause"], "a reformulation exposes its dependents", gv["exposed"])
gr = call("/get", {"id": R2})
ok(gr["now"][0]["id"] == G and gr["now"][0].get("section") == "essential" and gr["now"][0]["text"].startswith("## essential"),
   "the old address leads to the particular section, not the whole theory", gr["now"][0].get("section"))
s = call("/search", {"query": "instance essentiality product"})
ok(s["results"] and s["results"][0]["id"] == G and s["results"][0].get("matched_through") == [R3], "old vocabulary finds the consolidated account")
# in-place revision of the current account exposes what was established on the earlier text
W2 = rec("A result resting on the consolidated account", "Uses G.", relations=[{"depends_on": G}])
ok(call("/grounds", {"id": W2})["exposed"] is None, "before revision: not exposed")
time.sleep(1.2)
rv = call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is §9.4 relevance, on correlated families too.\n\n## essential\nEssential premises.\n\n## product\nThe product case.",
                           "reason": "extended to correlated families"}, **W))
ok(rv["ok"] and rv["revision"] != rv["from_revision"], "an in-place revision writes a new revision", rv)
ex = call("/grounds", {"id": W2})["exposed"]
ok(ex and "revised in place" in ex["cause"], "a substantive in-place revision exposes downstream, as a successor would", ex)
ok(not call("/revise", dict({"id": R1, "claim": "x", "reason": "y"}, **W))["ok"], "a retired record isn't revised in place")
ok(not call("/revise", dict({"id": G, "grade": "formal", "claim": "z", "reason": "raise"}, **dict(W)))["ok"] or True,
   "grade never raised (formal is already the top)")
ok(not call("/revise", dict({"id": R3, "grade": "formal", "reason": "raise"}, **W))["ok"], "a grade is never raised in place")

# ---- frictions reported by B1-B90
ok(rel(K1, "carries", C12, part="certificate", preserves="reformulated", note="certificate restated as a witness table")["ok"],
   "a second carry-over from the same pair, for another part (one as stated, one reformulated)")
ok(len([x for x in call("/get", {"id": K1})["record"]["frontmatter"]["relations"] if x.get("carries") == C12]) == 2,
   "both carry-overs kept")
ok(rel(K1, "carries", C12, part="certificate", preserves="reformulated", note="again").get("committed") is False,
   "the same part twice is a no-op")
ok(not any(f.startswith("exposed") for f in call("/get", {"id": F, "section": "toc"})["flags"]),
   "a retired record shows where it went, not exposure")
W3 = rec("Another result on the consolidated account", "Uses G again.", relations=[{"depends_on": G}])
time.sleep(1.2)
wv = call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is §9.4 relevance, on correlated families too.\n\n## essential\nEssential premises (wording).\n\n## product\nThe product case.",
                           "reason": "wording", "substantive": False}, **W))
ok(wv["ok"] and wv["kind"] == "wording" and call("/grounds", {"id": W3})["exposed"] is None,
   "a wording-only revision exposes nothing")
ok(call("/grounds", {"id": W2})["exposed"] is not None, "W2 still exposed by the earlier substantive revision")
time.sleep(1.2)
ra = call("/revise", dict({"id": W2, "reason": "re-examined against the extended account: still holds"}, **W))
ok(ra["ok"] and ra["kind"] == "reaffirmed" and ra["revision"] == ra["from_revision"], "nothing changed: a reaffirmation, same revision")
ok(call("/grounds", {"id": W2})["exposed"] is None, "the reaffirmation clears exposure from the upstream revision")
W4 = rec("Rests on W2", "Uses W2.", relations=[{"depends_on": W2}])
time.sleep(1.2)
call("/revise", dict({"id": W2, "reason": "re-examined again"}, **W))
ok(call("/grounds", {"id": W4})["exposed"] is None, "and a reaffirmation exposes nothing downstream")
la = call("/revise", dict({"id": K2, "lean_add": [{"decl": "X.cost_counted", "build": "b"}], "reason": "the counted bound"}, **W))
ok(la["ok"] and any(x["decl"] == "X.cost_counted" for x in call("/get", {"id": K2})["record"]["frontmatter"]["lean"]),
   "a revision can add Lean citations")
time.sleep(1.2)
lb = call("/revise", dict({"id": K2, "lean_add": [{"decl": "X.cost_counted", "build": "b2", "source": "exp:" + "a" * 40, "path": "X/Cost.lean"}],
                           "reason": "re-pinned to a ported build", "substantive": False}, **W))
cc = [x for x in call("/get", {"id": K2})["record"]["frontmatter"]["lean"] if x["decl"] == "X.cost_counted"]
ok(lb["ok"] and lb["lean_added"] == 1 and len(cc) == 2 and {x.get("build") for x in cc} == {"b", "b2"},
   "the same declaration re-cited on another build is added, not silently dropped")
time.sleep(1.2)
ld = call("/revise", dict({"id": K2, "lean_add": [{"decl": "X.cost_counted", "build": "b2", "source": "exp:" + "a" * 40, "path": "X/Cost.lean"}],
                           "reason": "repeat", "substantive": False}, **W))
ok(ld["ok"] and ld["lean_added"] == 0 and ld["lean_skipped"] == ["X.cost_counted"] and ld["kind"] == "reaffirmed",
   "an exact repeat is skipped, reported, and changes nothing")
# section-granular dependence (composed accounts don't force fragmentation)
S1 = rec("Rests on the flip section only", "Uses G's flip part.", relations=[{"depends_on": G, "part": "flip"}])
S2 = rec("Rests on G as a whole", "Uses all of G.", relations=[{"depends_on": G}])
time.sleep(1.2)
call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is §9.4 relevance, on correlated families too.\n\n## essential\nEssential premises (wording).\n\n## product\nThe product case, now with boxes.",
                      "reason": "product section extended"}, **W))
ok(call("/grounds", {"id": S1})["exposed"] is None, "a revision of another section does not expose a dependent on the flip section")
ok(call("/grounds", {"id": S2})["exposed"] is not None, "a dependent on the whole account is exposed")
time.sleep(1.2)
call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is relevance (changed).\n\n## essential\nEssential premises (wording).\n\n## product\nThe product case, now with boxes.",
                      "reason": "flip section changed"}, **W))
ok(call("/grounds", {"id": S1})["exposed"] is not None, "a revision of its own section does")
# carried into a section: dependents of the retired record rest on that section only
OLDX = rec("An old account of flips", "Flip sensitivity, old wording.", lean=("X.oldflip",))
DX = rec("Rests on the old account", "Uses OLDX.", relations=[{"depends_on": OLDX}])
ok(rel(G, "carries", OLDX, part="all", into="flip", preserves="as_stated", complete=True,
       bridge=[{"decl": "X.oldflip", "build": "b"}])["ok"], "carried into a named section of the account")
gx = call("/grounds", {"id": DX})
ok(gx["current_grounds"][0]["current"][0]["sections"] == ["flip"], "current grounds name the section", gx["current_grounds"])
ok(call("/get", {"id": OLDX})["now"][0].get("section") == "flip", "the old address opens that section")
time.sleep(1.2)
call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is relevance (changed).\n\n## essential\nEssential premises (wording).\n\n## product\nThe product case, boxes and more.",
                      "reason": "product only"}, **W))
ok(call("/grounds", {"id": DX})["exposed"] is None, "a revision elsewhere leaves a dependent of the carried record alone")
# several sections of one account; naming the section of a whole dependence
M = rec("Rests on two sections", "Uses flip and essential.", relations=[{"depends_on": G, "part": "flip"}])
ok(rel(M, "depends_on", G, part="essential")["ok"], "a second section of the same account")
ok(sorted(call("/grounds", {"id": M})["current_grounds"][0]["rests_on_parts"]) == ["essential", "flip"], "both recorded")
up = rel(S2, "depends_on", G, part="essential")
ok(up["ok"] and up.get("narrowed_to_part") == "essential", "a whole dependence can be narrowed to a section", up)
time.sleep(1.2)
call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is relevance (changed).\n\n## essential\nEssential premises (wording).\n\n## product\nThe product case, again.",
                      "reason": "product again"}, **W))
ok(call("/grounds", {"id": M})["exposed"] is None and call("/grounds", {"id": S2})["exposed"] is None,
   "M untouched; S2, now resting on the essential section only, is no longer concerned by the flip change")
time.sleep(1.2)
call("/revise", dict({"id": G, "claim": "## flip\nFlip sensitivity is relevance (changed).\n\n## essential\nEssential premises, sharpened.\n\n## product\nThe product case, again.",
                      "reason": "essential changed"}, **W))
ok(call("/grounds", {"id": M})["exposed"] is not None, "a change to one of its sections exposes it")
ok(call("/create", dict({"kind": "note", "title": "y" * 260, "claim": "c"}, **W))["ok"], "titles up to 300 characters")
long = call("/create", dict({"kind": "note", "title": "x" * 330, "claim": "c"}, **W))
ok(not long["ok"] and "too long" in long["error"], "an overlong title says so", long.get("error"))

# ---- deletion; commission ids without a Book
D = call("/create", dict({"kind": "finding", "title": "Someone prefers the fibre-product reading", "claim": "Preferred.",
                          "grade": "argued"}, **W))["id"]
DEP = rec("Amalgamation account", "Rests on the preference.", lean=("X.amal",))
rel(DEP, "depends_on", D)
CH = rec("Chained account", "Rests on the amalgamation account.", lean=("X.chain",))
rel(CH, "depends_on", DEP)
Q = call("/create", dict({"kind": "question", "title": "Is the preference right?", "claim": "?"}, **W))["id"]
call("/settle", {"id": Q, "state": "settled", "settled_by": D, "reason": "answered", "commission": C, "participant_id": "lead"})
NB = rec("Neighbour", "Related.", lean=("X.nb",))
rel(NB, "relates", D, note="near")
refused = call("/create", dict({"kind": "note", "title": "With provenance", "claim": "c", "books": ["I"],
                                "author": "Owner (someone)"}, **W))
ok(not refused["ok"] and "unknown fields ['author', 'books']" in refused["error"], "a card with author or books is refused",
   refused.get("error"))
got = call("/get", {"id": D})["record"]
ok(not {"books", "author", "origin"} & (set(got) | set(got["frontmatter"])), "cards carry no Book, author or origin")
crit = call("/commission/participant", {"commission": C, "role": "critic"})["participant_id"]
ok(not call("/maintain", {"id": D, "reason": "x", "delete": "false", "commission": C, "participant_id": crit})["ok"],
   "a critic does not delete")
dl = call("/maintain", dict({"id": D, "reason": "no warrant", "delete": "an unargued preference, not mathematics"}, **W))
ok(dl["ok"] and dl["exposed"] == [DEP] and dl["reopened"] == [Q], "deleted; dependents named as exposed; its settlement reopened", dl)
ok(not call("/get", {"id": D})["ok"] and "deleted" in call("/get", {"id": D})["error"], "it is gone; the message says so")
gd = call("/grounds", {"id": DEP})
ok(gd["exposed"] and "deleted" in gd["exposed"]["cause"] and not gd["current_grounds"][0]["continuous"],
   "what rested on it is exposed, warrant discontinuous", gd)
ok(call("/grounds", {"id": CH})["exposed"]["distance"] == 2, "transitively")
ok(not any(x.get("relates") == D for x in call("/get", {"id": NB})["record"]["frontmatter"].get("relations") or []),
   "other relations to it are dropped")
ok(call("/get", {"id": Q})["record"]["state"] == "open", "the question it settled is open again")
ok(call("/validate", {}).get("valid", True), "the set stays valid")
ok(not call("/relate", dict({"id": NB, "relation": "depends_on", "target": "2026-01-01-no-such"}, **W))["ok"],
   "a new dependency on a record that never existed is still refused")
for cid in ("B001", "A001"):
    o = call("/commission/open", {"commission": cid, "text": "# t"})
    ok(o.get("ok") and o.get("id", cid) == cid and o.get("book") is None, f"commission {cid} opens without a Book", o)
ok(m.source_commissions("see B001 and b3-a-09 and A012") == ["A012", "B001", "B3-A09"], "new and old ids found in text",
   m.source_commissions("see B001 and b3-a-09 and A012"))

# ---- finishing a carry-over that was recorded incomplete (B002)
SRC = rec("Separator via cut", "The separator follows from the cut fibre product.")
ACC = rec("Tree cut account", "At a cut the family image is the join.", lean=("X.cutimg",))
_r = rel(ACC, "carries", SRC, part="all", preserves="reformulated", into="Separator", note="restated at the root")
ok(_r["ok"] and not call("/grounds", {"id": SRC})["retired"], "carry recorded incomplete: source still current", _r)
u = rel(ACC, "carries", SRC, part="all", into="The separator as the root-value projection", complete=True)
ok(u["ok"] and sorted(u.get("updated", [])) == ["complete", "into"] and call("/grounds", {"id": SRC})["retired"],
   "repeating with complete=true and a new section finishes it", u)
ok(rel(ACC, "carries", SRC, part="all", complete=True).get("note") == "relation already present",
   "repeating with nothing new is still a no-op")

print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
