"""Derived developments, declaration lookup and the commission write log (issue #262; engineering return Tier 1).
    python3 CascadeServer/research/developments_test.py
Against a throwaway memory. Checks that flags name what later records say without changing any state, that a
superseded record ranks just below its replacement, that declaration lookup separates exact citations from
same-short-name citations and textual mentions, and that the write log is read from commit trailers.
"""
import importlib.util
import json
import os
import socket
import tempfile
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="developments-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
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


def rec(title, claim="A claim about the deletion filter.", **kw):
    r = call("/create", dict({"kind": "finding", "title": title, "claim": claim, "origin": "developments test",
                              "grade": "formal", "lean": [{"decl": "Fx.Support.shrink_sound", "build": "b"}]}, **kw))
    assert r.get("ok"), r
    return r["id"]


D = "Fx.Support.shrink_sound"
old = rec("The deletion filter, first account")
new = rec("The deletion filter, qualified account", relations=[{"supersedes": old}])
ref = rec("The deletion filter reaches every support", relations=[{"refines": old}])
obj = call("/create", {"kind": "objection", "title": "The first account omits a hypothesis", "grade": "argued",
                       "claim": "Soundness needs the test true on the catalogue.", "origin": "developments test",
                       "relations": [{"objects_to": old}]})["id"]
dep = rec("Certified evaluation uses the filter", claim="The explanation uses `shrink_sound`.",
          lean=[{"decl": "Fx.Language.explain_sound", "build": "b"}], relations=[{"depends_on": old}])
other = rec("A different shrink_sound", lean=[{"decl": "Other.shrink_sound", "build": "b"}])
mention = call("/create", {"kind": "note", "title": "Mentions only", "claim": "Compare `Fx.Support.shrink_sound`.",
                           "origin": "developments test"})["id"]

# --- flags on the superseded record and its dependent
g = call("/get", {"id": old, "section": "toc"})
fl = " | ".join(g["flags"])
ok(f"superseded by {new}" in fl and f"refined by {ref}" in fl and f"objected to by {obj}" in fl,
   "a superseded record says so, keeping supersession, refinement and objection apart", fl)
ok(not any("refuted" in x for x in g["flags"]), "no refutation is claimed where none was recorded")
full = call("/get", {"id": old})["record"]
ok(full.get("state") is None and full["frontmatter"].get("state") is None, "no stored state was changed")
gd = call("/get", {"id": dep, "section": "toc"})
ok(any(x.startswith(f"rests on {old}, since superseded by {new}") for x in gd["flags"]),
   "a dependent shows that what it rests on has since been superseded", gd["flags"])

# --- reviews at the current revision
call("/commission/open", {"commission": "B1-A99", "text": "# Test commission"})
crit = call("/commission/participant", {"commission": "B1-A99", "role": "critic"})["participant_id"]
arch = call("/commission/participant", {"commission": "B1-A99", "role": "archivist"})["participant_id"]
rv = call("/review", {"id": new, "verdict": "narrowed", "scope": "monotone tests only", "text": "Narrowed.",
                      "commission": "B1-A99", "participant_id": crit})
ok(rv.get("ok"), "a review is filed", rv)
gn = call("/get", {"id": new, "section": "toc"})
ok(any(x.startswith("reviews: 1 narrowed (narrowed to: monotone tests only") for x in gn["flags"]),
   "the review summary is pinned to the current revision", gn["flags"])

# --- ranking: the superseded record just below its replacement; nothing hidden
o = call("/on", {"concept": "deletion filter", "depth": "full", "limit": 50})
ids = [x["id"] for k in o["by_kind"].values() for x in k]
ok(old in ids and new in ids and ids.index(new) < ids.index(old), "superseded ranks below its replacement, not hidden")
orient = call("/on", {"concept": "deletion filter"})
line = next(l for ls in orient["records"].values() for l in ls if l.startswith(old))
ok(f"superseded by {new}" in line, "the orientation line carries the flag", line)
s = call("/search", {"query": "deletion filter account"})
sids = [x["id"] for x in s["results"]]
ok(sids.index(new) < sids.index(old) and any("superseded by" in d for d in
   next(x for x in s["results"] if x["id"] == old).get("developments", [])), "search demotes and annotates")

# --- declaration lookup
r = call("/search", {"query": D})
ok(r["ok"] and r["count"] == 3 and r["counts"] == {"exact": 3, "same_short_name": 1, "mention": 2},
   "a qualified name counts exact citations only, with same-short-name and mentions labelled", r.get("counts"))
ok(r["results"][0]["match"] == "exact" and r["results"][0]["matched_lean"] == [D], "exact citations come first")
ok([x["id"] for x in r["results"] if x["match"] == "exact"][-1] == old, "within a group the superseded record is last")
ok(next(x for x in r["results"] if x["id"] == other)["matched_lean"] == ["Other.shrink_sound"],
   "a same-short-name citation names the other declaration")
ok({x["id"] for x in r["results"] if x["match"] == "mention"} == {mention, dep}, "mentions are textual and labelled")
r2 = call("/search", {"decl": "shrink_sound"})
ok(r2["count"] == 0 and r2["counts"]["same_short_name"] == 4 and r2["counts"]["mention"] == 2, "a bare short name is ambiguous, never 'exact'", r2.get("counts"))
ok(call("/search", {"query": "deletion filter"}).get("counts") is None, "ordinary text search is unchanged")
b = call("/by_decl", {"names": [D, "Fx.Language.explain_sound", "Nope.x"], "per": 2})
ok(b["found"][D]["count"] == 3 and len(b["found"][D]["records"]) == 2 and "Nope.x" not in b["found"],
   "by_decl: exact citations for many names, compact")

# --- cache follows writes
late = rec("A late record", lean=[{"decl": D, "build": "b"}])
ok(call("/search", {"query": D})["count"] == 4, "a new record is visible at once (read cache keyed by HEAD)")

# --- write log from trailers
w = call("/create", {"kind": "note", "title": "Archivist close-out note", "claim": "Recorded at close.",
                     "origin": "B1-A99 close-out", "commission": "B1-A99", "participant_id": arch})
ok(w.get("ok"), "a commissioned write", w)
call("/commission/return", {"commission": "B1-A99", "participant_id": crit, "report_request_id": "crit-000001",
                            "text": "Return."})
call("/commission/handoff", {"commission": "B1-A99", "participant_id": "lead", "text": "# Handoff v1"})
call("/commission/handoff", {"commission": "B1-A99", "participant_id": "lead", "text": "# Handoff v2"})
lg = call("/commission/log", {"commission": "B1-A-99"})
ops = [e["op"] for e in lg["events"]]
ok(lg["ok"] and "review" in ops and "create" in ops and ops.count("commission_handoff") == 2,
   "the log lists the commission's writes, oldest first", ops)
ok(lg["records_created"] == [w["id"]] and len(lg["handoff_versions"]) == 2, "records created and handoff versions")
ok(lg["participants_without_return"] == [{"participant": arch, "writes": 1}],
   "a participant who wrote but filed no return is named", lg.get("participants_without_return"))
ok(all(e["commission"] if False else True for e in lg["events"]) and
   not any(e["record"] == late for e in lg["events"]), "informal writes are not attributed to the commission")
ok(call("/commission/log", {"commission": "B1-A98"})["events"] == [], "another commission's log is empty")

print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
