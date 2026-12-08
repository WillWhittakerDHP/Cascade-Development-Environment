#!/usr/bin/env python3
"""Self-test for the CascadeResearch service: runs it against a throwaway root and a local bare 'GitHub' remote.

    python3 CascadeServer/research/selftest.py          (needs git and PyYAML; touches nothing outside a temp dir)
"""
import importlib.util, json, os, socket, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="cr-selftest-"))
passed = failed = 0


def sh(*a, cwd=None):
    return subprocess.run(a, cwd=cwd, check=True, capture_output=True, text=True).stdout


def ok(cond, what, extra=""):
    global passed, failed
    if cond:
        passed += 1; print("PASS", what)
    else:
        failed += 1; print("FAIL", what, extra)


# A stand-in for the private mathematics repository: main holds some mathematics.
remote = T / "Cascade.git"
sh("git", "init", "-q", "--bare", "-b", "main", str(remote))
seed = T / "seed"
sh("git", "clone", "-q", str(remote), str(seed))
(seed / "Cascade").mkdir(); (seed / "Cascade/Basic.lean").write_text("theorem t : True := trivial\n")
sh("git", "-c", "user.name=t", "-c", "user.email=t@t", "add", "-A", cwd=seed)
sh("git", "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "math", cwd=seed)
sh("git", "push", "-q", "origin", "HEAD:main", cwd=seed)
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": ["1.0.0"]}}))


def load(root, remote_url):
    os.environ.update(CASCADE_RESEARCH_ROOT=str(root), CASCADE_RESEARCH_SOCKET=str(root / "s.sock"),
                      CASCADE_RESEARCH_REMOTE=remote_url, CASCADE_VERSIONS_JSON=str(vj),
                      CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
    spec = importlib.util.spec_from_file_location(f"svc{id(root)}", HERE / "cascade_research_service.py")
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return m


def serve(m):
    m.init_repo(); m.ensure_skeleton()
    srv = m.Server(m.SOCK, m.Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv


def call(m, path, body=None, method="POST"):
    s = socket.socket(socket.AF_UNIX); s.connect(m.SOCK)
    raw = json.dumps(body or {}).encode()
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    h, _, p = d.partition(b"\r\n\r\n")
    return int(h.split()[1]), json.loads(p)


n = 0


def rid():
    global n
    n += 1
    return f"req-selftest-{n:04d}"


# ------------------------------------------------------------------ with a remote from the start
m = load(T / "a", str(remote))
srv = serve(m)
P = {"principal": "selftest"}
c, r = call(m, "/commission/open", {**P, "request_id": "req-selftest-open", "commission": "B9-A01", "text": "# Selftest"})
ok(c == 200, "a commission to write under (every write names one)", r)
P = {**P, "commission": "B9-A01", "participant_id": "lead"}
c, st = call(m, "/status", method="GET")
ok(c == 200 and st["valid"] and st["records"] == 0, "fresh memory is valid and empty", st)
ok((m.REPO / "Cascade/Basic.lean").exists(), "records live beside the mathematics (branched from main)")

c, h = call(m, "/create", {**P, "request_id": rid(), "kind": "hypothesis", "title": "Bearers carry independent degrees of freedom",
                            "claim": "Existence, identity, organization and state are independently attributed.",
                            "origin": "conversation 2026-12-03", "books": ["I", "III"], "concepts": ["Bearer", "attribution"]})
ok(c == 200 and h["grade"] == "remarked" and h["id"].endswith("bearers-carry-independent-degrees-of-freedom"),
   "create: hypothesis, grade defaults to remarked, id from date + title", h)
H = h["id"]
ok(h.get("push", {}).get("pushed") is True, "create pushes to research-memory", h.get("push"))

c, r = call(m, "/create", {**P, "request_id": rid(), "kind": "finding", "grade": "formal", "title": "x", "claim": "y",
                            "origin": "o"})
ok(c == 400 and "formal requires lean" in r["error"], "formal without Lean refused", r)
c, r = call(m, "/create", {**P, "request_id": rid(), "kind": "finding", "grade": "formal", "title": "x", "claim": "y",
                            "origin": "o", "lean": [{"decl": "Cascade.t", "build": "1.0.0+lean4.35.0"}], "bridge": "reading"})
ok(c == 400 and "bridge" in r["error"], "formal with a bridge refused (it is argued)", r)
c, r = call(m, "/create", {**P, "request_id": rid(), "kind": "question", "grade": "argued", "title": "x", "claim": "y", "origin": "o"})
ok(c == 400, "question carries no grade", r)
c, r = call(m, "/create", {**P, "request_id": rid(), "kind": "note", "title": "x", "claim": "y", "origin": "o",
                            "relations": [{"supports": "2099-01-01-nothing"}]})
ok(c == 400 and "no such record" in r["error"], "relation to a missing record refused", r)
ok(len(list((m.REPO / m.RECS).glob("*.md"))) == 1, "refused writes leave nothing behind")

c, f = call(m, "/create", {**P, "request_id": rid(), "kind": "finding", "grade": "argued", "title": "Placement transport preserves answers",
                            "claim": "Under organizational refinement, placement transport preserves certain answers.",
                            "origin": "B3-A08 return", "books": ["II"], "concepts": ["placement"],
                            "lean": [{"decl": "Cascade.Organization.placement_transport", "build": "1.0.0+lean4.35.0"}],
                            "bridge": "the Lean construction models placement as a relation on blobs",
                            "relations": [{"supports": H, "note": "for organization"}]})
ok(c == 200 and f["grade"] == "argued", "finding with Lean evidence and a bridge, graded argued", f)
F = f["id"]
c, q = call(m, "/create", {**P, "request_id": rid(), "kind": "question", "title": "Is state orthogonal to organization?",
                            "claim": "Can state vary independently of organization?", "origin": "B3-A01",
                            "books": ["III"], "concepts": ["state", "organization"], "relations": [{"motivates": H}]})
Q = q["id"]
c, o = call(m, "/create", {**P, "request_id": rid(), "kind": "opportunity", "title": "A richer mathematics of attribution",
                            "claim": "Independent degrees of freedom may yield a richer attribution mathematics in Book I.",
                            "origin": "ChatGPT review", "author": "ChatGPT", "books": ["I"], "concepts": ["attribution"],
                            "relations": [{"motivates": H}]})
ok(c == 200 and o.get("grade") is None, "opportunity carries no grade", o)

# idempotency
body = {**P, "request_id": "req-idem-000001", "kind": "note", "title": "A remark about grain", "claim": "Grain matters.", "origin": "chat"}
c1, a1 = call(m, "/create", body); c2, a2 = call(m, "/create", body)
ok(c1 == 200 and a2.get("replayed") and a1["id"] == a2["id"], "repeating a request id replays, never duplicates")
c3, a3 = call(m, "/create", {**body, "title": "Different"})
ok(c3 == 409, "reusing a request id with other parameters refused", a3)

bad = {**P, "request_id": "req-retry-000001", "kind": "note", "title": "t", "claim": "c", "origin": "o", "author": "x" * 200}
c1, _ = call(m, "/create", bad); c2, r2 = call(m, "/create", {**bad, "author": "short"})
ok(c1 == 400 and c2 == 200, "a refused write's id can be retried with corrected parameters", r2)

# settlement
c, r = call(m, "/settle", {**P, "request_id": rid(), "id": Q, "state": "settled", "reason": "answered"})
ok(c == 404, "settling needs settled_by", r)
# the resolution gate (resolution_test.py covers it): scope, ledger-verified evidence, a review from another commission
call(m, "/commission/open", {"principal": "selftest", "request_id": rid(), "commission": "B9-A02", "text": "# Review"})
c, r = call(m, "/review", {"principal": "selftest", "request_id": rid(), "id": Q, "verdict": "stands", "text": "Checked.",
                           "commission": "B9-A02", "participant_id": "lead"})
ok(c == 200, "a review from another commission", r)
c, r = call(m, "/settle", {**P, "request_id": rid(), "id": Q, "state": "settled", "settled_by": F, "reason": "B3-A08 answers it",
                           "scope": "as stated", "_evidence": [{"request_id": "selftest-draw-1", "kind": "closed-draw",
                                                                "commission": "B9-A01"}]})
ok(c == 200, "settle with settled_by", r)
c, r = call(m, "/settle", {**P, "request_id": rid(), "id": Q, "state": "open", "reason": "new mathematics", "prompted_by": o["id"]})
O = o["id"]
_, g = call(m, "/get", {"id": Q})
ok(c == 200 and g["record"]["state"] == "open" and "settled_by" not in g["record"]["frontmatter"], "reopen clears settled_by", r)
_, go = call(m, "/get", {"id": O})
ok(any(x.get("relates") == Q for x in go["record"]["frontmatter"]["relations"]), "the prompting record states the reopening")

# relations
c, r = call(m, "/relate", {**P, "request_id": rid(), "id": F, "relation": "answers", "target": Q})
ok(c == 200, "adding a relation is free", r)
c, r = call(m, "/relate", {**P, "request_id": rid(), "id": F, "relation": "answers", "target": Q, "remove": True})
ok(c == 400 and "reason" in r["error"], "removing a relation needs a reason", r)
c, r = call(m, "/relate", {**P, "request_id": rid(), "id": F, "relation": "answers", "target": Q, "remove": True,
                            "retype_as": "supports", "reason": "only partial"})
_, g = call(m, "/get", {"id": F})
ok(c == 200 and {"supports": Q} in g["record"]["frontmatter"]["relations"], "retype with a reason", r)

# maintenance
c, r = call(m, "/maintain", {**P, "request_id": rid(), "id": H, "set": {"grade": "formal"}, "reason": "upgrade"})
ok(c == 400 and "new record" in r["error"], "grade cannot be maintained", r)
c, r = call(m, "/maintain", {**P, "request_id": rid(), "id": H, "set": {"books": ["I", "II", "III"]},
                             "add_checked_against": ["1.1.0"], "reason": "belongs to II too; checked under 1.1.0"})
ok(c == 200, "books and checked_against are maintained", r)

# reads
c, s = call(m, "/search", {"query": "placement transport"})
ok(c == 200 and s["results"] and s["results"][0]["id"] == F, "search ranks the matching finding first", s)
c, d = call(m, "/on", {"concept": "attribution", "depth": "full"})
ok(c == 200 and {x["id"] for v in d["by_kind"].values() for x in v} >= {H, O} and all(
    "version_flag" in x for v in d["by_kind"].values() for x in v), "concept dossier with version flags", d)
c, hh = call(m, "/history", {"id": H})
ok(c == 200 and {e["from"] for e in hh["edges"]} >= {F, Q, O}, "history follows inbound relations", hh)
for v in ("register", "findings", "opportunities", "objections", "cross-version", "settlement-candidates"):
    c, vv = call(m, "/view", {"name": v})
    ok(c == 200 and vv["markdown"].startswith("<!--"), f"view {v}")
ok((m.REPO / "research/views/register.md").exists() and not list((m.REPO / "research/views").glob("register-book-*")),
   "views are regenerated into the repository, without per-Book registers")

# direct edits outside the rules are visible
base = m.head()
p = m.REPO / m.RECS / f"{H}.md"
p.write_text(p.read_text().replace("independently attributed", "jointly attributed").replace("grade: remarked", "grade: argued"))
m.git("-c", "user.name=x", "-c", "user.email=x@x", "commit", "-qam", "direct edit")
c, v = call(m, "/validate", {"since": base})
ok(c == 200 and any("grade" in x["change"] for x in v["changed_outside_rules"]) and any("claim body" in x["change"] for x in v["changed_outside_rules"]),
   "validate --since reports changed grade and claim", v)
m.git("reset", "-q", "--hard", base)

c, st = call(m, "/status", method="GET")
ok(st["valid"] and st["unpushed_commits"] == 0, "everything pushed", st)
remote_files = sh("git", "--git-dir", str(remote), "ls-tree", "-r", "--name-only", "research-memory")
ok(f"research/records/{H}.md" in remote_files and "Cascade/Basic.lean" in remote_files, "remote branch has records and math")
srv.shutdown(); srv.server_close()

# ------------------------------------------------------------------ local-only first, remote later
m2 = load(T / "b", str(T / "not-yet.git"))
srv2 = serve(m2)
call(m2, "/commission/open", {"principal": "selftest", "request_id": "req-selftest-open2", "commission": "B9-A01",
                              "text": "# Selftest"})
c, r = call(m2, "/create", {**P, "request_id": rid(), "kind": "note", "title": "Written before GitHub access",
                             "claim": "A local record.", "origin": "selftest"})
ok(c == 200 and r["push"]["pushed"] is False, "without remote access, writes commit locally", r)
srv2.shutdown(); srv2.server_close()
remote2 = T / "Cascade2.git"                     # a repository whose research branch does not exist yet
sh("git", "init", "-q", "--bare", "-b", "main", str(remote2)); sh("git", "push", "-q", str(remote2), "HEAD:main", cwd=seed)
sh("git", "-C", str(T / "b/repo"), "remote", "set-url", "origin", str(remote2))
m2 = load(T / "b", str(remote2))
remote = remote2
res = m2.remote_sync()
ok(res["pushed"] is True, "sync places local-only records onto the remote branch", res)
remote_files = sh("git", "--git-dir", str(remote), "ls-tree", "-r", "--name-only", "research-memory")
ok(f"research/records/{r['id']}.md" in remote_files and "Cascade/Basic.lean" in remote_files,
   "the local history now sits on top of main")

print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
