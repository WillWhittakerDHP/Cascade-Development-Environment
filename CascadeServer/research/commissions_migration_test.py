"""Rehearsal of the Commissions transfer, restoration and reversal, in throwaway roots (CE-37).
    python3 CascadeServer/research/commissions_migration_test.py
It builds a card store whose commissions carry the shapes production has (stopped, continued, a handoff, passes with
COVERS markers naming card-repository commits, a late return, an empty pass, a read-and-taken-up mark, a transcript),
then: pauses commission writes, exports into a separate store, verifies file by file, serves from the separate store,
and shows that the same operations give the same answers (accepted and refused), that an ordinary lifecycle runs without
touching the card repository, that preservation reads the old markers and the new ones, and that a reversal after
intervening writes replays each once. Nothing here touches a live root, the bank or a credential.
"""
import hashlib, importlib.util, json, os, shutil, socket, subprocess, sys, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="commissions-migration-"))
RROOT, CROOT = T / "research", T / "commissions"
RROOT.mkdir()
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:300]}]" if not cond and extra != "" else ""))


def boot(name, commissions_root=None, edition=None):
    """A service instance on RROOT (the card store), embedded or serving a separate Commissions store."""
    for k in ("CASCADE_COMMISSIONS_ROOT", "CASCADE_RESEARCH_EDITION"):
        os.environ.pop(k, None)
    os.environ.update(CASCADE_RESEARCH_ROOT=str(RROOT), CASCADE_RESEARCH_SOCKET=str(T / f"{name}.sock"),
                      CASCADE_RESEARCH_REMOTE="", CASCADE_VERSIONS_JSON=str(vj),
                      CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
    if commissions_root:
        os.environ["CASCADE_COMMISSIONS_ROOT"] = str(commissions_root)
    if edition:
        os.environ["CASCADE_RESEARCH_EDITION"] = edition
    spec = importlib.util.spec_from_file_location(f"svc_{name}", HERE / "cascade_research_service.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    m.init_repo(); m.ensure_skeleton()
    srv = m.Server(m.SOCK, m.Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    n = [0]

    def call(path, body, who="test"):
        n[0] += 1
        body = dict(body, principal=who, **({} if "request_id" in body else {"request_id": f"{name}-{n[0]:06d}"}))
        s = socket.socket(socket.AF_UNIX); s.connect(m.SOCK)
        raw = json.dumps(body).encode()
        s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
        d = b""
        while (c := s.recv(65536)):
            d += c
        return json.loads(d.split(b"\r\n\r\n", 1)[1])
    return m, call, srv


def card_digest(m):
    """Everything the card repository holds apart from commission files: HEAD, branch refs, and the card records."""
    refs = subprocess.run(["git", "-C", str(m.REPO), "for-each-ref"], capture_output=True, text=True).stdout
    recs = hashlib.sha256()
    for p in sorted((m.REPO / m.RECS).glob("*.md")):
        recs.update(p.name.encode()); recs.update(p.read_bytes())
    return m.head(), refs, recs.hexdigest()


def migrate(cmd, *extra):
    p = subprocess.run([sys.executable, str(HERE / "commissions_migrate.py"), cmd, "--research-root", str(RROOT),
                        "--commissions-root", str(CROOT), *extra], capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


# ----------------------------------------------------------------------------------------------- the card store
m1, c1, srv1 = boot("emb")
A, B, E, Z = "B1-A60", "B1-A61", "RR-60", "CE-61"
for cid in (A, B, E):
    c1("/commission/open", {"commission": cid, "text": f"# {cid}\nBrief of {cid}."})
c1("/commission/open", {"commission": Z, "continues": E, "text": "# Z continues E"})
crit = c1("/commission/participant", {"commission": A, "role": "critic", "purpose": "check"})["participant_id"]
c1("/create", {"kind": "note", "title": "First finding", "claim": "x", "commission": A, "participant_id": "lead"})
c1("/commission/return", {"commission": A, "participant_id": crit, "report_request_id": "crit-000001", "text": "R1"})
c1("/commission/handoff", {"commission": E, "participant_id": "lead", "text": "# Handoff v1"})
c1("/commission/handoff", {"commission": E, "participant_id": "lead", "text": "# Handoff v2"})
c1("/commission/transcript", {"commission": E, "session_id": "s1", "transcript": "{\"x\":1}\n"})


def pass_on(call, mod, cid, rq, log_clause=None, handoff=None):
    """One preservation pass naming what the commission holds now; returns the archivist's id."""
    call("/commission/state", {"commission": cid, "state": "stopped", "reason": "lead compacted"})
    a = call("/commission/participant", {"commission": cid, "role": "archivist"})
    assert a["ok"], a
    arch = a["participant_id"]
    rets = [r["return_id"] for r in call("/commission/status", {"commission": cid})["returns"] if "-preserve-" not in r["return_id"]]
    lg = call("/commission/log", {"commission": cid})["events"]
    hid = handoff if handoff is not None else "none"
    base = log_clause if log_clause is not None else (lg[-1]["commit"][:12] if lg else "none")
    call("/commission/return", {"commission": cid, "participant_id": arch, "report_request_id": rq,
         "text": f"Pass.\n\nCOVERS: returns {', '.join(rets) or 'none'}; handoff {hid}; research log through {base}"})
    return arch


hand_e = m1.git("log", "-1", "--format=%H", "--", f"{m1.COMS}/{E}/HANDOFF.md").stdout.strip()
pass_on(c1, m1, A, "preserve-b1a60-1")                              # complete pass with a card-repository commit as base
pass_on(c1, m1, E, "preserve-ce60-1", handoff=hand_e[:12])         # handoff named by its card-repository commit
pass_on(c1, m1, B, "preserve-b1a61-1", log_clause="none")          # an empty pass: B has no commissioned write
c1("/commission/return", {"commission": A, "participant_id": crit, "report_request_id": "crit-000002", "text": "Late."})
c1("/commission/mark", {"commission": A, "by_commission": B, "return_ids": [r["return_id"] for r in
    c1("/commission/status", {"commission": A})["returns"] if "crit-000001" in r["return_id"]], "taken_up": False})
c1("/commission/state", {"commission": Z, "state": "closed", "reason": "done", "owner": True})


def account(call, cids):
    """A mechanically comparable account of what the facility answers, for every commission."""
    out = {}
    for cid in cids:
        s = call("/commission/status", {"commission": cid, "include_text": True})
        lg = call("/commission/log", {"commission": cid})
        out[cid] = {
            "commission": {k: v for k, v in s["commission"].items() if k not in ("card_head",)},
            "brief": s["brief"], "handoff": s.get("handoff"),
            "returns": [{k: v for k, v in r.items()} for r in s["returns"]],
            "continued_by": s["continued_by"], "preservation": s.get("preservation"),
            "events": [(e["commit"], e["op"], e["participant"], e["principal"], e.get("record")) for e in lg["events"]],
            "chain": call("/commission/check", {"commission": cid, "participant_id": "lead", "op": "bank_open"}).get("line")}
    return out


retry_id = "retry-before-cut-1"
Y = "B1-A62"                  # open throughout: where writes made around the cutover land
c1("/commission/open", {"commission": Y, "text": "# Y"})
first = c1("/commission/participant", {"commission": Y, "role": "critic", "request_id": retry_id})
cids = sorted(call_id for call_id in c1("/commission/list", {})["ids"])
before = account(c1, cids)
refused_cases = [
    ("a commission never opened", "/commission/check", {"commission": "B1-A99", "participant_id": "lead", "op": "bank_draw"}),
    ("a participant never issued", "/commission/check", {"commission": A, "participant_id": "critic-9", "op": "bank_draw"}),
    ("a closed commission", "/commission/check", {"commission": Z, "participant_id": "lead", "op": "bank_draw"}),
    ("a stopped lead's ordinary write", "/commission/check", {"commission": E, "participant_id": "lead", "op": "create"}),
    ("a Phase C commission in production", "/commission/open", {"commission": "C001", "text": "# c"}),
    ("a handoff in a Phase B commission", "/commission/handoff", {"commission": B, "participant_id": "lead", "text": "x"}),
    ("a second return for the same request", "/commission/return", {"commission": A, "participant_id": crit, "report_request_id": "crit-000001", "text": "again"}),
]
refusals_before = {w: (lambda r: (r.get("ok"), (r.get("error") or "")[:60]))(c1(p, b)) for w, p, b in refused_cases}
ok(not any(v[0] for v in refusals_before.values()), "every representative refusal is refused before the transfer", refusals_before)
card_before = card_digest(m1)

# ----------------------------------------------------------------------------------------------- the pause
ok(not c1("/commission/pause", {"on": True}, who="someone")["ok"], "an ordinary caller cannot pause commission writes")
p = c1("/commission/pause", {"on": True, "reason": "rehearsal"}, who="cutover:test")
ok(p["ok"] and p["paused"], "the cutover tool pauses commission writes", p)
r = c1("/commission/participant", {"commission": B, "role": "formalizer", "request_id": "during-pause-1"})
ok(not r["ok"] and "paused" in r.get("error", ""), "a commission mutation during the pause is refused", r)
ok(c1("/commission/status", {"commission": B})["ok"] and c1("/commission/check", {"commission": Y, "participant_id": "lead", "op": "bank_open"})["ok"],
   "reads and bindings continue during the pause")
w = c1("/create", {"kind": "note", "title": "Card write during the pause", "claim": "p", "commission": Y, "participant_id": "lead"})
ok(w["ok"], "a commissioned card write continues during the pause", w)
code, out, err = migrate("export")
ok(code == 0, "export completes", err or out)
ex = json.loads(out) if code == 0 else {}
code, out, err = migrate("verify")
v = json.loads(out) if out.strip() else {}
ok(code == 0 and v.get("ok") and v.get("equal") == v.get("files_before") and not v.get("only_before"),
   "verify: every commission file is equal, nothing is missing", v)
ok(v.get("manifest_sha256_matches"), "the manifest digest recorded at export matches the card repository", v)
arch = json.loads((CROOT / "repo/legacy/ARCHIVE.json").read_text())
ok(arch["card_head"] == ex.get("card_head") and arch["commissions"] == len(cids), "ARCHIVE.json pins the card HEAD and the population", arch)
card_during = m1.head()
srv1.shutdown(); srv1.server_close()
# the first service is stopped; the card store is unchanged by the export
ok(m1.head() == card_during, "export left the card repository where it was")

# ----------------------------------------------------------------------------------------------- the same answers
m2, c2, srv2 = boot("sep", commissions_root=CROOT)
ok(m2.CROOT == CROOT and m2.COMS == "commissions", "the service runs with its commissions in a store of its own")
after = account(c2, cids)
for cid in cids:
    same = before[cid] == after[cid]
    if not same and cid == Y:        # Y gained a card write during the pause: it is an event, not a difference in kind
        b, a_ = dict(before[cid]), dict(after[cid])
        extra = [e for e in a_["events"] if e not in b["events"]]
        b["events"] = a_["events"] if len(extra) == 1 and extra[0][1] == "create" else b["events"]
        b["preservation"], a_["preservation"] = None, None
        same = b == a_
        ok(len(extra) == 1, "the card write made during the pause is accounted for in the log, once", extra)
    ok(same, f"{cid}: status, brief, handoff, returns, continuation, log and binding answer as before",
       {k: (before[cid][k], after[cid][k]) for k in before[cid] if before[cid][k] != after[cid][k]})
pres_after = {cid: after[cid]["preservation"]["outstanding"] for cid in cids}
pres_before = {cid: before[cid]["preservation"]["outstanding"] for cid in cids}
ok(pres_after[E] == pres_before[E] == [], "E: a handoff named by its card-repository commit still counts as covered", pres_after[E])
ok(pres_after[B] == pres_before[B] == [], "B: an empty pass still covers an empty history", pres_after[B])
ok(any("not covered" in x for x in pres_after[A]) and any("not covered" in x for x in pres_before[A]),
   "A: the late return stays outstanding after the transfer", pres_after[A])
ok(not any("unavailable" in x for ox in pres_after.values() for x in ox), "no historical marker became unavailable", pres_after)
refusals_after = {w: (lambda r: (r.get("ok"), (r.get("error") or "")[:60]))(c2(p_, b_)) for w, p_, b_ in refused_cases}
ok(refusals_after == refusals_before, "every representative refusal is refused the same way", refusals_after)
rep = c2("/commission/participant", {"commission": Y, "role": "critic", "request_id": retry_id})
ok(rep["ok"] and rep.get("replayed") and rep["participant_id"] == first["participant_id"],
   "a request id used before the transfer replays its recorded result", rep)
pr = c2("/commission/pause", {"on": True}, who="cutover:test")
ok(pr["ok"] and pr["store"] == "separate", "the new store starts paused or can be paused by the same tool", pr)
ok(not c2("/commission/open", {"commission": "B1-A70", "text": "x"})["ok"], "still paused: a commission cannot open")
c2("/commission/pause", {"on": False}, who="cutover:test")
(RROOT / "commissions-paused").unlink(missing_ok=True)       # the old service's flag was in the card store's root

# ----------------------------------------------------------------------------------------------- ordinary lifecycle, card store untouched
digest0 = card_digest(m2)
tree0 = subprocess.run(["git", "-C", str(m2.REPO), "ls-tree", "-r", "HEAD", "--", m2.RECS], capture_output=True, text=True).stdout
N = "B1-A70"
ok(c2("/commission/open", {"commission": N, "text": "# New"})["ok"], "a new commission opens in the store")
cr = c2("/commission/participant", {"commission": N, "role": "critic", "purpose": "q1"})
ok(cr["ok"] and cr["participant_id"] == "critic-1", "a participant is issued", cr)
ok(c2("/commission/return", {"commission": N, "participant_id": "critic-1", "report_request_id": "crit-n-1", "text": "ret"})["ok"], "a return is filed")
chk = c2("/commission/check", {"commission": N, "participant_id": "critic-1", "op": "bank_draw"})
ok(chk["ok"] and chk["line"] == [N], "authorization binds the new commission", chk)
chain_ok = c2("/commission/open", {"commission": "B1-A71", "continues": N, "text": "# Next"})["ok"] and \
    c2("/commission/check", {"commission": "B1-A71", "participant_id": "lead", "op": "bank_draw"})["line"] == ["B1-A71", N]
ok(chain_ok, "a continuation chain is followed across commissions in the store")
ok(c2("/commission/handoff", {"commission": "CE-62", "participant_id": "lead", "text": "x"})["ok"] is False, "an unopened commission refuses a handoff")
c2("/commission/open", {"commission": "CE-62", "text": "# eng"})
c2("/commission/handoff", {"commission": "CE-62", "participant_id": "lead", "text": "# H"})
c2("/commission/transcript", {"commission": "CE-62", "session_id": "s2", "transcript": "{}\n"})
c2("/commission/state", {"commission": N, "state": "stopped", "reason": "compacted"})
ok(m2.git("rev-parse", "HEAD").stdout.strip() == digest0[0], "the commission lifecycle committed nothing to the card repository")
tree1 = subprocess.run(["git", "-C", str(m2.REPO), "ls-tree", "-r", "HEAD", "--", m2.RECS], capture_output=True, text=True).stdout
ok(tree1 == tree0 and card_digest(m2) == digest0, "the card records and refs are byte for byte unchanged by it")
ok((CROOT / "transcripts" / "CE-62").is_dir() and not (RROOT / "transcripts" / "CE-62").exists(), "transcripts are kept in the store, not the card root")
# a write to cards still works and is attributed to a commission held only by the store
cw = c2("/create", {"kind": "note", "title": "Card write bound by the separate store", "claim": "s", "commission": N + "x" if False else "B1-A71", "participant_id": "lead"})
ok(cw["ok"], "card writing stays in service, bound by the separate store", cw)
ok(any(e["op"] == "create" for e in c2("/commission/log", {"commission": "B1-A71"})["events"]),
   "and appears in that commission's log (read from the card repository after the transfer point)")

# preservation continuity in the new regime
pass_on(c2, m2, N, "preserve-b1a70-1")
ok(c2("/commission/status", {"commission": N})["preservation"]["outstanding"] == [], "a pass in the new store covers what it names")
c2("/commission/state", {"commission": N, "state": "open", "reason": "resume", "owner": True})
c2("/create", {"kind": "note", "title": "Write after pass", "claim": "w", "commission": N, "participant_id": "lead"})
ok(any("write(s) since" in x for x in c2("/commission/status", {"commission": N})["preservation"]["outstanding"]),
   "a commissioned write after a pass is detected (a base from the new store)")
Q = "B1-A72"
c2("/commission/open", {"commission": Q, "text": "# Empty"})
pass_on(c2, m2, Q, "preserve-b1a72-1", log_clause="none")
c2("/commission/state", {"commission": Q, "state": "open", "reason": "resume", "owner": True})
c2("/create", {"kind": "note", "title": "After empty pass", "claim": "e", "commission": Q, "participant_id": "lead"})
ok(any("write(s) since" in x for x in c2("/commission/status", {"commission": Q})["preservation"]["outstanding"]),
   "a commissioned write after an empty pass is detected in the new store")
R_ = "B1-A73"
c2("/commission/open", {"commission": R_, "text": "# Missing"})
c2("/create", {"kind": "note", "title": "W", "claim": "m", "commission": R_, "participant_id": "lead"})
pass_on(c2, m2, R_, "preserve-b1a73-1", log_clause="0123456789ab")
mm = c2("/commission/status", {"commission": R_})["preservation"]
ok(any("unavailable" in x for x in mm["outstanding"]) and mm.get("unavailable"), "a base that exists nowhere is unavailable, not covered", mm)
# a card repository that has been replaced: the transfer point is gone, which is said, not hidden
lg = c2("/commission/log", {"commission": N})
ok("unavailable" not in lg, "with the card repository intact the log has no unavailable source")
arch_file = CROOT / "repo/legacy/ARCHIVE.json"
saved = arch_file.read_text()
a2 = json.loads(saved); a2["card_head"] = "0" * 40; arch_file.write_text(json.dumps(a2))
lg2 = c2("/commission/log", {"commission": N})
ok(lg2.get("unavailable") and "transfer point" in lg2["unavailable"][0], "a card repository that no longer holds the transfer point is reported unavailable", lg2.get("unavailable"))
arch_file.write_text(saved)

# isolation: a working edition never uses the separate store
os.environ["CASCADE_COMMISSIONS_ROOT"] = str(CROOT)
ed_root = T / "edition"; ed_root.mkdir()
os.environ.update(CASCADE_RESEARCH_ROOT=str(ed_root), CASCADE_RESEARCH_SOCKET=str(T / "ed.sock"), CASCADE_RESEARCH_EDITION="e1",
                  CASCADE_RESEARCH_REMOTE="", CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
spec = importlib.util.spec_from_file_location("svc_ed", HERE / "cascade_research_service.py")
me = importlib.util.module_from_spec(spec); spec.loader.exec_module(me)
ok(me.CROOT is None and me.CREPO == me.REPO and me.COMS == "research/commissions", "a working edition keeps its commissions embedded even if the variable is set")
os.environ.pop("CASCADE_COMMISSIONS_ROOT"); os.environ.pop("CASCADE_RESEARCH_EDITION")

# ----------------------------------------------------------------------------------------------- reversal after intervening writes
c2("/commission/pause", {"on": True, "reason": "reversal"}, who="cutover:test")
store_commits = subprocess.run(["git", "-C", str(CROOT / "repo"), "rev-list", "--count", "HEAD"], capture_output=True, text=True).stdout.strip()
code, out, err = migrate("reverse")
rv = json.loads(out) if code == 0 else {}
ok(code == 0 and rv.get("replayed", 0) >= 8, "reversal replays each commission write made in the store since the export", err or out)
code2, out2, err2 = migrate("reverse")
rv2 = json.loads(out2) if code2 == 0 else {}
ok(code2 == 0 and rv2.get("replayed") == 0 and rv2.get("already_replayed", 0) >= rv.get("replayed", 0), "a second reversal replays nothing: each write exactly once", out2 or err2)
srv2.shutdown(); srv2.server_close()
(CROOT / "commissions-paused").unlink(missing_ok=True)
m3, c3, srv3 = boot("rev")                                    # the previous software, embedded again
ids3 = c3("/commission/list", {})["ids"]
ok(set(ids3) == set(cids) | {N, "B1-A71", "CE-62", Q, R_}, "after reversal the card store lists every commission, old and new", ids3)
after_rev = account(c3, cids)
for cid in cids:
    b, a_ = before[cid], after_rev[cid]
    ok(b["brief"] == a_["brief"] and b["handoff"] == a_["handoff"] and [r["return_id"] for r in b["returns"]] == [r["return_id"] for r in a_["returns"]]
       and b["commission"]["participants"] == a_["commission"]["participants"],
       f"{cid}: brief, handoff, returns and participants are as they were")
st_n = c3("/commission/status", {"commission": N, "include_text": True})
ok(st_n["commission"]["state"] == "open" and any("crit-n-1" in r["return_id"] for r in st_n["returns"]), "a commission opened and written in the store is whole after reversal", st_n["commission"])
pres_n = st_n["preservation"]["outstanding"]
ok(any("write(s) since" in x for x in pres_n) and not any("unavailable" in x for x in pres_n),
   "a marker naming a store commit still resolves after reversal (alias), and the later write is still detected", pres_n)
ok(c3("/commission/status", {"commission": R_})["preservation"].get("unavailable"), "a base that never existed is still unavailable after reversal")
ok(c3("/commission/status", {"commission": Q})["preservation"]["outstanding"], "the write after an empty pass is still outstanding after reversal")
ok((RROOT / "transcripts" / "CE-62").is_dir(), "transcripts written in the store are back in the card root")
ev_e = [e for e in c3("/commission/log", {"commission": "CE-62"})["events"]]
ok(sum(1 for e in ev_e if e["op"] == "commission_handoff") == 1, "the handoff written in the store appears exactly once", ev_e)

print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
