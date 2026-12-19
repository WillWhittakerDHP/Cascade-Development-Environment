"""Participant issuance and attribution (CE-37 checkpoint two): a fresh participant under the same commission when a
specialist saw the need, no privilege through the role name, the lead alone issues, attribution stays distinct.
    python3 CascadeServer/research/participants_test.py
"""
import importlib.util, json, os, socket, tempfile, threading
import yaml
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="preservation-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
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



C = "B1-A91"
call("/commission/open", {"commission": C, "text": "# Residual"})
c1 = call("/commission/participant", {"commission": C, "role": "critic", "purpose": "does the claim survive a rival?"})["participant_id"]
# reserved roles carry authority of their own and are never issued as a specialist
for role in ("owner", "informal", "lead"):
    r = call("/commission/participant", {"commission": C, "role": role})
    ok(not r["ok"], f"role {role} is refused", r)
# a participant issued before the fix under role owner could settle; none can now: the specialist cannot settle
call("/create", {"kind": "note", "title": "A claim", "claim": "x", "commission": C, "participant_id": "lead"})
rid = call("/search", {"query": "A claim"}).get("results", [{}])[0].get("id")
st = call("/settle", {"commission": C, "participant_id": c1, "id": rid or "none", "state": "settled", "reason": "r"})
ok(not st["ok"] and "specialist" in json.dumps(st), "a specialist cannot settle", st)
# the specialist saw a residual question: the lead issues a fresh participant, naming the question as purpose
key = "q-residual-0001"
c2r = call("/commission/participant", {"commission": C, "role": "critic", "purpose": key, "issuer_participant": "lead",
                                       "requested_by": c1})
ok(c2r["ok"] and c2r["participant_id"] == "critic-2", "the lead issues a fresh participant for the residual question", c2r)
cy = yaml.safe_load((m.CREPO / m.COMS / C / "commission.yaml").read_text())
p2 = next(p for p in cy["participants"] if p["id"] == "critic-2")
ok(p2["purpose"] == key and p2["requested_by"] == c1 and p2["issuer_participant"] == "lead" and p2["role"] == "critic",
   "the record keeps the question key as purpose, who saw the need and who issued it", p2)
# the specialist cannot issue (itself or anyone), and naming a stranger as the one who asked is refused
r = call("/commission/participant", {"commission": C, "role": "critic", "issuer_participant": c1})
ok(not r["ok"], "a specialist does not issue participants", r)
r = call("/commission/participant", {"commission": C, "role": "critic", "requested_by": "critic-9"})
ok(not r["ok"], "requested_by must be a participant of this commission", r)
r = call("/commission/participant", {"commission": C, "role": "critic", "issuer_participant": "owner"})
ok(not r["ok"], "the owner name is not available to a connection that is not the Owner's", r)
# attribution stays distinct: each participant's writes carry its own id; the identity is the same commission line
w1 = call("/create", {"kind": "note", "title": "From one", "claim": "a", "commission": C, "participant_id": c1})
w2 = call("/create", {"kind": "note", "title": "From two", "claim": "b", "commission": C, "participant_id": "critic-2"})
ev = {e["participant"] for e in call("/commission/log", {"commission": C})["events"]}
ok({c1, "critic-2"} <= ev, "authorship in the commission log is distinct per participant", ev)
b1, b2 = call("/commission/check", {"commission": C, "participant_id": c1, "op": "bank_draw"}), \
         call("/commission/check", {"commission": C, "participant_id": "critic-2", "op": "bank_draw"})
ok(b1["line"] == b2["line"] and b1["commission"] == b2["commission"] and b2["role"] == "critic",
   "the fresh participant stands on the same commission line, so line-scoped exposure applies to it", (b1, b2))
ok(not call("/commission/check", {"commission": C, "participant_id": "critic-3", "op": "bank_draw"})["ok"],
   "an id nobody issued is refused")
# a stopped commission: only the preservation archivist may still be issued
call("/commission/state", {"commission": C, "state": "stopped", "reason": "done"})
ok(not call("/commission/participant", {"commission": C, "role": "critic", "issuer_participant": "lead"})["ok"],
   "a stopped commission issues no new specialist (deferral: the residual question goes to the continuing commission)")
print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
