"""Commission binding at the gateway (design #79, step 3), against a throwaway SYNTHETIC bank and a throwaway
commission registry on temporary sockets. Nothing here touches a live store.
    python3 CascadeServer/tests/commission_binding_test.py      (needs the gateway's requirements and PyYAML)

Checks: every mutating bank, library and workspace tool requires `commission` and `participant_id` in its
MCP schema; writes are refused without an open commission and an issued participant; a stopped commission refuses
its lead but lets a running specialist finish; a draw's later steps must stay in the draw's commission.
"""
import asyncio
import importlib.util
import json
import os
import socket
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="binding-gw-test-"))

# --- synthetic bank (never the real one)
subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeLab/bin/cascadelab"), "bank", "init-synthetic",
                str(root / "wd"), "--cases", "60"], check=True, stdout=subprocess.DEVNULL, env={**os.environ, "HOME": str(root)})
(root / "requests").mkdir()
bsock = str(root / "bank.sock")
benv = {**os.environ, "CASCADE_BANK_ROOT": str(root), "CASCADE_BANK_LAB": str(REPO / "CascadeLab"), "CASCADE_BANK_SOCKET": bsock}
bank = subprocess.Popen([sys.executable, "-I", "-B", str(REPO / "CascadeServer/bank/cascade_bank_service.py")], env=benv,
                        stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)

# --- throwaway registry, in-process
vj = root / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
(root / "r").mkdir()
os.environ.update(CASCADE_RESEARCH_ROOT=str(root / "r"), CASCADE_COMMISSIONS_ROOT=str(root / "c"), CASCADE_RESEARCH_SOCKET=str(root / "research.sock"),
                  CASCADE_VERSIONS_JSON=str(vj),
                  CASCADE_BANK_SOCKET=bsock, CASCADE_ROOT=str(root / "srv"), CASCADE_GW_STATE=str(root / "gw"),
                  CASCADE_LIBRARY_SOCKET=str(root / "no-library.sock"))
spec = importlib.util.spec_from_file_location("rsvc", REPO / "CascadeServer/research/cascade_research_service.py")
RS = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RS)
RS.init_commissions()
rsrv = RS.Server(RS.SOCK, RS.Handler)
threading.Thread(target=rsrv.serve_forever, daemon=True).start()
for _ in range(100):
    if os.path.exists(bsock):
        break
    time.sleep(0.1)

sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C  # noqa: E402

A.PRINCIPAL.set(C.Principal("t00000000", "binding-test", ["admin"]))
passed = failed = 0


def check(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:300]}]" if not cond and extra else ""))


def run(coro_or_value):
    try:
        v = asyncio.run(coro_or_value) if asyncio.iscoroutine(coro_or_value) else coro_or_value
        return "ok", v
    except C.GatewayError as e:
        return type(e).__name__, str(e)


def svc(path, body):
    s = socket.socket(socket.AF_UNIX); s.connect(RS.SOCK)
    raw = json.dumps(dict(body, principal="owner", request_id=f"setup-{time.time_ns()}")).encode()
    s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


# ------------------------------------------------------------------ the schemas say so
REQUIRED = {"bank_draw", "bank_apply", "bank_retire", "bank_close", "bank_answers", "bank_unseal", "bank_amend",
            "workspace_publish"}
OPTIONAL = {"bank_open", "bank_applications", "bank_note", "bank_flag", "bank_find", "workspace_create", "workspace_retire", "file_write", "file_edit",
            "workspace_sync", "library_register"}
tools = {t.name: t for t in asyncio.run(A.mcp.list_tools())}
for name in sorted(REQUIRED):
    req = set(tools[name].input_schema.get("required", []))
    check({"commission", "participant_id"} <= req and "Commission: required" in tools[name].description,
          f"{name}: commission and participant_id are required, and it says so", req)
for name in sorted(OPTIONAL):
    t = tools[name]
    check({"commission", "participant_id"} <= set(t.input_schema["properties"]) and
          not ({"commission", "participant_id"} & set(t.input_schema.get("required", [])))
          and "Commission: optional" in t.description, f"{name}: commission optional (informal work), and it says so")
check(not any("B3-A14) and `participant_id` (`lead`, or the id the lead issued you" in (t.description or "") for t in tools.values()),
      "no tool repeats the old commission paragraph")
req = set(tools["bank_seal"].input_schema.get("required", []))
check({"commission", "sealed_by"} <= req, "bank_seal: commission and sealed_by (the participant) are required", req)
props = tools["bank_add"].input_schema["properties"]
check("commission" in props and "participant_id" in props, "bank_add takes commission and participant_id (brief needs none)")

# ------------------------------------------------------------------ refusals and passes
check(svc("/commission/open", {"commission": "B9-A01", "text": "# Binding test"})["ok"], "setup: commission B9-A01 open")
check(svc("/commission/participant", {"commission": "B9-A01", "role": "banker"}).get("participant_id") == "banker-1",
      "setup: banker-1 issued")
check(svc("/commission/open", {"commission": "B9-A02", "text": "# Another"})["ok"], "setup: commission B9-A02 open")

r = run(A.op_bank_draw(2, "CL-SERVER-E2E", "e2e", request_id="bind-free-0001"))
check(r[0] == "Unbound" and "commission number" in r[1], "a free-text commission no longer draws", r)
r = run(A.op_bank_draw(2, "B9-A01", "banker-9", request_id="bind-unis-0001"))
check(r[0] == "Unbound" and "was not issued" in r[1], "an unissued participant can't draw", r)
r = run(A.op_bank_flag("case-x", "wording", "", "banker-1"))
check(r[0] == "Unbound" and "belongs to a commission" in r[1], "a participant without its commission is refused", r)
r = run(A.op_bank_draw(2, "B9-A-01", "banker-1", request_id="bind-draw-0001"))
check(r[0] == "ok", "an issued participant draws under B9-A-01 (ChatGPT's form)", r)
prov = run(A.bank_call("/provenance", {"batch": "bind-draw-0001", "viewer": "engineering"}))
drawn = next((e.get("commission") for e in prov[1].get("events", []) if e.get("commission")), None) if prov[0] == "ok" else None
check(drawn == "B9-A01", "the ledger holds the canonical commission number", prov)
r = run(A.op_bank_close("bind-draw-0001", "withdrawn", "B9-A02", "lead"))
check(r[0] == "Unbound" and "belongs to commission B9-A01" in r[1], "closing under another commission is refused", r)

r = run(A.op_file_write("no-such-ws", "x.md", "x", "B9-A01", "nobody-1"))
check(r[0] == "Unbound", "file_write with an unissued participant is refused before the workspace is touched", r)
r = run(A.op_file_write("no-such-ws", "x.md", "x", "B9-A01", "banker-1"))
check(r[0] != "Unbound", "file_write with a valid binding reaches the workspace (which doesn't exist here)", r)
r = run(A.op_ws_create("bind-ws", "B9-A99", "lead"))
check(r[0] == "Unbound" and "not open in the lab" in r[1], "workspace_create under an unopened commission is refused", r)
r = run(A.op_publish("no-such-ws", "B9-A01", "lead"))
check(r[0] != "Unbound", "workspace_publish binding passes for the lead of an open commission", r)

# ------------------------------------------------------------------ specialist publication (#265)
# A specialist publishes the workspace it created under the same commission, to its own lab/* branch; the lead's
# route is unchanged. Workspace metadata is written directly (no foundation here) and git is a stub, so what is
# tested is the permission, before anything is committed.
check(svc("/commission/participant", {"commission": "B9-A01", "role": "formalizer"}).get("participant_id") == "formalizer-1",
      "setup: formalizer-1 issued")
check(svc("/commission/participant", {"commission": "B9-A01", "role": "critic"}).get("participant_id") == "critic-1",
      "setup: critic-1 issued")


def meta(ws, commission, participant, branch=None, kind=None):
    m = {"ws": ws, "branch": branch or f"lab/{ws}", "build_id": "b-x", "commission": commission,
         "created_by_participant": participant, "foundation": "f", "release": "1.0.1"}
    if kind:
        m["kind"] = kind
    C.ws_meta_path(ws).parent.mkdir(parents=True, exist_ok=True)
    C.ws_meta_path(ws).write_text(json.dumps(m))


meta("formal-mine", "B9-A01", "formalizer-1")
meta("critic-theirs", "B9-A01", "critic-1")
meta("formal-other-com", "B9-A02", "formalizer-1")
meta("formal-informal", None, None)
meta("formal-rel-branch", "B9-A01", "formalizer-1", branch="release/1.0.2")
meta("formal-release-ws", "B9-A01", "formalizer-1", branch="candidate/x", kind="release")
calls = []
real_git, real_get = C.git, C.get_ws
C.git = lambda ws, *a, **k: (calls.append((ws, a)), "Research/X.lean\0" if a[:1] == ("diff",) else "c0ffee\n")[1]
C.get_ws = lambda ws: json.loads(C.ws_meta_path(ws).read_text())
r = run(A.op_publish("formal-mine", "B9-A01", "formalizer-1", push=False))
check(r[0] == "ok" and r[1]["committed"] and r[1]["branch"] == "lab/formal-mine",
      "a specialist publishes its own workspace under the same commission, on its own lab/* branch", r)
msg = next((a[-1] for w, a in calls if a and a[-1:] and "Cascade-Lab-Participant" in str(a[-1])), "")
check("Cascade-Lab-Commission: B9-A01" in msg and "Cascade-Lab-Participant: formalizer-1" in msg,
      "the commit names the commission and the specialist", msg)
n = len(calls)
r = run(A.op_publish("critic-theirs", "B9-A01", "formalizer-1", push=False))
check(r[0] == "Forbidden" and "may publish only a workspace it created" in r[1] and len(calls) == n,
      "another participant's workspace is refused before anything is committed", r)
r = run(A.op_publish("formal-other-com", "B9-A01", "formalizer-1", push=False))
check(r[0] == "Forbidden", "its own workspace from another commission is refused", r)
r = run(A.op_publish("formal-informal", "B9-A01", "formalizer-1", push=False))
check(r[0] == "Forbidden", "an informal workspace is the lead's to publish", r)
r = run(A.op_publish("formal-rel-branch", "B9-A01", "formalizer-1", push=False))
check(r[0] == "Forbidden" and "lab/*" in r[1], "a specialist can't publish to a release/* destination", r)
r = run(A.op_publish("formal-release-ws", "B9-A01", "formalizer-1", push=False))
check(r[0] != "ok" and "release_publish" in r[1], "a release workspace is refused (release_publish only)", r)
r = run(A.op_publish("critic-theirs", "B9-A01", "lead", push=False))
check(r[0] == "ok" and r[1]["committed"], "the lead still publishes any workspace of the commission", r)
r = run(A.op_publish("formal-rel-branch", "B9-A01", "lead", push=False))
check(r[0] == "ok", "the lead's route to other branches is unchanged", r)
C.git, C.get_ws = real_git, real_get

# informal work (the Owner, 4 Dec): no commission, provenance from the connection
r = run(A.op_bank_draw(2, None, None, request_id="bind-informal-01"))
check(r[0] == "Unbound" and "commission: required" in r[1], "a draw still needs a commission", r)
r = run(A.op_publish("no-such-ws", None, None))
check(r[0] == "Unbound", "publishing still needs a commission", r)
r = run(A.op_bank_open("SYN-0", "rereading", request_id="inf-open-0001"))
check(r[0] == "ok" and r[1].get("excluded_from", "").startswith("history only"),
      "opening a case in conversation works, kept as history (CascadeLab 1.2.1: it excludes nothing)", r)
r = run(A.op_bank_find("synthetic situation", limit=2))
check(r[0] == "ok" and r[1].get("results") and r[1].get("excluded_from", "").startswith("history only"),
      "a reference search in conversation lists cases, kept as history", r)
try:
    r = run(A.op_ws_create(C.RESEARCH_SLOT))
except Exception as e:  # noqa: BLE001 - no foundation in this test: getting past the binding is the point
    r = (type(e).__name__, str(e))
check(r[0] != "Unbound", "a workspace can be created informally (stops here only for lack of a foundation)", r)
r = run(A.L.op_register(A.me(), "question", {"question": "x"}, "B9-A01", "critic-4"))
check(r[0] == "Unbound", "library_register with an unissued participant is refused before the library is asked", r)

# ------------------------------------------------------------------ what the ledger says of a draw offered as evidence
r = run(A.op_bank_draw(2, "B9-A01", "banker-1", request_id="gate-draw-0001"))
check(r[0] == "ok", "setup: a synthetic draw under B9-A01", r)
r = run(A.op_bank_close("gate-draw-0001", "completed", "B9-A01", "banker-1"))
check(r[0] == "ok", "setup: closed as completed", r)
r = run(A.verified_evidence(["gate-draw-0001", "bind-draw-0001", "no-such-draw-01"]))
ev = {e["request_id"]: e for e in r[1]} if r[0] == "ok" else {}
check(ev.get("gate-draw-0001", {}).get("kind") == "closed-draw" and ev["gate-draw-0001"]["commission"] == "B9-A01",
      "the ledger shows a completed draw under B9-A01", r)
check(ev.get("bind-draw-0001", {}).get("rejected") and ev.get("no-such-draw-01", {}).get("rejected"),
      "an unclosed draw and an unknown id don't qualify", r)
# ------------------------------------------------------------------ role rules over the gateway: the Owner connection
PLAIN = C.Principal("t11111111", "oauth:Claude", ["memory", "bank", "lean", "library"])
OWNER = C.Principal("t22222222", "oauth:owner:Claude", ["memory", "bank", "lean", "library"], True)
A.PRINCIPAL.set(C.Principal("t00000000", "binding-test", ["admin"]))

(root / "gw").mkdir(exist_ok=True)
tid, secret = C.create_token("owner-probe", ["memory"], owner=True)
p = C.authenticate(f"Bearer {secret}")
check(p and p.owner and p.is_owner, "a token created with owner=True authenticates as the Owner")
tid2, secret2 = C.create_token("plain-probe", ["memory"])
p2 = C.authenticate(f"Bearer {secret2}")
check(p2 and not p2.is_owner, "an ordinary token is not the Owner")
from cascade_gateway import oauth as O  # noqa: E402
code = O.new_connect_code(5, owner=True)
d = O._load()
check(any(v.get("owner") for v in d["connect_codes"].values()), "connect-code --owner marks its code")
resp = O._issue(d, {"client_name": "Claude", "client_id": "cid-1"}, ["memory"], owner=True)
acc = json.loads(resp.body)["access_token"]
pa = C.authenticate(f"Bearer {acc}")
check(pa and pa.is_owner and pa.name.startswith("oauth:owner:"), "an Owner connection's access tokens carry Owner rights",
      pa)
check(any(v.get("owner") for v in d["refresh"].values()), "and so does its refresh token (rotation keeps it)")

# ------------------------------------------------------------------ a stopped commission refuses its lead only
check(svc("/commission/state", {"commission": "B9-A01", "state": "stopped", "reason": "lead compacted"})["ok"],
      "setup: B9-A01 stopped")
r = run(A.op_bank_draw(2, "B9-A01", "lead", request_id="bind-lead-0002"))
check(r[0] == "Unbound" and "is stopped" in r[1], "stopped: the lead can't draw", r)
r = run(A.op_file_write("no-such-ws", "x.md", "x", "B9-A01", "lead"))
check(r[0] == "Unbound" and "is stopped" in r[1], "stopped: the lead can't write files", r)
r = run(A.op_bank_close("bind-draw-0001", "withdrawn", "B9-A01", "banker-1"))
check(r[0] == "ok" and r[1].get("ok", True), "stopped: the running banker closes its batch", r)
r = run(A.commission_status("B9-A01"))
check(r[0] == "ok" and r[1] == {"commission": {"id": "B9-A01", "state": "stopped"}}, "its status is its number and its state", r)

check(svc("/commission/state", {"commission": "B9-A01", "state": "closed", "reason": "done"})["ok"],
      "service: closing needs no Owner flag (Owner, 19 Dec 2026)")
r = run(A.op_bank_flag("case-x", "wording", "B9-A01", "banker-1"))
check(r[0] == "Unbound" and "is closed" in r[1], "closed: even a specialist is refused", r)

# ------------------------------------------------------------------ commission_close: leads and successors (MCP)
check("commission_close" in tools, "commission_close is an MCP tool")
check(svc("/commission/open", {"commission": "B9-A03", "text": "# Close test"})["ok"], "setup: commission B9-A03 open")
A.PRINCIPAL.set(PLAIN)
for who in ("lead", "critic-7", None):
    r = run(A.commission_amend("B9-A03", "# PLANTED", who))
    check(r[0] != "ok" and "commissioner" in str(r), f"{who or 'a call that says nothing'} does not amend a brief", r)
r = run(A.commission_amend("B9-A03", "# Close test, restated", "owner", request_id="b9a03-amend-0001", revisions=["a" * 40]))
s = run(A.commission_status("B9-A03", "lead"))
check(r[0] == "ok" and "restated" in s[1].get("brief", "") and s[1]["commission"]["revisions"] == ["a" * 40] and "commission_amend" in tools and "commission_amend" in A.REST,
      "commission_amend replaces the brief, over MCP and REST", (r, s))
check([(p["id"], "last_call" in p) for p in s[1]["participants"]] == [("lead", True)], "its participants, each with when it last called", s)
for who in (None, "critic-7"):
    s = run(A.commission_status("B9-A03", who))
    check(s[0] == "ok" and "participants" not in s[1], f"but not to a caller that gives {who or 'no participant id'}", s)
A.R.COMMISSIONING = {PLAIN.name}
r = [run(A.commission_amend("B9-A03", "# From the commissioning chat", x)) for x in (None, "lead")]
check([x[0] == "ok" for x in r] == [True, False], "a connection named for commissioning amends as itself, and not as a lead", r)
A.R.COMMISSIONING = set()
r = run(A.commission_stop("B9-A03"))
check(r[0] == "ok" and r[1].get("state") == "stopped", "commission_stop works for an ordinary connection", r)
r = run(A.commission_amend("B9-A03", "# Late", "owner"))
check(r[0] != "ok" and "stopped" in str(r), "a stopped commission's brief is not amended", r)
r = run(A.commission_close("B9-A03", request_id="b9a03-close-0001"))
check(r[0] == "ok" and r[1].get("state") == "closed", "commission_close: an ordinary connection closes", r)
r = [run(A.commission_close("B9-A03", reopen=True, participant_id=x)) for x in (None, "lead")]
check(all(x[0] != "ok" and "commissioner" in str(x) for x in r), "commission_close(reopen): not for a lead, nor for a call that says nothing", r)
r = run(A.commission_close("B9-A03", reopen=True, participant_id="owner", request_id="b9a03-reopen-0001"))
check(r[0] == "ok" and r[1].get("state") == "open", "but for the commissioner", r)
A.PRINCIPAL.set(OWNER)
r = run(A.commission_close("B9-A03", request_id="b9a03-close-0002"))
check(r[0] == "ok" and r[1].get("state") == "closed", "commission_close: the Owner's connection closes", r)
A.PRINCIPAL.set(PLAIN)
r = run(A.commission_stop("B9-A03"))
check(r[0] != "ok" and "only the Owner reopens" in str(r), "closed by the Owner: a non-Owner can't move it back", r)
r = run(A.commission_close("B9-A03", reopen=True, participant_id="owner"))
check(r[0] != "ok" and "only the Owner reopens" in str(r), "closed by the Owner: reopen refused for an ordinary connection", r)
A.PRINCIPAL.set(OWNER)
r = run(A.commission_close("B9-A03", reopen=True, participant_id="owner", request_id="b9a03-reopen-0002"))
check(r[0] == "ok" and r[1].get("state") == "open", "commission_close(reopen): the Owner reopens", r)
A.PRINCIPAL.set(C.Principal("t00000000", "binding-test", ["admin"]))

rsrv.shutdown(); rsrv.server_close(); os.unlink(RS.SOCK)
bank.terminate(); bank.wait(10)
r = run(A.op_bank_flag("case-x", "wording", "B9-A02", "lead"))
check(r[0] != "ok", "with the registry down, a write fails closed", r)
print(f"\n{passed} passed, {failed} failed  ({root})")
sys.exit(1 if failed else 0)
