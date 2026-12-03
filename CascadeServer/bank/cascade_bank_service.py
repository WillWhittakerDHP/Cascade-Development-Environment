#!/usr/bin/env python3
"""Cascade case-bank sampling service.

Runs as cascade-bank, the only identity that can read the protected population, the authoritative working
directory (ledger + sampler state) or the bank's credentials. Listens on a Unix socket that only the gateway's
group can open; it has no TCP listener. Every selection, opening, closing and reader packet is performed by
CascadeLab's portable-ledger workflow around the ORIGINAL Gen 9 sampler — this service only orchestrates it.

A draw is durable and idempotent by request id: the request is recorded before work starts; each stage is
checked against the ledger itself (preregistered → selected → opened → packet), so a retry after an interrupted
call or a restart resumes and never draws a second batch. Reusing an id with different parameters is refused.
Requests are serialized (one ledger writer), and CascadeLab's own .ledger.lock still applies.

Endpoints (JSON over HTTP/1.1 on the socket): GET /status, POST /draw, POST /close, POST /checkpoint
"""
import hashlib, json, os, re, socketserver, sys, threading, time, traceback
from http.server import BaseHTTPRequestHandler
from pathlib import Path

BANK = Path(os.environ.get("CASCADE_BANK_ROOT", "/srv/cascade-bank"))
LAB = Path(os.environ.get("CASCADE_BANK_LAB", "/opt/cascade/bank-lab"))
SOCK = os.environ.get("CASCADE_BANK_SOCKET", "/run/cascade-bank/bank.sock")
WD, REQ, PKT = BANK / "wd", BANK / "requests", BANK / "packets"
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{5,63}$")
NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9 ._:/-]{0,79}$")
DEFAULT_QUESTIONS = [
    "What does this record establish, in its own words?",
    "What does it rule out, if anything?",
    "What does it leave open, or not address?",
]
sys.path.insert(0, str(LAB))
from cascadelab.bank import workflow as W  # noqa: E402

LOCK = threading.Lock()


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"))


def atomic(path, obj):
    tmp = path.with_suffix(".tmp")
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1)
        f.flush(); os.fsync(f.fileno())
    os.replace(tmp, path)


class Bad(Exception):
    code = 400


class Conflict(Bad):
    code = 409


def ledger_state():
    L = W._ledger(WD)
    return L, W.state(L)


def validate_draw(b):
    rid = b.get("request_id", "")
    if not ID_RE.match(rid):
        raise Bad("request_id must be 6-64 characters [A-Za-z0-9._-]")
    fam = b.get("families", 5)
    if not isinstance(fam, int) or not 1 <= fam <= 12:
        raise Bad("families must be an integer 1..12")
    for k in ("commission", "participant_id", "purpose"):
        if not isinstance(b.get(k), str) or not NAME_RE.match(b[k]):
            raise Bad(f"{k} is required (1-80 plain characters)")
    if b.get("role", "investigator") not in W.ROLES:
        raise Bad(f"role must be one of {W.ROLES}")
    if b.get("kind", "evaluation") not in ("evaluation", "discovery"):
        raise Bad("kind must be evaluation or discovery")
    q = b.get("questions") or DEFAULT_QUESTIONS
    if not (isinstance(q, list) and 0 < len(q) <= 20 and all(isinstance(x, str) and 0 < len(x) <= 500 for x in q)):
        raise Bad("questions must be 1-20 neutral strings")
    for k in ("claim", "scope", "counterexample_criterion"):
        if k in b and (not isinstance(b[k], str) or len(b[k]) > 4000):
            raise Bad(f"{k} must be text up to 4000 characters")
    return rid, {"families": fam, "commission": b["commission"], "participant_id": b["participant_id"],
                 "purpose": b["purpose"], "role": b.get("role", "investigator"), "kind": b.get("kind", "evaluation"),
                 "questions": q, "label": b.get("label", "domains"),
                 "claim": b.get("claim", "(exploratory draw: no frozen claim supplied)"),
                 "scope": b.get("scope", "as described by the purpose"),
                 "counterexample_criterion": b.get("counterexample_criterion", "not stated (exploratory)"),
                 "allow_exploratory_discovery": bool(b.get("allow_exploratory_discovery", False))}


def draw(body):
    rid, p = validate_draw(body)
    fp = hashlib.sha256(canon(p).encode()).hexdigest()
    REQ.mkdir(exist_ok=True); PKT.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if rec and rec["fingerprint"] != fp:
        raise Conflict("request_id already used with different parameters; use a new id")
    if rec and rec.get("stage") == "complete":
        return dict(rec["result"], replayed=True)
    if not rec:
        rec = {"request_id": rid, "fingerprint": fp, "params": p, "accepted_at": now(), "stage": "accepted"}
        atomic(rf, rec)
    batch = prereg = rid
    _, s = ledger_state()
    if prereg not in s["preregistrations"]:
        rule = W.rule_template(WD, families=p["families"], label=p["label"], seed=rid)
        rule.pop("lab_rule_template", None)
        reg = {"prereg_id": prereg, "batch_id": batch, "claim": p["claim"], "scope": p["scope"],
               "candidate_sha256": hashlib.sha256(p["claim"].encode()).hexdigest(),
               "counterexample_criterion": p["counterexample_criterion"], "rule": rule, "seed": rid,
               "kind": p["kind"], "commission": p["commission"], "role": p["role"],
               "participant_id": p["participant_id"], "purpose": p["purpose"], "requested_via": "cascade-bank-service"}
        pf = REQ / f"{rid}.prereg.json"
        pf.write_text(json.dumps(reg, indent=1))
        W.preregister(WD, pf)
        rec["stage"] = "preregistered"; atomic(rf, rec)
    _, s = ledger_state()
    if batch not in s["selections"]:
        r = W.select(WD, prereg, allow_exploratory_discovery=p["allow_exploratory_discovery"])
        if r.get("exit") != 0:
            rec["stage"] = "selection-failed"; rec["error"] = r.get("stderr", "")[-800:]; atomic(rf, rec)
            raise Bad("the sampler could not satisfy this request (recorded in the ledger): " + rec["error"][-300:])
        rec["stage"] = "selected"; atomic(rf, rec)
    _, s = ledger_state()
    if batch not in s["openings"]:
        r = W.open_batch(WD, batch, p["participant_id"])
        if r.get("exit") != 0:
            raise Bad("opening failed (recorded): " + str(r.get("stderr"))[-300:])
        rec["stage"] = "opened"; atomic(rf, rec)
    out = PKT / rid
    pkt = out / f"reader_packet_{batch}_{p['participant_id']}.json"
    if not pkt.exists():
        qf = REQ / f"{rid}.questions.json"
        qf.write_text(json.dumps({"questions": p["questions"]}))
        W.reader_packet(WD, batch, qf, p["participant_id"], out)
    L, s = ledger_state()
    sel = s["selections"][batch]
    packet = json.loads(pkt.read_text())
    result = {"request_id": rid, "batch": batch, "packet": packet,
              "provenance": {"label": sel.get("label"), "kind": sel.get("kind"),
                             "selected_case_ids": [r["id"] for r in packet["records"]],
                             "ledger_head": W.head(L), "ledger_seq": L["events"][-1]["seq"],
                             "unresolved_history": [u["item"] for u in W.unresolved(L)],
                             "ledger_kind": L.get("kind"),
                             "qualification": "Labels are never 'fresh' or 'unseen'. Missing history is not evidence "
                                              "that a case is unseen; establish claim-relative independence by "
                                              "evidence for the specific claim."},
              "replayed": False}
    rec.update(stage="complete", completed_at=now(), result=result); atomic(rf, rec)
    return result


def close(body):
    batch, outcome, part = body.get("batch", ""), body.get("outcome", ""), body.get("participant_id", "")
    if not ID_RE.match(batch) or not NAME_RE.match(outcome or "") or not NAME_RE.match(part or ""):
        raise Bad("batch, outcome and participant_id are required")
    _, s = ledger_state()
    if batch in s["closings"]:
        return {"batch": batch, "closed": True, "replayed": True}
    r = W.close_batch(WD, batch, outcome, part)
    return {"batch": batch, "closed": r.get("exit") == 0, "stderr": r.get("stderr", "")[-300:]}


def status():
    st = W.status(WD)
    st.pop("cases", None)
    L, _ = ledger_state()
    return {"service": "cascade-bank", "ledger_kind": L.get("kind"), "head": W.head(L),
            "events": len(L["events"]), "status": st}


class Handler(BaseHTTPRequestHandler):
    server_version = "cascade-bank/1"

    def log_message(self, fmt, *a):
        sys.stderr.write("bank %s\n" % (fmt % a))

    def reply(self, code, obj):
        raw = json.dumps(obj, ensure_ascii=False, default=str).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def handle_one(self, fn):
        try:
            with LOCK:
                self.reply(200, {"ok": True, **fn()})
        except Bad as e:
            self.reply(e.code, {"ok": False, "error": str(e)})
        except SystemExit as e:   # CascadeLab refusals are SystemExit with a message
            self.reply(422, {"ok": False, "error": str(e)[-1500:]})
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})

    def body(self):
        n = int(self.headers.get("Content-Length") or 0)
        if n > 64_000:
            raise Bad("request too large")
        return json.loads(self.rfile.read(n) or b"{}")

    def do_GET(self):
        if self.path == "/status":
            return self.handle_one(status)
        self.reply(404, {"ok": False, "error": "not found"})

    def do_POST(self):
        try:
            b = self.body()
        except (ValueError, Bad) as e:
            return self.reply(400, {"ok": False, "error": str(e)})
        routes = {"/draw": lambda: draw(b), "/close": lambda: close(b),
                  "/checkpoint": lambda: {"head": W.head(W._ledger(WD))}}
        if self.path in routes:
            return self.handle_one(routes[self.path])
        self.reply(404, {"ok": False, "error": "not found"})


class Server(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True


def main():
    if not (WD / "LEDGER.json").exists():
        sys.exit(f"no bank working directory at {WD} (initialize or restore it first)")
    if os.path.exists(SOCK):
        os.unlink(SOCK)
    srv = Server(SOCK, Handler)
    os.chmod(SOCK, 0o660)  # group = cascade-bankclient via the runtime directory's setgid/Group=
    print(f"cascade-bank listening on {SOCK}; ledger {status()['head']}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
