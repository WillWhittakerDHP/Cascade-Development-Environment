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

Endpoints (JSON over HTTP/1.1 on the socket): GET /status; POST /draw, /add, /open, /note, /flag, /retire, /close,
/exposure, /brief, /checkpoint, and (CascadeLab 1.2.0) /seal, /answers, /unseal, /amend, /find. The living-bank
operations are CascadeLab's (cascadelab/bank/living.py, sealed.py, shelf.py).

Refusals name the field and the rule it broke ("commission: required, …").
"""
import hashlib, json, os, re, socketserver, sys, threading, time, traceback
from http.server import BaseHTTPRequestHandler
from pathlib import Path

BANK = Path(os.environ.get("CASCADE_BANK_ROOT", "/srv/cascade-bank"))
LAB = Path(os.environ.get("CASCADE_BANK_LAB", "/opt/cascade/bank-lab"))
SOCK = os.environ.get("CASCADE_BANK_SOCKET", "/run/cascade-bank/bank.sock")
WD, REQ = BANK / "wd", BANK / "requests"
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{5,63}$")
NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9 ._:/-]{0,79}$")
DEFAULT_QUESTIONS = [
    "What does this record establish, in its own words?",
    "What does it rule out, if anything?",
    "What does it leave open, or not address?",
]
sys.path.insert(0, str(LAB))
from cascadelab.bank import workflow as W, living as LV  # noqa: E402
try:                                    # CascadeLab 1.2.0: sealed claims and the reference shelf
    from cascadelab.bank import sealed as SE, shelf as SH  # noqa: E402
except ImportError:                     # an older Lab behind this service: those endpoints refuse
    SE = SH = None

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
        raise Bad(f"request_id must be 6-64 characters, starting with a letter or digit, then [A-Za-z0-9._-] (got {rid!r:.100})")
    fam = b.get("families", 5)
    if not isinstance(fam, int) or not 1 <= fam <= 12:
        raise Bad("families must be an integer 1..12")
    for k in ("commission", "participant_id"):
        name(b, k)
    text(b, "purpose", 300)
    seal_id = b.get("seal_id")
    if seal_id is not None:
        need_lab("seal_id")
        if not isinstance(seal_id, str) or not SE.SEAL_RE.match(seal_id):
            raise Bad(f"seal_id: the id bank_seal returned, 'seal-' + 16 hex digits (got {seal_id!r:.100})")
        if b.get("claim") is not None:
            raise Bad("claim: omit it on a sealed draw (seal_id): the bank holds the claim")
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
                 "claim": None if seal_id else b.get("claim", "(exploratory draw: no frozen claim supplied)"),
                 "scope": b.get("scope", "as described by the purpose"),
                 "counterexample_criterion": b.get("counterexample_criterion", "not stated (exploratory)"),
                 "allow_exploratory_discovery": bool(b.get("allow_exploratory_discovery", False)),
                 **({"seal_id": seal_id} if seal_id else {})}


def idempotent(op, rid, params, fn):
    """Record the request before acting; replay the stored result for a repeated id; refuse a reused id with
    different parameters. Each operation is itself resumable against the ledger."""
    if not ID_RE.match(rid or ""):
        raise Bad(f"request_id must be 6-64 characters, starting with a letter or digit, then [A-Za-z0-9._-] (got {rid!r:.100})")
    fp = hashlib.sha256(canon({"op": op, **params}).encode()).hexdigest()
    REQ.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if rec and rec["fingerprint"] != fp:
        raise Conflict("request_id already used with different parameters; use a new id")
    if rec and rec.get("stage") == "complete":
        return dict(rec["result"], replayed=True)
    if not rec:
        rec = {"request_id": rid, "op": op, "fingerprint": fp, "params": params, "accepted_at": now(), "stage": "accepted"}
        atomic(rf, rec)
    result = fn()
    rec.update(stage="complete", completed_at=now(), result=result)
    atomic(rf, rec)
    return dict(result, replayed=False)


def draw(body):
    rid, p = validate_draw(body)
    return idempotent("draw", rid, p, lambda: LV.draw(
        WD, rid, p["families"], p["participant_id"], p["commission"], p["purpose"], role=p["role"], kind=p["kind"],
        claim=p["claim"], scope=p["scope"], counterexample_criterion=p["counterexample_criterion"],
        questions=p["questions"], label=p["label"], allow_exploratory_discovery=p["allow_exploratory_discovery"],
        **({"seal_id": p["seal_id"]} if p.get("seal_id") else {})))


def name(b, k):
    v = b.get(k)
    if not isinstance(v, str) or not NAME_RE.match(v):
        raise Bad(f"{k}: required, 1-80 characters, starting with a letter or digit, then letters, digits, spaces "
                  f"or . _ : / - (got {v!r:.100})")
    return v


def need_lab(field):
    if SE is None:
        raise Bad(f"{field}: this bank runs a CascadeLab without sealed claims and the reference shelf (needs 1.2.0)")


def text(b, k, n=4000, required=True):
    v = b.get(k)
    if v is None and not required:
        return None
    if not isinstance(v, str) or not v.strip() or len(v) > n:
        raise Bad(f"{k}: required, text of 1-{n} characters (got {type(v).__name__})")
    return v


def add(body):
    case = body.get("case")
    if not isinstance(case, dict):
        raise Bad('"case" must be a JSON object (see /brief)')
    part = text(body, "participant_id", 80)
    return idempotent("add", body.get("request_id", ""), {"case": case, "participant_id": part},
                      lambda: LV.add(WD, case, part))


def open_(body):
    cid, part, reason = text(body, "case_id", 80), text(body, "participant_id", 80), text(body, "reason", 1000)
    com, pur = name(body, "commission"), text(body, "purpose", 300, False)   # 1.2.0: commission required
    return idempotent("open", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "reason": reason,
                                                           "commission": com, "purpose": pur},
                      lambda: LV.open_case(WD, cid, part, reason, com, pur))


def note(body):
    cid, part = text(body, "case_id", 80), text(body, "participant_id", 80)
    com, pur, ref = text(body, "commission", 80), text(body, "purpose", 300), text(body, "reference", 500, False)
    return idempotent("note", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "commission": com,
                                                           "purpose": pur, "reference": ref},
                      lambda: LV.note_use(WD, cid, part, com, pur, ref))


def flag(body):
    cid, part, t = text(body, "case_id", 80), text(body, "participant_id", 80), text(body, "text")
    return idempotent("flag", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "text": t},
                      lambda: LV.flag(WD, cid, part, t))


def retire(body):
    cid, part, why = text(body, "case_id", 80), text(body, "participant_id", 80), text(body, "reason")
    return idempotent("retire", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "reason": why},
                      lambda: LV.retire(WD, cid, part, why))


# ----------------------------------------------------------------- 1.2.0: sealed claims and the reference shelf

def seal(body):
    need_lab("claim")
    rid = body.get("request_id", "")
    com, by = name(body, "commission"), name(body, "sealed_by")
    claim = text(body, "claim", SE.MAX_CLAIM)
    # the request record keeps the claim's digest, never its text
    return idempotent("seal", rid, {"commission": com, "sealed_by": by,
                                    "claim_sha256": hashlib.sha256(claim.encode()).hexdigest()},
                      lambda: SE.seal(WD, com, claim, by, seal_id=SE.seal_id_for(rid)))


def draw_id(body, k="request_id"):
    v = body.get(k, "")
    if not isinstance(v, str) or not ID_RE.match(v):
        raise Bad(f"{k}: the draw's request id, 6-64 characters of [A-Za-z0-9._-], starting with a letter or digit "
                  f"(got {v!r:.100})")
    return v


def answers(body):
    need_lab("answers")
    rid, part = draw_id(body), name(body, "participant_id")
    a = body.get("answers")
    if not isinstance(a, (str, list, dict)) or not a:
        raise Bad("answers: required, text, a list or an object (not empty)")
    return SE.register_answers(WD, rid, a, part)          # replays identical answers; refuses different ones


def unseal(body):
    need_lab("seal_id")
    sid, rid, part = body.get("seal_id", ""), draw_id(body), name(body, "participant_id")
    if not isinstance(sid, str) or not SE.SEAL_RE.match(sid):
        raise Bad(f"seal_id: the id bank_seal returned, 'seal-' + 16 hex digits (got {sid!r:.100})")
    return SE.unseal(WD, sid, rid, part)                  # every unsealing is recorded (no replay cache)


def amend(body):
    need_lab("note")
    rid, part, n = draw_id(body), name(body, "participant_id"), text(body, "note", SE.MAX_NOTE)
    return SE.amend(WD, rid, n, part)


def find(body):
    need_lab("topic")
    topic, com, part = text(body, "topic", 300), name(body, "commission"), name(body, "participant_id")
    pur = text(body, "purpose", 300)
    lim = body.get("limit", 10)
    if not isinstance(lim, int) or isinstance(lim, bool) or not 1 <= lim <= SH.MAX_RESULTS:
        raise Bad(f"limit: an integer 1-{SH.MAX_RESULTS} (got {lim!r:.40})")
    return SH.find(WD, topic, com, part, pur, lim)


def retrieve(body):
    rid = body.get("request_id", "")
    if not ID_RE.match(rid):
        raise Bad("request_id required")
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if not rec or rec.get("op", "draw") != "draw" or rec.get("stage") != "complete":
        raise Bad("no completed draw with that request id")
    return dict(rec["result"], retrieved=True, accepted_at=rec["accepted_at"], completed_at=rec.get("completed_at"))


def provenance(body):
    b = body.get("batch", "")
    if not ID_RE.match(b):
        raise Bad("batch (request id) required")
    L = W._ledger(WD)
    sid = W.state(L)["seal_links"].get(b) if SE else None
    keep = []
    for pos, e in (W.positioned(L) if SE else [((e["seq"],), e) for e in L["events"]]):
        if e.get("batch") == b or e.get("batch_id") == b or e.get("prereg_id") == b or (sid and e.get("seal_id") == sid):
            keep.append(dict({k: v for k, v in e.items() if k not in ("stdout", "stderr", "branch_events")},
                             **({"position": list(pos)} if len(pos) > 1 else {})))
    if not keep:
        raise Bad("batch: no ledger events for that request id")
    rule = WD / "working" / f"rule_{b}.json"
    out = {"batch": b, "events": keep, "rule": json.loads(rule.read_text()) if rule.exists() else None,
           "ledger_head": W.head(L), "unresolved_history": [u["item"] for u in W.unresolved(L)]}
    if sid:
        out["sealed_order"] = SE.seal_order(L, b)
    return out


def exposure(body):
    ids = body.get("ids") or []
    if not isinstance(ids, list) or len(ids) > 200 or not all(isinstance(x, str) for x in ids):
        raise Bad("ids: a list of up to 200 case IDs or families")
    r = LV.exposure(WD, ids)
    if not ids:   # whole-bank summary: counts, not every case
        cs = r.pop("cases")
        r["summary"] = {"cases": len(cs), "drawable": sum(v["drawable"] for v in cs.values()),
                        "retired": sum(v["use"] == "retired" for v in cs.values()),
                        "superseded": sum(bool(v["superseded_by"]) for v in cs.values()),
                        "with_known_uses": sum(v["known_uses"] > 0 for v in cs.values()),
                        "flagged": sum(bool(v["flags"]) for v in cs.values()),
                        "families": len({v["family"] for v in cs.values()})}
        if cs and "exposure_by_kind" in next(iter(cs.values())):      # CascadeLab 1.2.0
            r["summary"].update({f"with_{k}_exposure": sum(bool(v["exposure_by_kind"][k]) for v in cs.values())
                                 for k in ("reference", "evaluation", "global")})
    return r


def close(body):
    batch, outcome, part = body.get("batch", ""), body.get("outcome", ""), body.get("participant_id", "")
    if not ID_RE.match(batch):
        raise Bad(f"batch must be the draw's request id: 6-64 characters of [A-Za-z0-9._-], starting with a letter or "
                  f"digit (got {batch!r:.100})")
    if not NAME_RE.match(part or ""):
        raise Bad(f"participant_id: 1-80 characters, starting with a letter or digit, then letters, digits, spaces "
                  f"or . _ : / - (got {part!r:.100})")
    if outcome not in ("completed", "failed", "withdrawn"):
        raise Bad(f"outcome: exactly one of completed, failed, withdrawn (got {outcome!r:.100}); put free text in note")
    note = text(body, "note", 2000, required=False) if (body.get("note") or "").strip() else None
    _, s = ledger_state()
    if batch in s["closings"]:
        return {"batch": batch, "closed": True, "replayed": True}
    if batch not in s["selections"]:
        raise Bad(f"batch: no drawn batch {batch!r} in the ledger")
    if outcome != "withdrawn" and batch not in s["openings"]:
        raise Bad(f"outcome: {outcome} needs an opened batch; {batch} was never opened (use withdrawn)")
    r = W.close_batch(WD, batch, outcome, part, note=note or None)
    if r.get("exit") != 0:
        raise Bad("close refused by the sampler: " + r.get("stderr", "")[-300:])
    return {"batch": batch, "closed": True, "outcome": outcome}


# ------------------------------------------------------------------ protected-text check (the gateway's exits)
# Does a text share runs of RUN consecutive words with any case narrative (original or added)? Answers yes/no and a
# count only; never returns, logs or hints at bank text. The index is hashes of word runs, rebuilt when the ledger
# head moves (cases are added).
RUN, MIN_RUNS, MAX_CHECK = 10, 2, 2_000_000
_PT = {"head": None, "runs": frozenset()}
WORD = re.compile(r"[a-z0-9']+")


def _runs(text):
    w = WORD.findall(text.lower())
    return {hash(" ".join(w[i:i + RUN])) for i in range(len(w) - RUN + 1)}


def _narratives(collection):
    """Exactly the case narratives (each case's `original`), not references, batch notes or other bookkeeping."""
    return [c["original"] for c in collection.get("cases", []) if isinstance(c, dict) and isinstance(c.get("original"), str)]


def _protected_index():
    head = W.head(W._ledger(WD))
    if _PT["head"] != head:
        texts = []
        for f in (WD / "working" / "collection.json", WD / "original" / "collection.json"):
            try:
                texts += _narratives(json.loads(f.read_text()))
            except (OSError, ValueError):
                continue
        runs = set()
        for t in texts:
            runs |= _runs(t)
        _PT.update(head=head, runs=frozenset(runs), texts=len(texts))
    return _PT


def contains_protected(body):
    t = body.get("text")
    if not isinstance(t, str):
        raise Bad("text: required (a string)")
    if len(t) > MAX_CHECK:
        raise Bad(f"text: at most {MAX_CHECK} characters per check")
    ix = _protected_index()
    n = len(_runs(t) & ix["runs"])
    return {"protected": n >= MIN_RUNS, "matched_runs": n, "run_words": RUN, "threshold": MIN_RUNS}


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
        routes = {"/draw": lambda: draw(b), "/close": lambda: close(b), "/add": lambda: add(b),
                  "/open": lambda: open_(b), "/note": lambda: note(b), "/flag": lambda: flag(b),
                  "/retire": lambda: retire(b), "/exposure": lambda: exposure(b), "/brief": LV.brief,
                  "/retrieve": lambda: retrieve(b), "/provenance": lambda: provenance(b),
                  "/checkpoint": lambda: {"head": W.head(W._ledger(WD))},
                  "/seal": lambda: seal(b), "/answers": lambda: answers(b), "/unseal": lambda: unseal(b),
                  "/amend": lambda: amend(b), "/find": lambda: find(b),
                  "/contains_protected": lambda: contains_protected(b)}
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
