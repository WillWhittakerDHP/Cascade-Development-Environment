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
/exposure, /brief, /checkpoint, and (CascadeLab 1.2.0) /seal, /answers, /unseal, /amend, /find, and (1.13.0)
/catalogue (1.14.1: also the original population's documents), /casebook. The living-bank operations are CascadeLab's (cascadelab/bank/living.py, sealed.py, shelf.py,
casebooks.py).

Refusals name the field and the rule it broke ("commission: required, …").
"""
import hashlib, inspect, json, os, re, socketserver, sys, threading, time, traceback
from http.server import BaseHTTPRequestHandler
from pathlib import Path

BANK = Path(os.environ.get("CASCADE_BANK_ROOT", "/srv/cascade-bank"))
LAB = Path(os.environ.get("CASCADE_BANK_LAB", "/opt/cascade/bank-lab"))
SOCK = os.environ.get("CASCADE_BANK_SOCKET", "/run/cascade-bank/bank.sock")
WD, REQ = BANK / "wd", BANK / "requests"
ID_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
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
try:                                    # CascadeLab 1.13.0: casebooks and surveys
    from cascadelab.bank import casebooks as CB, surveys as SV  # noqa: E402
except ImportError:
    CB = SV = None
CASEBOOK_RE = re.compile(r"^[a-z][a-z0-9-]{1,47}$")

LOCK = threading.Lock()


# A research card's id: its key (CE-09), or the dated id a card had before the rekey migration (kept in the ledger
# as written; the research service reads it through its key map).
CLAIM_RECORD_RE = re.compile(r"[a-hjkmnp-tv-z][2-9a-hjkmnp-tv-z]{7}|\d{4}-\d{2}-\d{2}-[a-z0-9-]{1,79}")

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
        raise Bad(f"request_id must be 6-64 characters, starting with a letter, then [A-Za-z0-9._-] (got {rid!r:.100})")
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
    if b.get("claim_record") and not CLAIM_RECORD_RE.fullmatch(str(b["claim_record"])):
        raise Bad("claim_record: expected a research record id")
    cbk = b.get("casebook")
    if cbk is not None:
        if CB is None:
            raise Bad("casebook: this bank runs a CascadeLab without casebooks (needs 1.13.0)")
        if not isinstance(cbk, str) or not CASEBOOK_RE.match(cbk):
            raise Bad(f"casebook: a casebook ID from bank_catalogue (got {cbk!r:.100})")
    st = b.get("setting")
    if st is not None and st not in getattr(LV, "SETTINGS", ()):
        raise Bad("setting: residential or other" if hasattr(LV, "SETTINGS")
                  else "setting: this bank runs a CascadeLab without settings (needs 1.16.0)")
    cl = b.get("commission_line")
    if cl is not None:      # 1.17.0: from the gateway (the research memory's chain): this commission, then its predecessors
        if not (isinstance(cl, list) and 0 < len(cl) <= 50 and cl[0] == b["commission"]
                and all(isinstance(x, str) and NAME_RE.match(x) for x in cl) and len(set(cl)) == len(cl)):
            raise Bad("commission_line: the commission followed by the commissions it continues")
        if "commission_line" not in inspect.signature(LV.draw).parameters:
            raise Bad("commission_line: this bank runs a CascadeLab without scoped draw exclusion (needs 1.17.0)")
    return rid, {**({"setting": st} if st else {}),**({"claim_record": b["claim_record"]} if b.get("claim_record") else {}),
                 **({"commission_line": cl} if cl else {}),
                 **({"principal": text(b, "principal", 120)} if b.get("principal") else {}),
                 "families": fam, "commission": b["commission"], "participant_id": b["participant_id"],
                 "purpose": b["purpose"], "role": b.get("role", "investigator"), "kind": b.get("kind", "evaluation"),
                 "questions": q, "label": b.get("label", "domains"),
                 "claim": None if seal_id else b.get("claim", "(exploratory draw: no frozen claim supplied)"),
                 "scope": b.get("scope", "as described by the purpose"),
                 "counterexample_criterion": b.get("counterexample_criterion", "not stated (exploratory)"),
                 "allow_exploratory_discovery": bool(b.get("allow_exploratory_discovery", False)),
                 **({"seal_id": seal_id} if seal_id else {}), **({"casebook": cbk} if cbk else {})}


def idempotent(op, rid, params, fn):
    """Record the request before acting; replay the stored result for a repeated id; refuse a reused id with
    different parameters. Each operation is itself resumable against the ledger."""
    if not ID_RE.match(rid or ""):
        raise Bad(f"request_id must be 6-64 characters, starting with a letter, then [A-Za-z0-9._-] (got {rid!r:.100})")
    # 1.17.0: `commission_line` follows from the commission (the gateway derives it), so a retry of a request
    # accepted before it existed still matches
    fp = hashlib.sha256(canon({"op": op, **{k: v for k, v in params.items() if k != "commission_line"}}).encode()).hexdigest()
    REQ.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if rec and rec["fingerprint"] != fp:
        raise Conflict("request_id already used with different parameters; use a new id")
    if rec and rec.get("stage") == "complete":
        return dict(rec["result"], replayed=True)
    fresh = not rec
    if fresh:
        rec = {"request_id": rid, "op": op, "fingerprint": fp, "params": params, "accepted_at": now(), "stage": "accepted"}
        atomic(rf, rec)
    head0 = W.head(W._ledger(WD))
    try:
        result = fn()
    except BaseException:
        # Refused before anything happened (the ledger did not move): forget the request, so the caller can correct
        # it and retry under the same id. If anything was written, keep the record: a retry must resume, not redo.
        if fresh and W.head(W._ledger(WD)) == head0:
            rf.unlink(missing_ok=True)
        raise
    rec.update(stage="complete", completed_at=now(), result=result)
    atomic(rf, rec)
    return dict(result, replayed=False)


def draw(body):
    rid, p = validate_draw(body)
    return idempotent("draw", rid, p, lambda: LV.draw(
        WD, rid, p["families"], p["participant_id"], p["commission"], p["purpose"], role=p["role"], kind=p["kind"],
        claim=p["claim"], scope=p["scope"], counterexample_criterion=p["counterexample_criterion"],
        questions=p["questions"], label=p["label"], allow_exploratory_discovery=p["allow_exploratory_discovery"],
        **({"seal_id": p["seal_id"]} if p.get("seal_id") else {}),
        **({"casebook": p["casebook"]} if p.get("casebook") else {}),
        **({"claim_record": p["claim_record"]} if p.get("claim_record") else {}),
        **({"commission_line": p["commission_line"]} if p.get("commission_line") else {}),
        **({"setting": p["setting"]} if p.get("setting") else {})))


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
    # 1.13.0: the authoring commission (the binding's, or `conversation`), and the case's origin and casebooks
    com = name(body, "commission") if body.get("commission") is not None else "case-authoring"
    extra = {k: body[k] for k in ("developed_for", "claim_record", "casebooks") if body.get(k) is not None}
    if extra.get("claim_record") and not CLAIM_RECORD_RE.fullmatch(str(extra["claim_record"])):
        raise Bad("claim_record: expected a research record id")
    return idempotent("add", body.get("request_id", ""), {"case": case, "participant_id": part, "commission": com,
                                                          **extra},
                      lambda: LV.add(WD, case, part, com, request_id=body.get("request_id"), **extra))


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
        raise Bad(f"{k}: the draw's request id, 6-64 characters of [A-Za-z0-9._-], starting with a letter "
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
    cbk = body.get("casebook")
    if cbk is not None and (CB is None or not isinstance(cbk, str) or not CASEBOOK_RE.match(cbk)):
        raise Bad(f"casebook: a casebook ID from bank_catalogue (got {cbk!r:.100})")
    survey = body.get("survey")
    if survey is not None and (SV is None or not isinstance(survey, str) or not SV.SURVEY_RE.match(survey)):
        raise Bad(f"survey: a survey ID from bank_survey (got {survey!r:.100})")
    raw_topic = body.get("topic")
    if isinstance(raw_topic, str) and raw_topic.strip():
        topic = text(body, "topic", 300)
    elif cbk is None and survey is None and not body.get("read") and not body.get("nonce") \
            and not body.get("random"):
        topic = text(body, "topic", 300)            # the 1.2.0 search: a topic is required
    else:
        topic = None                                # a random or survey reading
    com, part = name(body, "commission"), name(body, "participant_id")
    pur = text(body, "purpose", 300)
    lim = body.get("limit", 10)
    if not isinstance(lim, int) or isinstance(lim, bool) or not 1 <= lim <= SH.MAX_RESULTS:
        raise Bad(f"limit: an integer 1-{SH.MAX_RESULTS} (got {lim!r:.40})")
    flags = {}
    for k in ("read", "remaining", "variants"):
        v = body.get(k, False)
        if not isinstance(v, bool):
            raise Bad(f"{k}: true or false")
        flags[k] = v
    off = body.get("offset", 0)
    if not isinstance(off, int) or isinstance(off, bool) or off < 0:
        raise Bad(f"offset: an integer 0 or more (got {off!r:.40})")
    if cbk is None and survey is None and topic is not None and not any(flags.values()) and not off:
        return SH.find(WD, topic, com, part, pur, lim)                  # the 1.2.0 call, unchanged
    nonce = body.get("nonce") or body.get("request_id")
    if nonce is not None and not (isinstance(nonce, str) and ID_RE.match(nonce)):
        raise Bad("nonce: 6-64 characters of [A-Za-z0-9._-], starting with a letter")
    return SH.find(WD, topic, com, part, pur, lim, casebook=cbk, nonce=nonce, survey=survey, offset=off, **flags)


def survey(body):
    if SV is None:
        raise Bad("survey: this bank runs a CascadeLab without surveys (needs 1.13.0)")
    action, sid = body.get("action"), body.get("survey")
    if action not in ("start", "extend", "status"):
        raise Bad(f"action: one of start, extend, status (got {action!r:.40})")
    if not isinstance(sid, str) or not SV.SURVEY_RE.match(sid):
        raise Bad("survey: an ID of 3-48 characters: lowercase letters, digits and '-', starting with a letter")
    if action == "status":
        return SV.status(WD, sid)
    com, part = name(body, "commission"), name(body, "participant_id")
    cbk = body.get("casebook")
    if cbk is not None and (not isinstance(cbk, str) or not CASEBOOK_RE.match(cbk)):
        raise Bad(f"casebook: a casebook ID from bank_catalogue (got {cbk!r:.100})")
    if action == "start":
        return SV.start(WD, sid, part, com, cbk)
    return SV.extend(WD, sid, part, com)


# ----------------------------------------------------------------- 1.13.0: casebooks

def catalogue(body):
    if CB is None:
        raise Bad("catalogue: this bank runs a CascadeLab without casebooks (needs 1.13.0)")
    doc = body.get("document")
    if doc is None:
        return CB.catalogue(WD)
    if not hasattr(CB, "document"):
        raise Bad("document: this bank runs a CascadeLab without the population's documents (needs 1.14.1)")
    if not isinstance(doc, str) or not doc or len(doc) > 300:
        raise Bad("document: a member path from bank_catalogue's population_documents")
    start = body.get("start_line", 1)
    if isinstance(start, bool) or not isinstance(start, int) or start < 1:
        raise Bad("start_line: a line number from 1")
    return CB.document(WD, doc, start)


def casebook(body):
    if CB is None:
        raise Bad("casebook: this bank runs a CascadeLab without casebooks (needs 1.13.0)")
    action, cbk = body.get("action"), body.get("casebook")
    if action not in ("define", "assign", "unassign", "retire"):
        raise Bad(f"action: one of define, assign, unassign, retire (got {action!r:.40})")
    if action == "retire" and not hasattr(CB, "retire"):
        raise Bad("action: retire needs CascadeLab 1.15.0")
    if not isinstance(cbk, str) or not CASEBOOK_RE.match(cbk):
        raise Bad("casebook: an ID of 2-48 characters: lowercase letters, digits and '-', starting with a letter")
    com, part = name(body, "commission"), name(body, "participant_id")
    params = {k: body.get(k) for k in ("action", "casebook", "title", "description", "sketches", "coverage",
                                       "members", "families", "reason")} | {"commission": com, "participant_id": part}
    # 1.15.0 fields join the fingerprint only when given, so a retry of an earlier request still matches
    params |= {k: body[k] for k in ("expected_revision", "merged_into") if body.get(k) is not None}

    def run():
        if action == "define":
            rev = {"expected_revision": body["expected_revision"]} if body.get("expected_revision") is not None else {}
            return CB.define(WD, cbk, part, com, body.get("title"), body.get("description"), body.get("sketches"),
                             body.get("coverage"), **rev)
        if action == "retire":
            return CB.retire(WD, cbk, part, com, body.get("reason"), merged_into=body.get("merged_into"),
                             expected_revision=body.get("expected_revision"))
        if action == "assign":
            return CB.assign(WD, cbk, body.get("members"), part, com)
        return CB.unassign(WD, cbk, body.get("families"), part, com, body.get("reason"))
    return idempotent("casebook", body.get("request_id", ""), params, run)


def retrieve(body):
    rid = body.get("request_id", "")
    if not ID_RE.match(rid):
        raise Bad("request_id required")
    rf = REQ / f"{rid}.json"
    rec = json.loads(rf.read_text()) if rf.exists() else None
    if not rec or rec.get("op", "draw") != "draw" or rec.get("stage") != "complete":
        raise Bad("no completed draw with that request id")
    reader = rec.get("params", {}).get("principal")
    if reader and reader != body.get("principal"):
        raise Bad("a recovery reader packet can be retrieved by its original authenticated reader")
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
    receipt = REQ / f"{b}.json"
    if receipt.is_file():
        params = json.loads(receipt.read_text()).get("params", {})
        if params.get("principal"):
            out["authenticated_principal"] = params["principal"]
            if params.get("claim"):
                out["claim_sha256"] = hashlib.sha256(params["claim"].encode()).hexdigest()
            if params.get("claim_record") and (not sid or any(e.get("event") == "unseal" for e in keep)):
                out["claim_record"] = params["claim_record"]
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
            r["summary"].update({f"with_{k}_exposure": sum(bool(v["exposure_by_kind"].get(k)) for v in cs.values())
                                 for k in ("reference", "evaluation", "global", "noted")})
    return r


def close(body):
    batch, outcome, part = body.get("batch", ""), body.get("outcome", ""), body.get("participant_id", "")
    if not ID_RE.match(batch):
        raise Bad(f"batch must be the draw's request id: 6-64 characters of [A-Za-z0-9._-], starting with a letter "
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
                  "/catalogue": lambda: catalogue(b), "/casebook": lambda: casebook(b), "/survey": lambda: survey(b)}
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
