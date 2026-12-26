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

(1.20.0) /apply and /applications record and read applications of Lean declarations to cases. A claim record may be
a declaration at its statement digest: it is compared through the shared resolver, on the served corpus edition's
table, whenever eligibility or exposure asks.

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
sys.path.append(str(Path(__file__).resolve().parent))      # cascade_resolver.py, installed beside this file (-I)
from cascadelab.bank import workflow as W, living as LV  # noqa: E402
try:                                    # CascadeLab 1.2.0: sealed claims and the reference shelf
    from cascadelab.bank import sealed as SE, shelf as SH  # noqa: E402
except ImportError:                     # an older Lab behind this service: those endpoints refuse
    SE = SH = None
try:                                    # CascadeLab 1.13.0: casebooks and surveys
    from cascadelab.bank import casebooks as CB, surveys as SV  # noqa: E402
except ImportError:
    CB = SV = None
try:                                    # CascadeLab 1.20.0: claim identities that follow the Lean, and applications
    from cascadelab.bank import applications as AP, claims as CL  # noqa: E402
except ImportError:
    AP = CL = None
# The served corpus edition's resolver table, and this service's own copy of its reader (installed by step 60).
TABLE = Path(os.environ.get("CASCADE_RESOLVER_TABLE", "/srv/cascade/shared/corpus/current/resolver/resolver.json"))
try:
    from cascade_resolver import Served  # noqa: E402
    SERVED = Served(TABLE, lambda m: print(f"bank: {m}", file=sys.stderr))
except ImportError:
    SERVED = None
CASEBOOK_RE = re.compile(r"^[a-z][a-z0-9-]{1,47}$")

LOCK = threading.Lock()


# A research card's id: its key, or the dated id a card had before the rekey migration (kept in the ledger
# as written; the research service reads it through its key map).
CLAIM_RECORD_RE = re.compile(r"[a-hjkmnp-tv-z][2-9a-hjkmnp-tv-z]{7}|\d{4}-\d{2}-\d{2}-[a-z0-9-]{1,79}")

DECLARATION_RE = re.compile(r"[^\s@{},*]{1,300}(@[0-9a-f]{32})?")


def card_ids(b):
    """1.20.0: the gateway sends every id a claim's card has had, one list for each claim named. Kept, so a sealed
    claim's draws compare too."""
    ids = b.get("claim_record_ids")
    if ids is None or CL is None:
        return
    each = ids if isinstance(ids, list) and ids and all(isinstance(x, list) for x in ids) else [ids]
    if len(each) > 20 or not all(isinstance(ids, list) and len(ids) <= 20 and all(isinstance(x, str) and CLAIM_RECORD_RE.fullmatch(x) for x in ids) for ids in each):
        raise Bad("claim_record_ids: the ids one research card has had")
    f = BANK / "card_ids.json"
    known = json.loads(f.read_text()) if f.exists() else []
    for ids in each:
        if len(ids) > 1 and sorted(ids) not in known:
            known.append(sorted(ids))
            atomic(f, known)
    for x in known:
        CL.cards(x)


def resolver():
    """The shared resolver over the served edition, reread when the edition changes. Without one, every comparison
    of two declarations is unsettled, which leaves families out rather than letting them in. A reference is followed by
    the closure digest an application recorded beside it, wherever that reference stands."""
    if CL is None:
        return None
    r = SERVED.get() if SERVED else None
    CL.use(r, recorded_closures())
    return r


_RECORDED: dict = {}


def recorded_closures():
    """reference -> the one closure digest the applications cite it at; read again when one was recorded."""
    try:
        at = (WD / "applications").stat().st_mtime_ns
        if _RECORDED.get("at") != at:
            each: dict = {}
            for c in AP.cites(WD):
                each.setdefault(c["declaration"], set()).add(c["closure"])
            _RECORDED.update(at=at, closures={r: c for r, (c, *more) in each.items() if c and not more})
        return _RECORDED["closures"]
    except (OSError, SystemExit):                             # none recorded, or a ledger that every other call refuses
        return {}


def claim_ref(v, field="claim_record", declaration=False):
    """A claim record as the ledger keeps it: a research card's id, or `Name@statement digest`. A name alone gets the
    digest it has in the served corpus, if it names one declaration there."""
    if v is None:
        return None
    if isinstance(v, str) and not declaration and CLAIM_RECORD_RE.fullmatch(v):
        return v
    if CL is None or not isinstance(v, str) or not DECLARATION_RE.fullmatch(v):
        raise Bad(f"{field}: a Lean declaration, as Name or Name@statement digest"
                  + ("" if declaration else ", or a research record id"))
    r = resolver()
    try:
        if r is None:
            raise ValueError("the bank has no resolver table")
        if cited := CL.parse(v):
            r.known(cited["name"], cited["digests"])
            return v
        return r.cite(v)
    except ValueError as e:
        raise Bad(f"{field}: {v} does not name one declaration of the served corpus ({e}); give "
                  "Name, or Name@statement digest") from None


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
    claim_ref(b.get("claim_record") or None)
    card_ids(b)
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
                 **({"purpose": b["purpose"]} if b.get("purpose") else {}), "role": b.get("role", "investigator"), "kind": b.get("kind", "evaluation"),
                 "questions": q, "label": b.get("label", "domains"),
                 "claim": None if seal_id else b.get("claim", "(exploratory draw: no frozen claim supplied)"),
                 "scope": b.get("scope", "as the claim states it"),
                 "counterexample_criterion": b.get("counterexample_criterion", "not stated (exploratory)"),
                 "allow_exploratory_discovery": bool(b.get("allow_exploratory_discovery", False)),
                 **({"seal_id": seal_id} if seal_id else {}), **({"casebook": cbk} if cbk else {})}


# ----------------------------------------------------------------- what is kept, and what a reader is shown
#
# The bank keeps situations, observations, the hypotheses they satisfy, and who has seen what. It keeps nobody's
# opinion of them: a reason is one of a fixed list, a reference is a case, a source in the Library or a commit, an observation is
# quoted from the case. Whether a premise is a hypothesis of its declaration, or another word names anything, the gateway
# looks up in the mathematics (stated.py), when it is written and when it is read. What an older ledger holds beyond that stays in it, untouched (it is hash-chained), and no answer shows it;
# the exposure it records counts exactly as before.

OPEN_REASONS = ("regression", "rereading", "comparison", "examination", "authoring")
USES = ("examination", "application", "construction", "teaching", "publication", "authoring")
PROBLEMS = ("wording", "fact", "source", "units", "duplicate", "answer-in-text", "vocabulary", "family", "labels")
WITHDRAWN = ("wording", "fact", "source", "units", "duplicate", "answer-in-text", "merged", "mistake", "out-of-scope")
FIELDS = ("original", "source_ref", "source_channel", "domains", "scale", "complexity", "difficulty", "setting", "family")
CASE_KEYS = ("original", "family", "corrects", "split_of", "domains", "scale", "complexity", "difficulty",
             "source_channel", "source_ref", "shares_with", "setting")
RECORD_RE = re.compile(r"SRC-\d{4,6}|[0-9a-f]{40}")            # a source in the Library, a full commit
ENGINEERING = "engineering"


def one_of(b, k, values, required=True):
    v = b.get(k)
    if v is None and not required:
        return None
    if v not in values:
        raise Bad(f"{k}: one of {', '.join(values)} (got {v!r:.60})")
    return v


def is_reference(v):
    return isinstance(v, str) and (bool(RECORD_RE.fullmatch(v)) or any(c["id"] == v for c in _collection()))


def reference(b):
    v = b.get("reference")
    if v is not None and not is_reference(v):
        raise Bad("reference: a case's id, a source's in the Library (SRC-…) or a full commit")
    return v


def _flat(s):
    return " ".join(str(s).split())


def _collection():
    return json.loads(W._coll(WD).read_text())["cases"]


def _original(case_id):
    c = next((c for c in _collection() if c["id"] == case_id), None)
    return _flat((c or {}).get("original", ""))


def is_quoted(v, original):
    return isinstance(v, str) and 0 < len(v) <= 2000 and _flat(v) in original


def _case(c):
    """A case as a reader sees it: the situation, its source and its labels."""
    return {k: v for k, v in c.items() if k in CASE_KEYS or k in ("id", "original_sha256", "use", "question", "questions")}


def _uses(rows):
    keep = ("batch", "commission", "participant_id", "at", "date", "kind", "state", "role", "opened", "opened_at", "event", "basis", "recorded_at", "phase")
    return [{k: u[k] for k in keep if k in u and (not isinstance(u[k], str) or len(u[k]) <= 80)} for u in rows if isinstance(u, dict)]


def _flags(rows):
    out = []
    for f in rows:
        m = re.fullmatch(r"problem=([a-z-]+)(?: field=([a-z_]+))?(?: ref=(\S+))?", f.get("text") or "")
        out.append({k: v for k, v in {"seq": f.get("seq"), "at": f.get("at"), "problem": m and m[1], "field": m and m[2],
                                      "reference": m and is_reference(m[3]) and m[3]}.items() if v})
    return out


def _exposed(row):
    """One case's exposure without anybody's words."""
    kinds = {k: [{a: b for a, b in x.items() if a != "reason"} for x in v]
             for k, v in (row.get("exposure_by_kind") or {}).items()}
    return dict(row, uses=_uses(row.get("uses") or []), flags=_flags(row.get("flags") or []),
                **({"exposure_by_kind": kinds} if "exposure_by_kind" in row else {}))


def _application(a):
    """An application: declarations, hypotheses, the observations taken to satisfy them, what is open, and the draws
    named for it. `supplied_by` is evidence not quoted from the case: it names something, or the gateway withholds it."""
    original = _original(a["case_id"])
    decls = [dict(d, premises=[{**{k: p[k] for k in ("premise", "status") if k in p},
                                **({"evidence" if is_quoted(p["evidence"], original) else "supplied_by": p["evidence"]} if p.get("evidence") else {})}
                               for p in d["premises"]]) for d in a["declarations"]]
    then = json.loads((WD / "applications" / f"{a['application_id']}.json").read_text())["digests"].get(decls[0]["declaration"]) or {}
    return {**{k: v for k, v in a.items() if k not in ("conclusion", "scope")}, "declarations": decls, "checked": then.get("checked"), "concludes": bool(a.get("conclusion"))}


def idempotent(op, rid, params, fn, private=()):
    """Record the request before acting; replay the stored result for a repeated id; refuse a reused id with
    different parameters. Parameters named in `private` count for that and are not written down. Each operation is itself resumable against the ledger."""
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
        rec = {"request_id": rid, "op": op, "fingerprint": fp, "params": {k: v for k, v in params.items() if k not in private}, "accepted_at": now(), "stage": "accepted"}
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


def _origin(o):
    """A case's origin. What it was developed for is shown as the claims named; written before as text, only that there
    was one: the draw's reader judges independence from it, and the bank could not."""
    return {k: (True if k == "developed_for" and v and not isinstance(v, list) else v) for k, v in o.items()}


def _drawn(res):
    """A draw as its commission sees it: the packet as it was, and the provenance without anybody's remarks."""
    p = res.get("provenance")
    if not isinstance(p, dict):
        return res
    p = dict(p)
    if p.get("authored_in_bank"):
        p["authored_in_bank"] = [_origin(o) for o in p["authored_in_bank"]]
    if isinstance(p.get("unresolved_history"), list):
        p["unresolved_history"] = len(p["unresolved_history"])
    return dict(res, provenance=p)


def draw(body):
    return _drawn(_draw(body))


def _draw(body):
    rid, p = validate_draw(body)
    return idempotent("draw", rid, p, lambda: LV.draw(
        WD, rid, p["families"], p["participant_id"], p["commission"], p["kind"], role=p["role"], kind=p["kind"],
        claim=p["claim"], scope=p["scope"], counterexample_criterion=p["counterexample_criterion"],
        questions=p["questions"], label=p["label"], allow_exploratory_discovery=p["allow_exploratory_discovery"],
        **({"seal_id": p["seal_id"]} if p.get("seal_id") else {}),
        **({"casebook": p["casebook"]} if p.get("casebook") else {}),
        **({"claim_record": claim_ref(p["claim_record"])} if p.get("claim_record") else {}),
        **({"commission_line": p["commission_line"]} if p.get("commission_line") else {}),
        **({"setting": p["setting"]} if p.get("setting") else {})), private=("purpose",))


def name(b, k):
    v = b.get(k)
    if not isinstance(v, str) or not NAME_RE.match(v):
        raise Bad(f"{k}: required, 1-80 characters, starting with a letter or digit, then letters, digits, spaces "
                  f"or . _ : / - (got {v!r:.100})")
    return v


def need_lab(field):
    if SE is None:
        raise Bad(f"{field}: this bank runs a CascadeLab without sealed claims and the reference shelf (needs 1.2.0)")


def _none(k):
    raise Bad(f"{k}: a name or an id is missing from the list")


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
    if extra_keys := sorted(set(case) - set(CASE_KEYS)):
        raise Bad(f"case: no field {', '.join(map(repr, extra_keys))}. A case has {', '.join(CASE_KEYS)}; what was observed "
                  "goes in `original`")
    for k in ("domains", "scale", "complexity", "difficulty", "setting", "source_channel", "shares_with"):
        for v in case[k] if isinstance(case.get(k), list) else [case.get(k)]:
            if isinstance(v, str) and (len(v) > 60 or len(v.split()) > 3):
                raise Bad(f"case: {k} is a label of up to three words (got {v!r:.60})")
    if isinstance(body.get("casebooks"), dict):
        raise Bad("casebooks: a list of casebook IDs")
    part = text(body, "participant_id", 80)
    # 1.13.0: the authoring commission (the binding's, or `conversation`), and the case's origin and casebooks
    com = name(body, "commission") if body.get("commission") is not None else "case-authoring"
    extra = {k: body[k] for k in ("developed_for", "claim_record", "casebooks") if body.get(k) is not None}
    card_ids(body)
    ref = {"claim_record": claim_ref(extra["claim_record"])} if extra.get("claim_record") else {}
    if "developed_for" in extra:
        if not isinstance(extra["developed_for"], list) or not 0 < len(extra["developed_for"]) <= 20:
            raise Bad("developed_for: a list of the declarations the claim is about (Name or Name@statement digest), or its claim record")
        ref["developed_for"] = [claim_ref(x, "developed_for") or _none("developed_for") for x in extra["developed_for"]]
    return idempotent("add", body.get("request_id", ""), {"case": case, "participant_id": part, "commission": com,
                                                          **extra},
                      lambda: LV.add(WD, case, part, com, request_id=body.get("request_id"), **{**extra, **ref}))


def brief():
    """The authoring brief, as the Laboratory writes it."""
    return LV.brief()


def open_(body):
    cid, part, reason = text(body, "case_id", 80), text(body, "participant_id", 80), one_of(body, "reason", OPEN_REASONS)
    com = name(body, "commission")   # 1.2.0: commission required
    res = idempotent("open", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "reason": reason,
                                                          "commission": com, "purpose": None},
                     lambda: LV.open_case(WD, cid, part, reason, com))
    return {**res, **({"case": _case(res["case"])} if "case" in res else {}),
            **({"exposure": _exposed(res["exposure"])} if "exposure" in res else {})}


def note(body):
    cid, part = text(body, "case_id", 80), text(body, "participant_id", 80)
    com, pur, ref = text(body, "commission", 80), one_of(body, "use", USES), reference(body)
    return idempotent("note", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "commission": com,
                                                           "purpose": pur, "reference": ref},
                      lambda: LV.note_use(WD, cid, part, com, pur, ref))


def flag(body):
    cid, part, ref = text(body, "case_id", 80), text(body, "participant_id", 80), reference(body)
    where = one_of(body, "field", FIELDS, False)
    t = f"problem={one_of(body, 'problem', PROBLEMS)}" + (f" field={where}" if where else "") + (f" ref={ref}" if ref else "")
    return idempotent("flag", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "text": t},
                      lambda: LV.flag(WD, cid, part, t))


def retire(body):
    cid, part, why = text(body, "case_id", 80), text(body, "participant_id", 80), one_of(body, "reason", WITHDRAWN)
    return idempotent("retire", body.get("request_id", ""), {"case_id": cid, "participant_id": part, "reason": why},
                      lambda: LV.retire(WD, cid, part, why))


# ----------------------------------------------------------------- 1.2.0: sealed claims and the reference shelf

def seal(body):
    need_lab("claim")
    rid = body.get("request_id", "")
    com, by = name(body, "commission"), name(body, "sealed_by")
    claim = text(body, "claim", SE.MAX_CLAIM)
    raw = body.get("claim_record") or None
    ref = claim_ref(raw)
    card_ids(body)
    if ref and CL is None:
        raise Bad("claim_record: this bank runs a CascadeLab without claim identities on seals (needs 1.20.0)")
    # the request record keeps the claim's digest, never its text
    return idempotent("seal", rid, {"commission": com, "sealed_by": by,
                                    "claim_sha256": hashlib.sha256(claim.encode()).hexdigest(),
                                    **({"claim_record_sha256": hashlib.sha256(raw.encode()).hexdigest()} if raw else {})},
                      lambda: SE.seal(WD, com, claim, by, seal_id=SE.seal_id_for(rid),
                                      **({"claim_record": ref} if ref else {})))


def apply_(body):
    if AP is None:
        raise Bad("application: this bank runs a CascadeLab without applications (needs 1.20.0)")
    cid, com, part = text(body, "case_id", 80), name(body, "commission"), name(body, "participant_id")
    decls = body.get("declarations")
    if not isinstance(decls, list) or not all(isinstance(d, dict) for d in decls):
        raise Bad('declarations: a list of {"declaration": …, "premises": […]}')
    for k in ("conclusion", "scope"):
        if body.get(k) is not None:
            raise Bad(f"{k}: an application names declarations, hypotheses, observations and draws; to say that the first "
                      "declaration holds of the case, pass concludes=true")
    if not isinstance(body.get("concludes", False), bool):
        raise Bad("concludes: true or false")
    if body.get("evidence") is not None and not body.get("concludes"):
        raise Bad("evidence: the draws a conclusion rests on; pass concludes=true with it")
    original, named = _original(cid), body.get("named") or []         # `named`: evidence the gateway found to name something
    for d in decls:
        for p in d.get("premises") or [] if isinstance(d.get("premises") or [], list) else []:
            if isinstance(p, dict) and p.get("evidence") is not None and p["evidence"] not in named and not is_quoted(p["evidence"], original):
                raise Bad("evidence: the observation, in the case's own words (quoted from its text), or what supplies it: a "
                          "declaration, a source in the Library, or a path or commit of the repository")
    params = {k: body[k] for k in ("declarations", "relation", "outstanding", "evidence", "replaces")
              if body.get(k) is not None} | {"case_id": cid, "commission": com, "participant_id": part}
    if body.get("concludes"):       # the ledger's form of it: the first declaration, at the hypotheses listed
        params |= {"conclusion": str(decls[0].get("declaration") if decls else None), "scope": "the hypotheses listed"}

    def run():
        refs = [dict(d, declaration=claim_ref(d.get("declaration"), "declaration", True)) for d in decls]
        r, digests = resolver(), {}
        for d in refs:
            c = CL.parse(d["declaration"] or "")
            if c is None:
                raise Bad("declaration: required, a Lean declaration as Name or Name@statement digest")
            got = r.resolve(c["name"], digests=c["digests"]) if r else {}
            if got.get("status") == "identity" and got["now"]["statement"] == "same":
                digests[d["declaration"]] = got["now"]["digests"]
        if digests.get(refs[0]["declaration"]) and body.get("checked"):     # the gateway's mark that every premise is a hypothesis
            digests[refs[0]["declaration"]] = dict(digests[refs[0]["declaration"]], checked=body["checked"])
        return AP.record(WD, cid, refs, part, com, digests=digests, request_id=body.get("request_id"),
                         **{k: params[k] for k in ("relation", "outstanding", "conclusion", "scope", "evidence", "replaces") if k in params})
    return idempotent("application", body.get("request_id", ""), params, run)


def applications(body):
    if AP is None:
        raise Bad("applications: this bank runs a CascadeLab without applications (needs 1.20.0)")
    d, count = body.get("declaration"), body.get("count_only", False)
    if not isinstance(count, bool):
        raise Bad("count_only: true or false")
    res = AP.read(WD, name(body, "commission"), name(body, "participant_id"), purpose="reading",
                  declaration=claim_ref(d, "declaration", True), case_id=body.get("case_id"), count_only=count,
                  limit=body.get("limit", 10))
    return dict(res, applications=[_application(a) for a in res["applications"]]) if not count else res


def application(body):
    if AP is None:
        raise Bad("application: this bank runs a CascadeLab without applications (needs 1.20.0)")
    return AP.cited(WD, text(body, "application_id", 80), name(body, "commission"), name(body, "participant_id"))


def cites():
    """What applications cite, {"name", "closure"}, for the integration check, and the applications' ids, for a review
    that names one. A sealed claim's declaration is not among them: that one is cited is part of what the seal keeps."""
    if AP is None:
        return {"citations": [], "applications": []}
    with W._session(WD) as (_, led):
        rows = [e for _, e in W.state(led)["applications"]]
    return {"citations": [{"name": CL.parse(c["declaration"])["name"], "closure": c["closure"]} for c in AP.cites(WD)], "applications": [e["application_id"] for e in rows]}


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
    """A corrected answer: {"question", "answer"}, as the answers themselves are given."""
    need_lab("note")
    rid, part, c = draw_id(body), name(body, "participant_id"), body.get("correction")
    if not isinstance(c, dict) or set(c) != {"question", "answer"} or c["question"] in (None, "") or c["answer"] in (None, "", [], {}):
        raise Bad('correction: {"question": which registered answer it corrects, "answer": the corrected answer}')
    n = json.dumps(c, ensure_ascii=False, sort_keys=True)
    if len(n) > SE.MAX_NOTE:
        raise Bad(f"correction: up to {SE.MAX_NOTE} characters")
    return SE.amend(WD, rid, n, part)


def find(body):
    res = _find(body)
    books = lambda r: {"casebooks": [m["casebook"] for m in r["casebooks"]]} if r.get("casebooks") else {}
    return dict(res, results=[{**r, **books(r)} for r in res["results"]]) if "results" in res else res


def _find(body):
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
    pur = "reading"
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
    res = CB.catalogue(WD)
    res.pop("population_documents", None)
    for b in res["casebooks"]:
        b.pop("coverage", None)
        b.pop("curated_by", None)
        # what it collects; what a curator added about it is not shown
        b["description"] = re.split(r"(?<=[.;])\s", str(b.get("description") or ""), maxsplit=1)[0][:400]
    if "retired" in res:
        res["retired"] = [{k: r[k] for k in ("id", "title", "at", "merged_into") if k in r} for r in res["retired"]]
    return res


CASEBOOK_TAKES = {"define": ("title", "description", "sketches", "expected_revision"), "assign": ("members",),
                  "unassign": ("families", "reason"), "retire": ("reason", "merged_into", "expected_revision")}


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
    if body.get("coverage") is not None:
        raise Bad("coverage: a casebook has a title, a description of the situations it collects, sketches and members")
    if foreign := [k for k in ("title", "description", "sketches", "members", "families", "reason", "merged_into", "expected_revision")
                   if body.get(k) is not None and k not in CASEBOOK_TAKES[action]]:
        raise Bad(f"{action} takes no {', '.join(foreign)}: nothing was done")
    if len(body.get("description") or "") > 400:
        raise Bad("description: the situations it collects, up to 400 characters")
    if any(isinstance(m, dict) and set(m) - {"family", "case_id"} for m in body.get("members") or []):
        raise Bad('members: each {"family": …} or {"case_id": …}')
    if action == "unassign" and (not isinstance(body.get("families"), list)
                                 or not set(map(str, body["families"])) <= {c.get("family") for c in _collection()}):
        raise Bad("families: a list of families of the bank")
    if action in ("unassign", "retire"):
        one_of(body, "reason", WITHDRAWN)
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
    if body.get("viewer") != ENGINEERING and _com(rec["params"].get("commission")) != _com(body.get("viewer")):
        raise Bad("no draw of your commission with that request id")
    reader = rec.get("params", {}).get("principal")
    if reader and reader != body.get("principal"):
        raise Bad("a recovery reader packet can be retrieved by its original authenticated reader")
    return dict(_drawn(rec["result"]), retrieved=True, accepted_at=rec["accepted_at"], completed_at=rec.get("completed_at"))


def _com(c):
    return re.sub(r"[^A-Z0-9]", "", str(c or "").upper())


# What any commission may know of a draw: that it was made, when, by whom, of how many families, and how it ended.
PUBLIC = ("seq", "position", "at", "event", "batch", "batch_id", "prereg_id", "commission", "participant_id", "kind", "role",
          "exit", "outcome", "sealed_by", "after_unsealing", "prev", "hash", "sha256")
WORDS = ("purpose", "reason", "note", "text", "reference", "stderr", "developed_for", "description", "coverage")


def provenance(body):
    """A draw's record: whole for the commission that made it and for engineering; for anyone else, its mechanical part."""
    out = _provenance(body)
    if body.get("viewer") == ENGINEERING:
        return out
    owner = next((e["commission"] for e in out["events"] if e.get("commission")), None)
    out["unresolved_history"] = len(out["unresolved_history"])
    if owner is not None and _com(owner) == _com(body.get("viewer")):
        return dict(out, events=[{k: v for k, v in e.items() if k not in WORDS} for e in out["events"]])
    events = [{k: e[k] for k in PUBLIC if k in e} | ({"families": len(e["selected"])} if e.get("selected") else {})
              for e in out["events"]]
    return {"batch": out["batch"], "events": events, "ledger_head": out["ledger_head"],
            **({"sealed_order": out["sealed_order"]} if "sealed_order" in out else {}),
            "shown": "the mechanical record; its claim and packet are read under the commission that drew it"}


def _provenance(body):
    b = body.get("batch", "")
    if not ID_RE.match(b):
        raise Bad("batch (request id) required")
    L = W._ledger(WD)
    s = W.state(L)
    sid = s["seal_links"].get(b) if SE else None
    keep = []
    for pos, e in (W.positioned(L) if SE else [((e["seq"],), e) for e in L["events"]]):
        if e.get("batch") == b or e.get("batch_id") == b or e.get("prereg_id") == b or (sid and e.get("seal_id") == sid):
            keep.append(dict({k: v for k, v in e.items() if k not in ("stdout", "stderr", "branch_events")},
                             **({"position": list(pos)} if len(pos) > 1 else {})))
    if not keep:
        raise Bad("batch: no ledger events for that request id")
    rule = WD / "working" / f"rule_{b}.json"
    shown_rule, note = json.loads(rule.read_text()) if rule.exists() else None, None
    if CL:                                  # 1.20.0: nothing here discloses an unopened seal's claim identity
        keep, shown_rule, note = W.sealed_view(s, b, keep, shown_rule)
    out = {"batch": b, "events": keep, "rule": shown_rule, **({"withheld": note} if note else {}),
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
    pre = s["preregistrations"].get(b) or {}
    ref = pre.get("claim_record") or next((e["claim_record"] for e in keep if e.get("event") == "unseal"
                                           and e.get("claim_record")), None)
    if CL and ref and CL.parse(ref) and (not sid or s["unseals"].get(sid)):
        out["claim_now"] = CL.now(ref)
    if sid:
        out["sealed_order"] = SE.seal_order(L, b)
    return out


def of_commission(body):
    """What the ledger and the request journal hold under one commission: each event's kind and id, and nothing it says.
    A commission is deleted only when this is empty."""
    want = _com(name(body, "commission"))
    mine = lambda x: _com(x.get("commission")) == want or want in map(_com, x.get("commission_line") or ())  # noqa: E731
    L = W._ledger(WD)
    rows = [(e.get("event"), ".".join(map(str, pos))) for pos, e in (W.positioned(L) if SE else [((e["seq"],), e) for e in L["events"]]) if mine(e)]
    for f in sorted(REQ.glob("*.json")):
        if mine((rec := json.loads(f.read_text())).get("params") or {}):
            rows.append((rec.get("op", "draw") + " request", f.stem))
    return {"count": len(rows), "records": [{"event": k, "id": i} for k, i in rows[:50]]}


def exposure(body):
    ids = body.get("ids") or []
    if not isinstance(ids, list) or len(ids) > 200 or not all(isinstance(x, str) for x in ids):
        raise Bad("ids: a list of up to 200 case IDs or families")
    r = LV.exposure(WD, ids)
    r["cases"] = {k: _exposed(v) for k, v in r["cases"].items()}
    r["unresolved_history"] = len(r["unresolved_history"])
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
        raise Bad(f"outcome: exactly one of completed, failed, withdrawn (got {outcome!r:.100})")
    _, s = ledger_state()
    if batch in s["closings"]:
        return {"batch": batch, "closed": True, "replayed": True}
    if batch not in s["selections"]:
        raise Bad(f"batch: no drawn batch {batch!r} in the ledger")
    if outcome != "withdrawn" and batch not in s["openings"]:
        raise Bad(f"outcome: {outcome} needs an opened batch; {batch} was never opened (use withdrawn)")
    r = W.close_batch(WD, batch, outcome, part, note=None)
    if r.get("exit") != 0:
        raise Bad("close refused by the sampler: " + r.get("stderr", "")[-300:])
    return {"batch": batch, "closed": True, "outcome": outcome}


def status():
    st = W.status(WD)
    st.pop("cases", None)
    if isinstance(st.get("unresolved"), list):
        st["unresolved"] = len(st["unresolved"])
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
                resolver()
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
                  "/retire": lambda: retire(b), "/exposure": lambda: exposure(b), "/brief": brief,
                  "/retrieve": lambda: retrieve(b), "/provenance": lambda: provenance(b),
                  "/of-commission": lambda: of_commission(b),
                  "/checkpoint": lambda: {"head": W.head(W._ledger(WD))},
                  "/seal": lambda: seal(b), "/answers": lambda: answers(b), "/unseal": lambda: unseal(b),
                  "/apply": lambda: apply_(b), "/applications": lambda: applications(b), "/application": lambda: application(b), "/cites": cites,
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
    card_ids({"claim_record_ids": []})
    srv = Server(SOCK, Handler)
    os.chmod(SOCK, 0o660)  # group = cascade-bankclient via the runtime directory's setgid/Group=
    print(f"cascade-bank listening on {SOCK}; ledger {status()['head']}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
