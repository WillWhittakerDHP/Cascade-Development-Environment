"""Sealed claims (CascadeLab 1.2.0): EXAMINE-mode blindness enforced by the bank instead of trusted.

A claim is sealed into the bank's protected store (`WD/sealed/`, same access level as the narratives). The ledger
records only who sealed it, the commission and a salted digest: `claim_digest = sha256(nonce + "\\n" + claim)`, so
that a short or guessable claim cannot be recovered from the ledger, which other tools display. The nonce is
recorded at unsealing, when anyone can then check the digest against the released claim.

  seal(claim)               -> seal_id      the claim text is returned to no one
  draw(..., seal_id)        ties the draw (its preregistration) to the seal
  register_answers(rid, …)  the blind answers for that draw; immutable, digest in the ledger
  unseal(seal_id, rid)      -> claim        refused unless answers are registered for rid AND for every other open
                                            draw tied to the seal; recorded in the ledger after the answers
  amend(rid, note)          a dated note appended to the registered answers; never a replacement

1.20.0: `seal(…, claim_record=…)` binds what the claim is about (claims.py) privately. The ledger holds only its
salted digest. Draws tied to the seal, and later draws for the same claim, use it to leave out families that cannot
be independent evidence; what they left out is withheld until the seal is opened (`workflow.sealed_view`).

Invariant: for every draw tied to a seal, the ledger shows its answers before the seal's first unsealing; once a
seal is unsealed, no draw tied to it can be registered, selected or first opened (workflow.preregister / select /
open_batch refuse). `seal_order` reports the order from the ledger alone, also for events imported by a
reconciliation (they count from the moment they became visible here: their reconcile event).
"""
import json
import secrets
from pathlib import Path

from . import claims as C, workflow as W

SEAL_RE = __import__("re").compile(r"^seal-[0-9a-f]{16}$")
MAX_CLAIM = 20000
MAX_ANSWERS = 60000
MAX_NOTE = 4000


def _name(field, v, n=80):
    if not isinstance(v, str) or not v.strip() or len(v) > n:
        raise SystemExit(f"{field}: required, text of 1-{n} characters")
    return v


def seal_id_for(request_id):
    """A seal ID derived from the caller's request ID, so a retried seal finds the first one."""
    return "seal-" + W.sha_bytes(("seal:" + request_id).encode())[:16]


def digest(nonce, claim):
    return W.sha_bytes((nonce + "\n" + claim).encode())


def seal(wd, commission, claim, sealed_by, seal_id=None, claim_record=None):
    _name("commission", commission)
    _name("sealed_by", sealed_by)
    if not isinstance(claim, str) or not claim.strip() or len(claim) > MAX_CLAIM:
        raise SystemExit(f"claim: required, text of 1-{MAX_CLAIM} characters")
    if claim_record is not None and (not isinstance(claim_record, str) or not claim_record.strip()
                                     or len(claim_record) > C.MAX):
        raise SystemExit(f"claim_record: text of 1-{C.MAX} characters")
    seal_id = seal_id or "seal-" + secrets.token_hex(8)
    if not SEAL_RE.match(seal_id):
        raise SystemExit("seal_id: 'seal-' followed by 16 lowercase hex digits (assigned by the bank)")
    with W._session(wd) as (wd, L):
        s = W.state(L)
        if seal_id in s["seals"]:
            prev = s["seals"][seal_id][1]
            stored = json.loads((wd / prev["stored"]).read_text())
            if stored["claim"] == claim and prev["commission"] == commission and prev["sealed_by"] == sealed_by \
                    and stored.get("claim_record") == claim_record:
                return {"seal_id": seal_id, "seq": prev["seq"], "claim_digest": prev["claim_digest"], "replayed": True}
            raise SystemExit(f"seal_id: {seal_id} already seals a different claim; a seal is never replaced")
        nonce = secrets.token_hex(16)
        raw = json.dumps({"seal_id": seal_id, "commission": commission, "sealed_by": sealed_by, "nonce": nonce,
                          "claim": claim, **({"claim_record": claim_record} if claim_record else {})}, ensure_ascii=False, indent=1).encode()
        rel = Path("sealed") / f"{seal_id}.json"
        (wd / "sealed").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "seal", seal_id=seal_id, commission=commission, sealed_by=sealed_by,
                      participant_id=sealed_by, claim_digest=digest(nonce, claim),
                      digest_rule="sha256(nonce + '\\n' + claim, UTF-8); the nonce is recorded at unsealing",
                      **({"identity_digest": digest(nonce, claim_record)} if claim_record else {}),
                      stored=str(rel), stored_sha256=W.sha_bytes(raw))
    return {"seal_id": seal_id, "seq": e["seq"], "claim_digest": e["claim_digest"],
            "claim_identity": "bound: used to choose eligible families, and shown to no one until unsealing"
                              if claim_record else "none bound: draws tied to this seal cannot leave out families "
                                                   "already used for the same claim",
            "note": "the claim is held by the bank and returned to no one until answers are registered and it is "
                    "unsealed; tie draws to it with seal_id"}


def _drawn(s, rid):
    return rid in s["preregistrations"] or rid in s["selections"]


def register_answers(wd, request_id, answers, participant_id):
    _name("participant_id", participant_id)
    if answers is None or (isinstance(answers, (str, list, dict)) and not answers):
        raise SystemExit("answers: required (text, a list or an object; not empty)")
    raw = W.canon(answers)
    if len(raw) > MAX_ANSWERS:
        raise SystemExit(f"answers: at most {MAX_ANSWERS} bytes as JSON")
    with W._session(wd) as (wd, L):
        s = W.state(L)
        if not _drawn(s, request_id):
            raise SystemExit(f"request_id: no draw {request_id!r} in this ledger")
        if request_id not in s["openings"]:
            raise SystemExit(f"request_id: draw {request_id} has not been opened, so there is nothing to answer yet")
        if request_id in s["closings"] and request_id not in s["answers"]:
            raise SystemExit(f"request_id: draw {request_id} was closed at ledger seq {s['closings'][request_id].get('seq')}; "
                             "answers are registered before a draw is closed")
        sid = s["seal_links"].get(request_id)
        if sid in s["seals"] and s["seals"][sid][1].get("sealed_by") == participant_id:
            raise SystemExit(f"participant_id: {participant_id} sealed the claim tied to this draw ({sid}) and has seen it, "
                             "so its answers would not be blind; a participant who has not seen the claim answers")
        if request_id in s["answers"]:
            prev = s["answers"][request_id][1]
            if prev["answers_sha256"] == W.sha_bytes(raw):
                return {"request_id": request_id, "seq": prev["seq"], "answers_sha256": prev["answers_sha256"],
                        "replayed": True}
            raise SystemExit(f"answers: answers for {request_id} were registered at ledger seq {prev['seq']} and are "
                             "immutable; add to them with bank_amend")
        rel = Path("answers") / f"{request_id}.json"
        (wd / "answers").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "answers", batch=request_id, seal_id=s["seal_links"].get(request_id),
                      participant_id=participant_id, answers_sha256=W.sha_bytes(raw), stored=str(rel),
                      stored_sha256=W.sha_bytes(raw), sealed_claim_released=bool(
                          s["seal_links"].get(request_id) and s["unseals"].get(s["seal_links"][request_id])))
    return {"request_id": request_id, "seq": e["seq"], "answers_sha256": e["answers_sha256"],
            "seal_id": e["seal_id"], "note": "registered; immutable (use bank_amend to add a dated note)"}


def _blocking(s, seal_id):
    """Draws tied to the seal that would lose their blindness if it were unsealed now: no answers registered, and
    not a draw whose every selection attempt failed (that one can never be opened once the seal is spent)."""
    out = []
    for rid, sid in s["seal_links"].items():
        if sid != seal_id or rid in s["answers"]:
            continue
        if rid not in s["selections"] and s["select_failures"].get(rid):
            continue
        out.append(rid)
    return sorted(out)


def unseal(wd, seal_id, request_id, participant_id):
    _name("participant_id", participant_id)
    with W._session(wd) as (wd, L):
        s = W.state(L)
        if seal_id not in s["seals"]:
            raise SystemExit(f"seal_id: no seal {seal_id!r} in this ledger")
        if s["seal_links"].get(request_id) != seal_id:
            raise SystemExit(f"request_id: draw {request_id!r} is not tied to seal {seal_id}")
        if request_id not in s["answers"]:
            raise SystemExit(f"request_id: no answers are registered for draw {request_id}; register the blind "
                             "answers with bank_answers before unsealing")
        block = _blocking(s, seal_id)
        if block:
            raise SystemExit(f"seal_id: other draws tied to seal {seal_id} have no registered answers yet "
                             f"({', '.join(block)}); unsealing now would end their blindness")
        sp, se = s["seals"][seal_id]
        p = wd / se["stored"]
        if not p.exists() or W.sha_bytes(p.read_bytes()) != se["stored_sha256"]:
            raise SystemExit("seal_id: the sealed claim is not present in this working directory or does not match "
                             "the ledger (restore its protected artifacts)")
        st = json.loads(p.read_text())
        if digest(st["nonce"], st["claim"]) != se["claim_digest"]:
            raise SystemExit("seal_id: the stored claim does not match its sealed digest")
        ref = st.get("claim_record")
        if (digest(st["nonce"], ref) if ref else None) != se.get("identity_digest"):
            raise SystemExit("seal_id: the stored claim identity does not match its sealed digest")
        ap, ae = s["answers"][request_id]
        e = W._append(wd, L, "unseal", batch=request_id, seal_id=seal_id, participant_id=participant_id,
                      answers_seq=ae.get("seq"), answers_sha256=ae["answers_sha256"], nonce=st["nonce"],
                      claim_digest=se["claim_digest"], claim_sha256=W.sha_bytes(st["claim"].encode()),
                      **({"claim_record": ref} if ref else {}), first_unsealing=not s["unseals"].get(seal_id))
    return {"seal_id": seal_id, "request_id": request_id, "claim": st["claim"], "commission": st["commission"],
            **({"claim_record": ref, "claim_now": C.now(ref)} if ref else {}), "sealed_by": st["sealed_by"], "seq": e["seq"], "nonce": st["nonce"], "claim_digest": se["claim_digest"],
            "order": seal_order(W._ledger(wd), request_id)["order"]}


def amend(wd, request_id, note, participant_id):
    _name("participant_id", participant_id)
    if not isinstance(note, str) or not note.strip() or len(note) > MAX_NOTE:
        raise SystemExit(f"note: required, text of 1-{MAX_NOTE} characters")
    with W._session(wd) as (wd, L):
        s = W.state(L)
        if request_id not in s["answers"]:
            raise SystemExit(f"request_id: no answers are registered for draw {request_id!r}; an amendment is "
                             "appended to registered answers")
        n = len(s["amendments"].get(request_id, []))
        raw = json.dumps({"request_id": request_id, "amends_answers_sha256": s["answers"][request_id][1]["answers_sha256"],
                          "participant_id": participant_id, "at": W.now(), "note": note},
                         ensure_ascii=False, indent=1).encode()
        rel = Path("answers") / f"{request_id}.amend-{n + 1:03d}.json"
        (wd / "answers").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        sid = s["seal_links"].get(request_id)
        e = W._append(wd, L, "amend", batch=request_id, seal_id=sid, participant_id=participant_id,
                      note_sha256=W.sha_bytes(note.encode()), stored=str(rel), stored_sha256=W.sha_bytes(raw),
                      after_unsealing=bool(sid and s["unseals"].get(sid)))
    return {"request_id": request_id, "seq": e["seq"], "at": e["at"], "after_unsealing": e["after_unsealing"],
            "note": "appended; the registered answers are unchanged"}


def seal_order(L, request_id):
    """The ledger's record of one sealed draw, in order, and whether its answers precede the seal's unsealing."""
    s = W.state(L)
    sid = s["seal_links"].get(request_id)
    if not sid:
        return {"request_id": request_id, "sealed": False}
    pos = {}
    for p, e in W.positioned(L):
        if e.get("event") == "preregister" and e.get("prereg_id") == request_id:
            pos.setdefault("draw_registered", p)
    seal_p = s["seals"][sid][0] if sid in s["seals"] else None
    ans = s["answers"].get(request_id)
    uns = s["unseals"].get(sid, [])
    first_un = min((p for p, _ in uns), default=None)
    steps = [("sealed", seal_p), ("draw_registered", pos.get("draw_registered")), ("answers_registered", ans[0] if ans else None)]
    steps += [(f"unsealed (for {e['batch']})", p) for p, e in uns]
    steps += [("amended", p) for p, _ in s["amendments"].get(request_id, [])]
    steps = sorted([(p, n) for n, p in steps if p is not None])
    if ans and first_un is not None:
        order = ("ok: answers registered before the seal was unsealed" if ans[0] < first_un else
                 "VIOLATED: the seal was unsealed before these answers were registered")
    elif first_un is not None:
        order = "VIOLATED: the seal was unsealed and this draw has no registered answers"
    elif ans:
        order = "answers registered; claim still sealed"
    else:
        order = "claim sealed; answers not yet registered"
    return {"request_id": request_id, "sealed": True, "seal_id": sid, "order": order,
            "sequence": [{"step": n, "position": list(p)} for p, n in steps],
            "position_note": "positions are ledger seqs; an event imported by a reconciliation is placed at that "
                             "reconcile's seq, followed by its index in the imported events"}
