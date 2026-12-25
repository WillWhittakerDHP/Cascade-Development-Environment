"""Gen 9 case bank: mechanical working-copy workflow around the ORIGINAL sampler (unchanged bytes).

Layout of a bank working directory (WD); every path recorded in the ledger is relative to WD:
  WD/original/                 exact companion contents, read-only, digests verified (narratives: protected)
  WD/working/collection.json   the designated writable working collection (narratives: protected, same
                               access level as the bank — never hand this file to a blinded reader)
  WD/LEDGER.json               the Lab ledger, schema CASCADELAB-BANK-LEDGER-2: a header plus a hash-chained
                               event list.  All ledger state (preregistrations, exclusions, imports,
                               reservations, openings, closings, readings, reconciliations) is DERIVED
                               from the events; nothing else in the file is trusted.
  WD/prereg/<id>.json          immutable preregistration bytes (SHA-256 in the event)
  WD/opened/<batch>.json       the sampler's output on opening (originals: protected; for the reader stage)
  WD/packets/, WD/records/     reader packets (originals + neutral questions) and frozen records (digests chained)
  WD/.journal.json             present only while a sampler mutation is in flight (see `_recover`)

All selection/opening/closing/usage import is done by `original/tools/case_bank.py` as a subprocess; this
module never re-implements selection, never reads case descriptions except to copy an opened batch into a
reader packet, and never resets usage.

Policies enforced mechanically (bank guide, standing draw protocol, PROCEDURE.md):
  * preregistration (claim, scope, candidate SHA-256, counterexample criterion, rule, seed, kind, role,
    participant) before selection; selection reads the stored registered bytes, not the ledger;
  * exclusions derived from events (known prior selections, families to reconcile, reconciled branch draws;
    1.17.0: an earlier Lab draw only for draws in its line of work or for its claim record, or while it is open,
    `draw_excluded_for`) and injected into an *evaluation* rule's usage_review; a discovery draw cannot
    exclude families in the original sampler, so it is refused unless explicitly labelled exploratory;
  * while any history item is unresolved every draw is labelled `exploratory` — never fresh, unseen or
    holdout; the unresolved list comes from code, and an item is retired only by a source-bound evidence
    event plus a review event by a different participant (no toggle);
  * a sampler mutation is journalled, so an interrupted command never silently loses an exposure;
  * generated variants and native regressions are never recorded as family draws;
  * 1.2.0: a single-case opening or shelf search records `exclusion: participant-commission` and excludes its
    families only from evaluation draws by that participant under that commission (`excluded_for`); openings without
    that field (1.1.0) get the same scoping from 1.2.1 (none if they recorded no commission); 1.2.1: authoring
    (`add_case`) and an outside use (`note_use`) are recorded and exclude nothing; a draw tied to a seal (`seal_id` in the
    preregistration) cannot be registered, selected or first opened once that seal has been unsealed (sealed.py).

Threat boundary.  The hash chain detects any change to an event relative to a head digest that was recorded
elsewhere (a checkpoint).  It cannot detect a consistently re-hashed forgery of the whole file unless the
verifier is given a trusted checkpoint (`--trust HEAD`) that the forgery does not contain.
"""
import base64
import contextlib
import datetime as dt
import fcntl
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import uuid
import zipfile
from pathlib import Path

from .. import (BANK_ARCHIVE, BANK_ARCHIVE_SHA256, BANK_CASEBOOK_SAMPLER_SHA256, BANK_COLLECTION_SHA256,
                BANK_SAMPLER_SHA256, BANK_TESTS_SHA256, LAB_ID)
from ..env import LAB_ROOT, sha256_file
from . import claims as C

SCHEMA = "CASCADELAB-BANK-LEDGER-2"
SCHEMA_V1 = "CASCADELAB-BANK-LEDGER-1"
HEADER_KEYS = {"schema", "lab_created", "ledger_id", "kind", "created_at", "archive_sha256",
               "frozen_collection_sha256", "sampler_sha256", "tests_sha256", "synthetic_n_cases", "genesis_sha256",
               "branch", "events", "NOTICE"}

UNRESOLVED_DEFAULT = [
    {"item": "D1/D2 recorder draws", "status": "unresolved",
     "detail": "opened per Book III register; selection metadata/IDs not in supplied evidence; not holdouts"},
    {"item": "D3 registration and reservations (PA-F01)", "status": "unresolved",
     "detail": "described as frozen and unopened; exact registration/reservation file absent; do not open, "
               "invent or call a new challenge D3"},
    {"item": "maintained Mac ledger after 2026-11-18 freeze", "status": "unavailable",
     "detail": "later usage outside supplied history unknown; no unseen/fresh claim possible"},
]
SYNTHETIC_UNRESOLVED = [{"item": "synthetic unresolved history", "status": "unresolved", "detail": "test"}]
SYNTHETIC_NOTICE = ("SYNTHETIC TEST LEDGER — synthetic cases only; this is NOT the real Gen 9 ledger and none of "
                    "its draws, exposures or reconciliations concern real cases")
ROLES = ("lead", "investigator", "subagent", "critic", "reviewer", "reader", "coordinator", "other")
RECORD_KINDS = ("questions", "reading", "formalization", "comparison", "supply", "regression", "outcome", "note")
PREREG_NEED = ("prereg_id", "claim", "scope", "candidate_sha256", "counterexample_criterion", "rule", "seed", "kind",
               "batch_id", "commission", "role", "participant_id", "purpose")


class SamplerFailed(SystemExit):
    """The original sampler exited nonzero: nothing is recorded as done (CLI exits nonzero)."""


class LedgerError(SystemExit):
    """Ledger refused: broken chain, foreign identity, missing parent, or a conflict that needs review."""


# ----------------------------------------------------------------------------------------------- basics

def now():
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%S.%fZ")


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def _sampler(wd):
    return Path(wd).resolve() / "original" / "tools" / "case_bank.py"


def casebook_sampler():
    """The casebook sampler (1.13.0): the original plus a recorded population; used only for a draw whose rule names
    one. Its digest is pinned, like the original's."""
    p = Path(__file__).resolve().parent / "casebook_sampler.py"
    if sha256_file(p) != BANK_CASEBOOK_SAMPLER_SHA256:
        raise SamplerFailed("casebook sampler digest differs from the pinned BANK_CASEBOOK_SAMPLER_SHA256")
    return p


def _rule_population(wd, batch):
    """A batch's recorded population, from the collection's own batch record (present after any restore)."""
    d = json.loads(_coll(wd).read_text())
    b = next((x for x in d.get("batches", []) if x["id"] == batch), None)
    return (b or {}).get("rule", {}).get("population")


def _coll(wd):
    return Path(wd).resolve() / "working" / "collection.json"


def _run_sampler(wd, *args, collection=None, sampler=None):
    wd = Path(wd).resolve()
    cmd = [sys.executable, "-I", "-B", str(sampler or _sampler(wd)), str(collection or _coll(wd)), *args]
    p = subprocess.run(cmd, capture_output=True, text=True, cwd=str(wd / "working"))
    rel = [os.path.relpath(c, wd) if os.path.isabs(c) and c.startswith(str(wd)) else c for c in cmd[2:]]
    return {"cmd": rel, "exit": p.returncode, "stdout": p.stdout, "stderr": p.stderr}


def _require_ok(r, what):
    if r["exit"] != 0:
        raise SamplerFailed(f"{what}: original sampler exit {r['exit']}: {r['stderr'].strip()[-400:]}")
    return r


@contextlib.contextmanager
def _locked(wd):
    """Exclusive lock around a whole read–run–write sequence (concurrent commands on one host serialize)."""
    lp = Path(wd).resolve() / ".ledger.lock"
    with open(lp, "a+") as fh:
        fcntl.flock(fh, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(fh, fcntl.LOCK_UN)


def atomic_write(path, data):
    """Write bytes via a temporary file in the same directory, fsync, rename, fsync the directory."""
    path = Path(path)
    fd, tmp = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)
        dfd = os.open(path.parent, os.O_RDONLY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def _readonly(p):
    Path(p).chmod(stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)


# ------------------------------------------------------------------------------------- the event chain

def genesis_sha256(L):
    hdr = {k: L.get(k) for k in ("schema", "ledger_id", "kind", "created_at", "archive_sha256",
                                  "frozen_collection_sha256", "sampler_sha256", "tests_sha256", "synthetic_n_cases")}
    return sha_bytes(canon(hdr))


def event_hash(e):
    return sha_bytes(canon({k: v for k, v in e.items() if k != "hash"}))


def verify_chain(L, trust=None):
    """Recompute every hash.  `trust`: a head digest recorded outside this file (a checkpoint); it must occur
    in the chain.  Returns {ok, head, seq, problems, anchored_through}."""
    probs = []
    if L.get("schema") != SCHEMA:
        return {"ok": False, "head": None, "seq": -1, "problems": [f"schema {L.get('schema')!r} is not {SCHEMA}"]}
    extra = set(L) - HEADER_KEYS
    if extra:
        probs.append(f"unexpected ledger keys {sorted(extra)} (state is derived from events only; drift)")
    g = genesis_sha256(L)
    if L.get("genesis_sha256") != g:
        probs.append("genesis digest does not match the header")
    prev, heads = g, {g: -1}
    for i, e in enumerate(L.get("events", [])):
        if e.get("seq") != i:
            probs.append(f"event {i}: seq {e.get('seq')} out of order")
        if e.get("prev") != prev:
            probs.append(f"event {i}: prev does not link to the previous event")
        h = event_hash(e)
        if e.get("hash") != h:
            probs.append(f"event {i} ({e.get('event')}): content does not match its hash")
        prev = e.get("hash")
        heads[prev] = i
    bf = [e for e in L.get("events", []) if e.get("event") == "branch_from"]
    want_branch = bf[-1].get("branch") if bf else "main"
    if L.get("branch", "main") != want_branch:
        probs.append(f"header branch {L.get('branch')!r} differs from the chained branch_from record {want_branch!r}")
    if (L.get("kind") == "SYNTHETIC") != (L.get("NOTICE") == SYNTHETIC_NOTICE) or \
            (L.get("NOTICE") not in (None, SYNTHETIC_NOTICE)):
        probs.append("NOTICE does not match the ledger kind (it is derived from `kind`, never free text)")
    out = {"ok": not probs, "head": prev, "seq": len(L.get("events", [])) - 1, "problems": probs}
    if trust:
        if trust not in heads:
            out["ok"] = False
            out["problems"].append("trusted checkpoint is not in this history (forked, stale, or rewritten)")
        else:
            out["anchored_through"] = heads[trust]
            out["unanchored_events"] = out["seq"] - heads[trust]
    return out


def _ledger(wd):
    p = Path(wd) / "LEDGER.json"
    L = json.loads(p.read_text())
    if L.get("schema") == SCHEMA_V1:
        raise LedgerError(f"{p} is a v1 ledger; run `bank migrate {wd}` once (its events are kept verbatim)")
    return L


def _save_ledger(wd, L):
    atomic_write(Path(wd) / "LEDGER.json", json.dumps(L, indent=1, ensure_ascii=False).encode())


def _require_chain(L):
    v = verify_chain(L)
    if not v["ok"]:
        raise LedgerError("ledger chain does not verify; refusing to mutate (restore the last trusted snapshot "
                          "and reconcile): " + "; ".join(v["problems"][:5]))
    return v


def _append(wd, L, _event_name, **kw):
    ev = L["events"]
    e = {"seq": len(ev), "prev": ev[-1]["hash"] if ev else L["genesis_sha256"], "at": now(), "event": _event_name,
         "branch": L.get("branch", "main"), "collection_sha256": sha256_file(_coll(wd))}
    e.update(kw)
    e["hash"] = event_hash(e)
    ev.append(e)
    _save_ledger(wd, L)
    return e


def head(L):
    return L["events"][-1]["hash"] if L["events"] else L["genesis_sha256"]


# ---------------------------------------------------------------------------------- derived state

def unresolved(L):
    """Authoritative unresolved items: from code (never the editable file), minus items retired by an evidence
    event AND a later review event by a different participant (both inside the verified chain)."""
    base = SYNTHETIC_UNRESOLVED if L.get("kind") == "SYNTHETIC" else UNRESOLVED_DEFAULT
    ev = {}
    for e in L["events"]:
        if e["event"] == "history_evidence" and e.get("item") and e.get("exit") == 0:
            ev.setdefault(e["item"], []).append(e)
    retired = set()
    for e in L["events"]:
        if e["event"] == "review_retirement":
            src = [x for x in ev.get(e["item"], []) if x["seq"] < e["seq"] and x["seq"] == e.get("evidence_seq")]
            if src and src[0].get("participant_id") != e.get("participant_id"):
                retired.add(e["item"])
    return [dict(u) for u in base if u["item"] not in retired]


SCOPED = "participant-commission"     # 1.2.0: an exclusion that holds only for one participant within one commission


def positioned(L):
    """Every event this ledger can see, with its position: its own events at (seq,); events a reconciliation
    imported at (reconcile seq, i) after it — recursively for a reconciled branch that itself reconciled one.
    Positions order everything this ledger knows: an imported event became visible here at its reconcile."""
    out = []

    def walk(events, prefix):
        for i, e in enumerate(events):
            pos = prefix + ((e.get("seq", i),) if not prefix else (i + 1,))
            out.append((pos, e))
            if e.get("event") == "reconcile" and e.get("exit") == 0:
                walk(e.get("branch_events", []), pos)
    walk(L["events"], ())
    return out


def _positioned_state(L, s):
    """1.2.0 state that must also see reconciled branch events: single-case exposures (1.2.1: openings and searches,
    1.1.0 openings included, are scoped to their participant and commission; authoring and outside uses exclude
    nothing) and sealed claims."""
    s.update(scoped={}, seals={}, seal_links={}, answers={}, unseals={}, amendments={}, finds=[],
             reserved_families=set(), authored={}, splits=[], applied={}, applications=[])
    for pos, e in positioned(L):
        k = e.get("event")
        ok = e.get("exit", 0) == 0
        # 1.16.0: a split moves a case into a new family that carries the old family's exposure
        if k == "add_case" and ok and e.get("split_of") and e.get("family"):
            s["splits"].append((e["split_of"].get("family"), e["family"]))
        elif k == "split_family" and e.get("family_from") and e.get("family_to"):
            s["splits"].append((e["family_from"], e["family_to"]))
        if k == "open_case" and ok and e.get("family"):
            # 1.2.1: every opening, 1.1.0 ones included, excludes the family only from evaluation draws
            # by its reader under its commission; an opening that recorded no commission excludes nothing.
            if e.get("participant_id") and e.get("commission"):
                s["scoped"].setdefault((e["participant_id"], e["commission"]), set()).add(e["family"])
        # add_case (authoring) and note_use (an outside use): recorded and shown by exposure; they exclude nothing by
        # themselves (1.2.1). 1.13.0: authoring is recorded with its origin, which `select` uses (see `authored_for`).
        elif k in ("add_case", "authored_origin") and ok and e.get("family"):
            s["authored"].setdefault(e["family"], []).append(
                {"case_id": e.get("case_id"), "participant_id": e.get("participant_id"), "at": e.get("at"),
                 **{x: e["origin"][x] for x in ("commission", "developed_for", "claim_record")
                    if (e.get("origin") or {}).get(x)}})
        elif k == "application" and ok and e.get("family"):      # 1.20.0: used with these declarations
            s["applied"].setdefault(e["family"], []).append(
                {x: e.get(x) for x in ("application_id", "case_id", "participant_id", "commission", "relation")}
                | {"claims": list(dict.fromkeys([e["claim_record"], *e.get("declarations", [])]))})
            s["applications"].append((pos, e))
        elif k == "find" and ok:
            s["finds"].append((pos, e))
            for x in e.get("results", []):
                s["scoped"].setdefault((e["participant_id"], e["commission"]), set()).add(x["family"])
        elif k == "seal" and ok:
            s["seals"].setdefault(e["seal_id"], (pos, e))
        elif k == "preregister" and e.get("seal_id"):
            s["seal_links"].setdefault(e["prereg_id"], e["seal_id"])
        elif k == "answers" and ok:
            s["answers"].setdefault(e["batch"], (pos, e))
        elif k == "unseal" and ok:
            s["unseals"].setdefault(e["seal_id"], []).append((pos, e))
        elif k == "amend" and ok:
            s["amendments"].setdefault(e["batch"], []).append((pos, e))
        if k in ("history_evidence", "reconcile") and ok:
            s["reserved_families"] |= set(e.get("families_reserved", []))
    return s


def authored_for(s, claim_record=None, participant_id=None, commission=None):
    """Families with a case authored in the bank for this claim record, or by this participant in this commission
    (1.13.0: a case made to develop a claim cannot later become independent evidence for it). Claim-relative
    independence in general is not decidable here: draw provenance shows every authored origin for judgment.
    1.20.0: a case applied to the claim's declaration, or used to build its construction, is likewise no independent
    evidence for it. Claims are compared through the resolver (claims.py), whoever made the case and wherever.
    1.22.0: an origin's `developed_for` may list several; each counts. Written before, it is text and matches nothing."""
    out = {f for f, uses in s.get("applied", {}).items() for u in uses
           if any(C.may_be_same(claim_record, c) for c in u["claims"])}
    for f, origins in s.get("authored", {}).items():
        for o in origins:
            named = o.get("developed_for")
            if any(C.may_be_same(claim_record, c) for c in [o.get("claim_record"), *(named if isinstance(named, list) else ())]) or \
                    (participant_id and commission and o.get("participant_id") == participant_id
                     and o.get("commission") == commission):
                out.add(f)
    return out


def excluded_for(s, participant_id, commission, line=None, claim_record=None):
    """Families excluded from an evaluation draw by `participant_id` under `commission`: the global set, what this
    participant opened or found for reference under this commission (and nowhere else), and (1.17.0) the families
    of earlier draws in this commission's line of work or for this claim record (`draw_excluded_for`)."""
    return (set(s["excluded"]) | s["scoped"].get((participant_id, commission), set())
            | draw_excluded_for(s, commission, line, claim_record))


def draw_excluded_for(s, commission, line=None, claim_record=None):
    """1.17.0 (a used case is marked, not disabled). A family drawn in a Lab draw is excluded
    from a later draw only where that draw could not be independent of the earlier one:
      - the earlier draw is still open (not closed): held for everyone, as the sampler reserves it;
      - the two draws are in one line of work: either commission is the other's, or one it continues
        (`line` is the drawing commission followed by every commission it continues; the research memory's
        `chain`, the same line within which reviews do not count as independent);
      - both name the same claim record.
    Otherwise the family stays drawable: its earlier use is recorded and shown in provenance and exposure.
    Draws whose claim record is only in the stored preregistration need `fill_draw_claims` first."""
    line = set(line or ([commission] if commission else []))
    out = set()
    for d in s.get("draws", {}).values():
        if (not d["closed"] or d["commission"] in line or (commission and commission in d["line"])
                or C.may_be_same(claim_record, d.get("claim_record"))
                or d.get("claim_record_unknown")):          # fail closed: a claim record we cannot read
            out |= d["families"]
    return out


def draws_released_for(s, commission, line=None, claim_record=None):
    """Families of closed earlier draws that this draw may draw again (recorded in its provenance)."""
    every = set().union(*(d["selected"] for d in s.get("draws", {}).values())) if s.get("draws") else set()
    return every - draw_excluded_for(s, commission, line, claim_record) - set(s["excluded"])


def fill_draw_claims(wd, s):
    """Draws registered before 1.17.0 keep their claim record only in the stored preregistration: read it there.
    1.20.0: a draw tied to a seal that binds a claim identity takes it from the sealed file, never from the ledger."""
    for d in s.get("draws", {}).values():
        if d.get("seal_id"):
            ref, known = seal_identity(wd, s, d["seal_id"])
            if not known:
                d.update(claim_record="", claim_record_unknown=True)
                continue
            if ref:
                d["claim_record"] = ref
                continue
        if d.get("claim_record") is None and d.get("stored"):
            p = Path(wd) / d["stored"]
            try:
                d["claim_record"] = json.loads(p.read_text()).get("claim_record") or ""
            except (OSError, ValueError, AttributeError):
                d["claim_record"] = ""
                d["claim_record_unknown"] = True     # excluded from every draw rather than silently released
    return s


def seal_identity(wd, s, seal_id):
    """(claim record bound privately in a seal or None, whether that is known here). 1.20.0. For eligibility only:
    nothing derived from it is shown while the seal is unopened (see `sealed_view`)."""
    if seal_id not in s["seals"]:
        return None, False
    e = s["seals"][seal_id][1]
    if not e.get("identity_digest"):
        return None, True
    try:
        raw = (Path(wd) / e["stored"]).read_bytes()
        st = json.loads(raw)
        if sha_bytes(raw) == e["stored_sha256"] and st.get("claim_record"):
            return st["claim_record"], True
    except (OSError, ValueError):
        pass
    return None, False


CLAIM_DERIVED = ("draw_excluded_families", "authored_excluded_families", "earlier_drawn_families_drawable",
                 "drawable_without_claim_identity")


def sealed_view(s, batch, events, rule):
    """(events, rule, note) of one draw without what would disclose a sealed identity (1.20.0). Which families were
    left out shows which earlier families share the draw's claim. So a draw under an unopened seal shows none of it,
    and any other draw lists no family drawn under an unopened seal, saying the same whether or not it was left out."""
    def unopened(sid):
        return sid in s["seals"] and not s["unseals"].get(sid)
    own = unopened(s["seal_links"].get(batch))
    held = set() if own else set().union(*(d["families"] for b, d in s["draws"].items() if b != batch and unopened(d.get("seal_id"))
                                           and s["seals"][d["seal_id"]][1].get("identity_digest")))
    if not own and not held:
        return events, rule, None
    drop = (*CLAIM_DERIVED, "claim_record") if own else ()
    events = [{k: ([f for f in v if f not in held] if k in CLAIM_DERIVED else v) for k, v in e.items() if k not in drop}
              for e in events]
    rule = json.loads(json.dumps(rule))
    review = ((rule or {}).get("evaluation") or {}).get("usage_review")
    if review:
        review["basis"] = "withheld"
        review["excluded_families"] = "withheld" if own else [f for f in review.get("excluded_families", []) if f not in held]
    return events, rule, ("which families were left out, and why, until this draw's seal is opened" if own else
                          f"whether {len(held)} families drawn under a seal still unopened were left out of this draw")


def state(L):
    """Everything the workflow needs, derived from the events alone."""
    s = {"preregistrations": {}, "excluded": set(), "basis": [], "imports": [], "selections": {}, "openings": {},
         "closings": {}, "records": [], "packets": [], "conflicts": [], "reconciled_heads": set(), "branches": {},
         "recovered_batches": {}, "reconciled_event_hashes": set(), "reconciled_preregs": {}, "select_failures": {}}
    _positioned_state(L, s)
    for e in L["events"]:
        k = e["event"]
        if k == "import_history" and e.get("exit") == 0:
            s["imports"].append(e)
            s["excluded"] |= set(e.get("families_selected", [])) | set(e.get("families_to_reconcile", []))
            if e.get("basis"):
                s["basis"].append(e["basis"])
        elif k == "history_evidence" and e.get("exit") == 0:
            s["excluded"] |= set(e.get("families_exposed", [])) | set(e.get("families_reserved", []))
            s["basis"].append(f"history evidence {e.get('evidence_sha256', '')[:12]}… for {e.get('item')}")
        elif k == "preregister":
            s["preregistrations"][e["prereg_id"]] = e
        elif k == "select":
            if e.get("exit") == 0:
                s["selections"][e["batch"]] = e      # 1.17.0: scoped by `draw_excluded_for`, not global
            else:
                s["select_failures"].setdefault(e.get("prereg_id"), []).append(e)
        elif k == "open_batch" and e.get("exit") == 0:
            s["openings"].setdefault(e["batch"], []).append(e)
        # open_case / note_use / add_case: see _positioned_state (openings scoped; authoring, outside uses: nothing)
        elif k == "close_batch" and e.get("exit") == 0:
            s["closings"][e["batch"]] = e
        elif k == "record":
            s["records"].append(e)
        elif k == "reader_packet":
            s["packets"].append(e)
        elif k == "recovered_interrupted":
            ch = e.get("changes", {})
            for b in ch.get("new_batches", []) + ch.get("changed_batches", []):
                s["excluded"] |= set(b.get("families", []))
                s["recovered_batches"][b["batch"]] = e
            s["excluded"] |= set(ch.get("families_of_changed_cases", []))
            s["excluded"] |= set(e.get("journalled_families", []))
        elif k == "reconcile":
            s["reconciled_heads"].add(e.get("branch_head"))
            s["reconciled_event_hashes"] |= {x["hash"] for x in e.get("branch_events", [])}
            for pid, x in (e.get("branch_preregistrations") or {}).items():
                s["reconciled_preregs"].setdefault(pid, []).append(x)
            s["branches"][e.get("from_branch")] = e
            s["excluded"] |= set(e.get("families_exposed", [])) | set(e.get("families_reserved", []))
            s["conflicts"] += [dict(c, reconcile_seq=e["seq"]) for c in e.get("conflicts", [])]
            if e.get("families_exposed") or e.get("families_reserved"):
                s["basis"].append(f"reconciled branch {e.get('from_branch')} (head {str(e.get('branch_head'))[:12]}…)")
        elif k == "migrated_from_v1":
            s["excluded"] |= set(e.get("v1_excluded_families", []))
            s["basis"] += e.get("v1_basis", [])
    s["draws"] = {}
    for batch, e in s["selections"].items():
        pre = s["preregistrations"].get(e.get("prereg_id"), {})
        c = pre.get("commission")
        picked = {x["family"] for x in e.get("selected", []) if x.get("family")}
        s["draws"][batch] = {"families": set(picked), "selected": picked,   # `families` gains split descendants
                             "commission": c, "line": pre.get("commission_line") or ([c] if c else []),
                             "claim_record": pre.get("claim_record"), "stored": pre.get("stored"),
                             "seal_id": pre.get("seal_id"),
                             "closed": batch in s["closings"]}
    _inherit_split_exposure(s)
    return s


def split_descendants(s, families):
    """`families` with every family split from them, transitively (1.16.0)."""
    kids = {}
    for a, b in s.get("splits", []):
        kids.setdefault(a, set()).add(b)
    out, todo = set(families), list(families)
    while todo:
        for b in kids.get(todo.pop(), ()):
            if b not in out:
                out.add(b)
                todo.append(b)
    return out


def _inherit_split_exposure(s):
    """A family split from another carries all of that family's exposure (1.16.0):
    global exclusions, each reference opening's scoped exclusion (for its reader and commission), reserved families
    and authored origins. Inheritance is conservative and permanent: exposure the old family gains after the split
    also reaches the new one, since the two shared variants until the split. Exposure of the new family does not
    flow back. Earlier draws are untouched: their rules recorded their exclusions."""
    if not s.get("splits"):
        return
    s["excluded"] = split_descendants(s, s["excluded"])
    s["reserved_families"] = split_descendants(s, s["reserved_families"])
    s["scoped"] = {k: split_descendants(s, v) for k, v in s["scoped"].items()}
    for d in s.get("draws", {}).values():          # 1.17.0: a draw's scoped exclusion reaches split families too
        d["families"] = split_descendants(s, d["families"])
    for a, b in s["splits"]:
        for f in split_descendants(s, {b}):
            for u in s["applied"].get(a, []):
                if u not in s["applied"].setdefault(f, []):
                    s["applied"][f].append(u)
            have = s["authored"].setdefault(f, [])
            for o in list(s["authored"].get(a, [])):
                inh = dict(o, inherited_from_family=o.get("inherited_from_family", a))
                if inh not in have:
                    have.append(inh)


def collection_batch_families(path, lab_draws=()):
    """Families in every batch recorded in a collection (metadata only; no narratives).  1.17.0: batches drawn by
    this Lab (`lab_draws`, the ledger's selections) are left out here; `draw_excluded_for` scopes them."""
    d = json.loads(Path(path).read_text())
    skip = set(lab_draws)
    return {x["family"] for b in d.get("batches", []) if b.get("id") not in skip
            for x in b.get("selected", []) if x.get("family")}


# --------------------------------------------------------------------------- journal and recovery

def _journal(wd):
    return Path(wd) / ".journal.json"


def _metadata_view(raw):
    """The mutable, non-narrative part of a collection: batches, usage notes, outside openings."""
    d = json.loads(raw)
    return ({b["id"]: b for b in d.get("batches", [])},
            {c["id"]: (c.get("usage_notes", []), c.get("opened_outside_batches", [])) for c in d.get("cases", [])})


def metadata_changes(before_raw, after_raw):
    b0, c0 = _metadata_view(before_raw)
    b1, c1 = _metadata_view(after_raw)
    out = {"new_batches": [], "changed_batches": [], "usage_notes_added": 0, "outside_openings_added": 0,
           "cases_changed": []}
    for bid, b in b1.items():
        fam = sorted({x["family"] for x in b.get("selected", [])})
        if bid not in b0:
            out["new_batches"].append({"batch": bid, "state": b.get("state"), "families": fam,
                                       "opened_at": b.get("opened_at")})
        elif b != b0[bid]:
            out["changed_batches"].append({"batch": bid, "state_before": b0[bid].get("state"),
                                           "state_after": b.get("state"), "families": fam,
                                           "opened_at": b.get("opened_at")})
    fam = {c["id"]: c.get("family") for c in json.loads(after_raw).get("cases", [])}
    for cid, (u, o) in c1.items():
        u0, o0 = c0.get(cid, ([], []))
        if len(u) != len(u0) or len(o) != len(o0):
            out["usage_notes_added"] += max(0, len(u) - len(u0))
            out["outside_openings_added"] += max(0, len(o) - len(o0))
            out["cases_changed"].append(cid)
    out["cases_added"] = sorted(set(c1) - set(c0))
    out["cases_changed"] += [c for c in out["cases_added"] if c not in out["cases_changed"]]
    out["families_of_changed_cases"] = sorted({fam[c] for c in out["cases_changed"] if fam.get(c)})
    return out


def _recover(wd, L):
    """A journal left behind means a command was interrupted around a sampler mutation.  Record what actually
    happened to the collection (an exposure is never dropped), then clear the journal."""
    jp = _journal(wd)
    if not jp.exists():
        return None
    j = json.loads(jp.read_text())
    before = Path(wd) / j["before_copy"]
    if any(e.get("journal_id") == j["journal_id"] for e in L["events"]):
        res = {"journal_id": j["journal_id"], "action": "already recorded; journal cleared"}
    else:
        cur = sha256_file(_coll(wd))
        if cur == j["collection_before_sha256"]:
            e = _append(wd, L, "interrupted_no_effect", journal_id=j["journal_id"], op=j["op"], args=j["args"],
                        started_at=j["started_at"], role=j.get("role"), participant_id=j.get("participant_id"),
                        journalled_families=j.get("families", []))
        else:
            ch = metadata_changes(before.read_bytes(), _coll(wd).read_bytes()) if before.exists() else \
                {"unavailable": "before-copy missing; only digests are known"}
            e = _append(wd, L, "recovered_interrupted", journal_id=j["journal_id"], op=j["op"], args=j["args"],
                        started_at=j["started_at"], collection_before_sha256=j["collection_before_sha256"],
                        changes=ch, role=j.get("role"), participant_id=j.get("participant_id"),
                        journalled_families=j.get("families", []),
                        note="the mutation completed but the command did not record it; the change is "
                             "recorded here from the collection itself.  Sampler stdout was lost: for an opening, "
                             "re-run open-batch to regenerate the reader stage (no new exposure).")
        res = {"journal_id": j["journal_id"], "action": e["event"], "seq": e["seq"]}
    if before.exists():
        before.chmod(0o644)
        before.unlink()
    jp.unlink()
    return res


def _journalled(wd, L, op, args, action, record, role=None, participant_id=None, families=()):
    """Run one collection mutation under the journal.  `action()` mutates; `record(result)` returns the event
    payload.  If the process dies in between, the next command's `_recover` records what actually happened."""
    jid = uuid.uuid4().hex
    bc = Path("working") / f".journal_before_{jid}.json"
    shutil.copyfile(_coll(wd), Path(wd) / bc)
    atomic_write(_journal(wd), json.dumps({"journal_id": jid, "op": op, "args": list(args), "started_at": now(),
                                           "collection_before_sha256": sha256_file(_coll(wd)), "before_copy": str(bc),
                                           "head": head(L), "role": role, "participant_id": participant_id,
                                           "families": sorted(families)}).encode())
    r = action()
    if os.environ.get("CASCADELAB_TEST_CRASH_AFTER_SAMPLER") == op:      # test hook: simulate an interruption
        os._exit(77)
    payload = record(r)
    e = _append(wd, L, op, journal_id=jid, **payload)
    (Path(wd) / bc).unlink()
    _journal(wd).unlink()
    return r, e


def _mutate(wd, L, op, args, record, role=None, participant_id=None, sampler=None):
    """Run one sampler mutation under the journal (the ORIGINAL sampler unless a casebook draw names its own)."""
    return _journalled(wd, L, op, args, lambda: _run_sampler(wd, *args, sampler=sampler), record, role, participant_id)


@contextlib.contextmanager
def _session(wd):
    """Lock, load, verify the chain, recover an interrupted command; yield the ledger."""
    wd = Path(wd).resolve()
    with _locked(wd):
        L = _ledger(wd)
        _require_chain(L)
        _recover(wd, L)
        last = L["events"][-1]["collection_sha256"] if L["events"] else None
        if last and sha256_file(_coll(wd)) != last:
            raise LedgerError("working collection differs from the ledger's last recorded state (changed outside the "
                              "Lab: a sync rollback, stale copy or another writer).  Nothing is mutated; restore the "
                              "last snapshot or reconcile the other copy — never continue on top of it")
        ho = [e for e in L["events"] if e["event"] in ("handoff", "restored", "reference_copy", "branch_from")]
        if ho and ho[-1]["event"] in ("handoff", "reference_copy"):
            raise LedgerError(("this working directory handed its authority on" if ho[-1]["event"] == "handoff" else
                               "this is a read-only reference copy (its snapshot was not handed off)") +
                              f" (event seq {ho[-1]['seq']}); continue in the designated copy, or use `bank branch`")
        yield wd, L


# ------------------------------------------------------------------------------------------- creation

def _header(kind, archive_sha, frozen_sha, n_cases=None):
    L = {"schema": SCHEMA, "lab_created": LAB_ID, "ledger_id": uuid.uuid4().hex, "kind": kind, "created_at": now(),
         "archive_sha256": archive_sha, "frozen_collection_sha256": frozen_sha, "sampler_sha256": BANK_SAMPLER_SHA256,
         "tests_sha256": BANK_TESTS_SHA256, "synthetic_n_cases": n_cases, "branch": "main", "events": []}
    if kind == "SYNTHETIC":
        L["NOTICE"] = SYNTHETIC_NOTICE
    L["genesis_sha256"] = genesis_sha256(L)
    return L


def protected_archive_candidates():
    """Where an authorized session keeps the frozen companion, OUTSIDE any Git checkout: $CASCADE_BANK_ARCHIVE, then
    $CASCADE_HOME/protected/ (default ~/.cascade/protected/), then the Lab's own INPUTS/ (a private Lab copy)."""
    import os
    home = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade").expanduser()
    c = [Path(os.environ["CASCADE_BANK_ARCHIVE"]).expanduser()] if os.environ.get("CASCADE_BANK_ARCHIVE") else []
    return c + [home / "protected" / BANK_ARCHIVE, LAB_ROOT / "INPUTS" / BANK_ARCHIVE]


PRIOR_METADATA = "KNOWN_PRIOR_DRAW_METADATA.json"


def protected_metadata_candidates():
    """Where an authorized session keeps the prior-draw metadata: $CASCADE_BANK_METADATA, then $CASCADE_HOME/protected/,
    then the Lab's own INPUTS/ (a private Lab copy) — the same places as the companion."""
    import os
    home = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade").expanduser()
    c = [Path(os.environ["CASCADE_BANK_METADATA"]).expanduser()] if os.environ.get("CASCADE_BANK_METADATA") else []
    return c + [home / "protected" / PRIOR_METADATA, LAB_ROOT / "INPUTS" / PRIOR_METADATA]


def default_metadata():
    c = protected_metadata_candidates()
    return next((p for p in c if p.is_file()), c[-1])


def real_ledger_candidates():
    """The REAL ledger a protected venue was started from: $CASCADE_BANK_LEDGER,
    then the newest CascadeBank_Ledger_REAL_*.json in $CASCADE_HOME/protected/ or the Lab's INPUTS/."""
    import os
    if os.environ.get("CASCADE_BANK_LEDGER"):
        return [Path(os.environ["CASCADE_BANK_LEDGER"]).expanduser()]
    home = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade").expanduser()
    out = []
    for d in (home / "protected", LAB_ROOT / "INPUTS"):
        out += sorted(d.glob("CascadeBank_Ledger_REAL_*.json"), reverse=True) if d.is_dir() else []
    return out


def default_real_ledger():
    c = real_ledger_candidates()
    return next((p for p in c if p.is_file()), None)


def companion_present():
    """True where the frozen companion is supplied (a protected copy); False on a shared copy, where it is withheld."""
    return any(p.is_file() for p in protected_archive_candidates())


def default_archive():
    """The first present candidate (its digest is still checked by every user), else the conventional protected path."""
    c = protected_archive_candidates()
    return next((p for p in c if p.is_file()), c[-2])


def extract_original(wd, archive=None):
    wd = Path(wd).resolve()
    archive = Path(archive) if archive else default_archive()
    if not archive.is_file():
        raise SystemExit(f"the frozen case-bank companion is not available here (looked for {BANK_ARCHIVE} at "
                         f"{', '.join(str(p) for p in protected_archive_candidates())}); it is protected material "
                         "supplied only to authorized sessions — see ledger/README.md")
    got = sha256_file(archive)
    if got != BANK_ARCHIVE_SHA256:
        raise SystemExit(f"bank archive digest {got} != {BANK_ARCHIVE_SHA256}")
    orig = wd / "original"
    orig.mkdir(parents=True)
    with zipfile.ZipFile(archive) as z:
        z.extractall(orig)
    for rel, want in {"cases/collection.json": BANK_COLLECTION_SHA256, "tools/case_bank.py": BANK_SAMPLER_SHA256,
                      "tools/test_case_bank.py": BANK_TESTS_SHA256}.items():
        if sha256_file(orig / rel) != want:
            raise SystemExit(f"{rel} digest mismatch")
    for p in orig.rglob("*"):
        if p.is_file():
            _readonly(p)
    return got


def sampler_tools(archive=None):
    """The ORIGINAL sampler + tests bytes: from the companion archive when present, else from the narrative-free
    copies in INPUTS/bank_sampler/ — both checked against the pinned digests."""
    archive = Path(archive) if archive else default_archive()
    if archive.exists():
        with zipfile.ZipFile(archive) as z:
            out = {m: z.read(m) for m in ("tools/case_bank.py", "tools/test_case_bank.py")}
    else:
        d = LAB_ROOT / "INPUTS" / "bank_sampler"
        out = {"tools/case_bank.py": (d / "case_bank.py").read_bytes(),
               "tools/test_case_bank.py": (d / "test_case_bank.py").read_bytes()}
    if sha_bytes(out["tools/case_bank.py"]) != BANK_SAMPLER_SHA256 or sha_bytes(out["tools/test_case_bank.py"]) != BANK_TESTS_SHA256:
        raise SystemExit("sampler digest mismatch")
    return out


def build_synthetic_original(wd, n_cases=16, archive=None):
    """Synthetic original built with the ORIGINAL sampler's own `add_case` (deterministic for n_cases)."""
    import importlib.util
    wd = Path(wd).resolve()
    orig = wd / "original"
    (orig / "tools").mkdir(parents=True)
    for m, b in sampler_tools(archive).items():
        (orig / m).write_bytes(b)
    if sha256_file(orig / "tools" / "case_bank.py") != BANK_SAMPLER_SHA256:
        raise SystemExit("sampler digest mismatch")
    spec = importlib.util.spec_from_file_location("cb_orig", orig / "tools" / "case_bank.py")
    cb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cb)
    d = {"schema": cb.SCHEMA, "cases": [], "batches": []}
    for i in range(n_cases):
        cb.add_case(d, {"id": f"SYN-{i}", "family": f"syn-family-{i // 2}", "original": f"Synthetic situation {i}",
                        "domains": ["water" if i < n_cases // 2 else "fire"] if i % 4 else ["air"],
                        "scale": "component", "complexity": "simple", "difficulty": "easy"})
    (orig / "cases").mkdir()
    (orig / "cases" / "collection.json").write_text(json.dumps(d, indent=1))
    return sha256_file(orig / "cases" / "collection.json")


def init(wd, archive=None):
    wd = Path(wd).resolve()
    if wd.exists() and any(wd.iterdir()):
        raise SystemExit(f"{wd} is not empty; a bank working directory is created once")
    got = extract_original(wd, archive)
    (wd / "working").mkdir()
    shutil.copyfile(wd / "original" / "cases" / "collection.json", _coll(wd))
    L = _header("real", got, BANK_COLLECTION_SHA256)
    _save_ledger(wd, L)
    v = _require_ok(_run_sampler(wd, "validate"), "init validate")
    _append(wd, L, "init", validate_exit=v["exit"], validate=v["stdout"].strip()[-300:])
    return {"wd": str(wd), "ledger_id": L["ledger_id"], "head": head(L), "validate": v["stdout"].strip()}


def init_synthetic(wd, n_cases=16, archive=None):
    """A synthetic working directory for testing the workflow without touching real cases.  The ORIGINAL sampler
    bytes are used (verified); the collection is built with its own `add_case`.  The ledger is marked SYNTHETIC
    in its header (hashed into the genesis), and every snapshot of it carries the SYNTHETIC notice."""
    wd = Path(wd).resolve()
    if wd.exists() and any(wd.iterdir()):
        raise SystemExit(f"{wd} is not empty")
    frozen = build_synthetic_original(wd, n_cases, archive)
    (wd / "working").mkdir()
    shutil.copyfile(wd / "original" / "cases" / "collection.json", _coll(wd))
    L = _header("SYNTHETIC", None, frozen, n_cases)
    _save_ledger(wd, L)
    v = _require_ok(_run_sampler(wd, "validate"), "synthetic validate")
    _append(wd, L, "init_synthetic", validate_exit=v["exit"])
    return {"wd": str(wd), "ledger_id": L["ledger_id"], "head": head(L)}


def selftest(wd):
    """Run the original sampler tests (synthetic fixtures) in a disposable copy of the tools."""
    wd = Path(wd).resolve()
    with tempfile.TemporaryDirectory() as td:
        shutil.copytree(wd / "original" / "tools", Path(td) / "tools")
        for p in (Path(td) / "tools").iterdir():
            p.chmod(0o644)
        p = subprocess.run([sys.executable, "-I", "-B", "tools/test_case_bank.py"], cwd=td,
                           capture_output=True, text=True)
    return {"exit": p.returncode, "stdout_tail": p.stdout[-1500:], "stderr_tail": p.stderr[-1500:]}


# ------------------------------------------------------------------------------------- history import

def _index(wd):
    """Metadata index via the original sampler (`index`: no descriptions)."""
    r = _require_ok(_run_sampler(wd, "index"), "index")
    return {x["id"]: x for x in json.loads(r["stdout"])["index"]}


def import_history(wd, metadata_path=None):
    """Import partial known draw metadata through the original `note-use`, with provenance.  Idempotent: an
    already-imported source (same SHA-256) adds an `import_history` no-op event only if something new would be
    added.  Entries naming unknown cases or mismatched original hashes are CONFLICTS: reported, never noted as
    uses, and their families stay excluded."""
    metadata_path = Path(metadata_path) if metadata_path else default_metadata()
    raw = metadata_path.read_bytes()
    meta = json.loads(raw)
    with _session(wd) as (wd, L):
        src = sha_bytes(raw)
        prior = [e for e in state(L)["imports"] if e.get("source_sha256") == src]
        idx = _index(wd)
        entries, fams, conflicts = [], set(), []
        for b in meta["batches"]:
            for s in b["selected"]:
                fams.add(s["family"])
                c = idx.get(s["id"])
                if c is None or c.get("original_sha256") != s.get("original_sha256") or c.get("family") != s["family"]:
                    conflicts.append({"case_id": s["id"], "family": s["family"], "batch": b["batch_id"],
                                      "why": "unknown case" if c is None else "original hash or family differs"})
                    continue
                entries.append({"case_id": s["id"], "original_sha256": s["original_sha256"],
                                "commission": f"historical batch {b['batch_id']}",
                                "purpose": "selected in a reserved batch whose source report states it was opened "
                                           "(CascadeLab import of partial known history, not the maintained ledger)",
                                "phase": "historical-import",
                                "reference": (f"{b['source_archive']} (sha256 {b['archive_sha256']}) #{b['source_path']} "
                                              f"selection sha256 {b['selection_sha256']}; seed {b.get('seed')}; "
                                              f"algorithm {b.get('algorithm')}; slot {s.get('slot')}")})
        reconcile = sorted(meta.get("known_families_to_reconcile", []))
        imp = Path("working") / f"usage_import_{src[:16]}.json"
        (wd / imp).write_text(json.dumps(entries, indent=1))
        r, e = _mutate(wd, L, "import_history", ("note-use", str(wd / imp)), lambda r: {
            "exit": r["exit"], "stderr": r["stderr"][-400:], "source": metadata_path.name, "source_sha256": src,
            "entries_offered": len(entries), "conflicts": conflicts,
            "usage_notes_added": json.loads(r["stdout"])["result"]["usage_notes_added"] if r["exit"] == 0 else None,
            "collection_before_sha256": json.loads(r["stdout"])["collection_before_sha256"] if r["exit"] == 0 else None,
            "batches": [{k: b.get(k) for k in ("batch_id", "source_archive", "archive_sha256", "source_path",
                                               "selection_sha256", "seed", "algorithm")} for b in meta["batches"]],
            "families_selected": sorted(fams), "families_to_reconcile": reconcile,
            "non_successful_selection_records": meta.get("non_successful_selection_records", []),
            "repeat_of_seq": [x["seq"] for x in prior],
            "basis": None if prior else (f"{metadata_path.name}: {len(fams)} selected families + {len(reconcile)} "
                                         "families to reconcile (conservative: all excluded)")})
        _require_ok(r, "import-history note-use")
        allx = state(L)["excluded"]
    return {"offered": len(entries), "usage_notes_added": e["usage_notes_added"], "conflicts": conflicts,
            "repeat_of_seq": e["repeat_of_seq"], "excluded_families": len(allx), "head": e["hash"]}


# ---------------------------------------------------------------------------------- preregistration

def preregister(wd, prereg_path):
    """Record a preregistration (must precede selection).  Required keys checked mechanically, including role
    and participant: every investigator, subagent, critic and reviewer may register and draw its own batch."""
    raw = Path(prereg_path).read_bytes()
    p = json.loads(raw)
    missing = [k for k in PREREG_NEED if k not in p]
    if missing:
        raise SystemExit(f"preregistration lacks {missing}")
    if p["role"] not in ROLES:
        raise SystemExit(f"role must be one of {ROLES}")
    if p["kind"] not in ("discovery", "evaluation"):
        raise SystemExit("kind must be discovery or evaluation")
    with _session(wd) as (wd, L):
        s = state(L)
        if p["prereg_id"] in s["preregistrations"]:
            raise SystemExit("preregistration id exists; registrations are not replaced")
        if p.get("repair_of") and p["repair_of"] not in s["preregistrations"]:
            raise SystemExit("repair_of names no registered preregistration")
        if any(x["batch_id"] == p["batch_id"] for x in s["preregistrations"].values()):
            raise SystemExit("batch id already registered; a batch is drawn once")
        if p.get("seal_id") is not None:
            sid = p["seal_id"]
            if sid not in s["seals"]:
                raise SystemExit(f"seal_id: no seal {sid!r} in this ledger (seal the claim first)")
            if p["commission"] != s["seals"][sid][1]["commission"]:
                raise SystemExit(f"seal_id: seal {sid} belongs to commission {s['seals'][sid][1]['commission']!r}, "
                                 f"not {p['commission']!r}")
            if s["unseals"].get(sid):
                raise SystemExit(f"seal_id: seal {sid} was already unsealed (ledger seq "
                                 f"{s['unseals'][sid][0][1]['seq']}); a draw tied to it could no longer be blind")
            if p.get("claim_record") and s["seals"][sid][1].get("identity_digest"):
                raise SystemExit("claim_record: omit it on this sealed draw: the seal binds the claim's identity")
            if p["candidate_sha256"] != s["seals"][sid][1]["claim_digest"]:
                raise SystemExit("candidate_sha256 of a sealed draw must be the seal's claim_digest")
        line = p.get("commission_line")
        if line is not None and not (isinstance(line, list) and line and line[0] == p["commission"]
                                     and all(isinstance(x, str) and x for x in line) and len(line) <= 50):
            raise SystemExit("commission_line: the commission followed by the commissions it continues")
        store = Path("prereg") / f"{p['prereg_id']}.json"
        (wd / "prereg").mkdir(exist_ok=True)
        (wd / store).write_bytes(raw)
        _readonly(wd / store)
        e = _append(wd, L, "preregister", prereg_id=p["prereg_id"], file_sha256=sha_bytes(raw), stored=str(store),
                    batch_id=p["batch_id"], kind=p["kind"], role=p["role"], participant_id=p["participant_id"],
                    commission=p["commission"], purpose=p["purpose"], repair_of=p.get("repair_of"),
                    regressions=p.get("regressions", []), **({"seal_id": p["seal_id"]} if p.get("seal_id") else {}),
                    **({"claim_record": p["claim_record"]} if p.get("claim_record") else {}),
                    **({"commission_line": line} if line else {}))
    return {"prereg_id": p["prereg_id"], "file_sha256": e["file_sha256"], "seq": e["seq"], "head": e["hash"]}


def spent_seal(s, prereg_id):
    """The seal a draw is tied to, if that seal has already been unsealed (the draw can no longer be blind)."""
    sid = s["seal_links"].get(prereg_id)
    return sid if sid and s["unseals"].get(sid) else None


def _registered_bytes(wd, rec):
    store = Path(wd) / rec["stored"]
    raw = store.read_bytes() if store.exists() else b""
    if sha_bytes(raw) != rec["file_sha256"]:
        raise SystemExit("stored preregistration does not match its registered SHA-256; refusing to select")
    return json.loads(raw)


def select(wd, prereg_id, allow_exploratory_discovery=False):
    with _session(wd) as (wd, L):
        s = state(L)
        rec = s["preregistrations"].get(prereg_id)
        if rec is None:
            raise SystemExit("no such preregistration; register first")
        if rec["batch_id"] in s["selections"]:
            raise SystemExit("this preregistration's batch was already drawn; no redraw")
        p = _registered_bytes(wd, rec)          # rule, seed, kind come from the registered bytes, not the ledger
        if spent_seal(s, prereg_id):
            raise SystemExit(f"seal_id: this draw is tied to seal {spent_seal(s, prereg_id)}, which was already "
                             "unsealed; it can no longer be drawn blind")
        rule = json.loads(json.dumps(p["rule"]))
        fill_draw_claims(wd, s)
        line, cr = p.get("commission_line"), p.get("claim_record")
        if p.get("seal_id"):
            bound, known = seal_identity(wd, s, p["seal_id"])
            if not known:
                raise SystemExit("seal_id: the sealed claim's identity cannot be read here, so what must be excluded "
                                 "is unknown (restore the bank's protected artifacts)")
            cr = bound or cr
        scoped = s["scoped"].get((p["participant_id"], p["commission"]), set()) - s["excluded"]
        authored = authored_for(s, cr, p["participant_id"], p["commission"]) - s["excluded"]
        drawn = draw_excluded_for(s, p["commission"], line, cr) - s["excluded"]
        released = draws_released_for(s, p["commission"], line, cr)
        nameless = released & set().union(*(d["selected"] for d in s["draws"].values() if not d.get("claim_record")))
        excluded = sorted(split_descendants(s, excluded_for(s, p["participant_id"], p["commission"], line, cr)
                                            | collection_batch_families(_coll(wd), s["selections"]) | authored))
        unres = unresolved(L)
        label = "exploratory"
        rule["lab_label"] = (f"exploratory: CascadeLab ledger incomplete ({'; '.join(u['item'] for u in unres)})"
                             if unres else "exploratory: listed history reconciled, but claim-relative independence is "
                                           "not certified by the Lab (establish it by evidence for the specific claim)")
        rule["lab_role"] = {"role": p["role"], "participant_id": p["participant_id"], "purpose": p["purpose"]}
        if p["kind"] == "evaluation":
            ev = rule.setdefault("evaluation", {})
            ev.setdefault("candidate_sha256", p["candidate_sha256"])
            ev.setdefault("frozen_at", p.get("frozen_at", rec["at"]))
            ev.setdefault("scope", p["scope"])
            ev.setdefault("capabilities", p.get("capabilities", "see preregistration"))
            ev.setdefault("material_change_rule", p.get("material_change_rule", "see preregistration"))
            ur = ev.setdefault("usage_review", {})
            ur["basis"] = "CascadeLab ledger exclusions: " + "; ".join(s["basis"] or ["collection batches and Lab draws"])
            if scoped:
                ur["basis"] += (f"; {len(scoped)} famil{'y' if len(scoped) == 1 else 'ies'} opened or found for "
                                f"reference by {p['participant_id']} under {p['commission']} (excluded for this "
                                "participant in this commission only)")
            if authored:
                ur["basis"] += (f"; {len(authored)} famil{'y' if len(authored) == 1 else 'ies'} with a case authored "
                                "for this claim record or by this participant in this commission")
            if drawn:
                ur["basis"] += (f"; {len(drawn)} famil{'y' if len(drawn) == 1 else 'ies'} drawn earlier in this line "
                                "of work, for this claim record, or in a draw still open")
            if released:
                ur["basis"] += (f"; {len(released)} famil{'y' if len(released) == 1 else 'ies'} drawn earlier by "
                                "other lines of work for other claims, left drawable (recorded, not spent)")
            if not cr or nameless:
                ur["basis"] += ("; claim-specific independence is not certified: " + (
                    "this draw names no claim record" if not cr else
                    f"{len(nameless)} drawable famil{'y was' if len(nameless) == 1 else 'ies were'} drawn earlier for "
                    "a claim nobody named"))
            ur["excluded_families"] = sorted(set(ur.get("excluded_families", [])) | set(excluded))
            rule.setdefault("commission", p["commission"])
        elif not allow_exploratory_discovery:
            raise SystemExit("discovery draws cannot exclude known-exposed families in the original sampler; "
                             "use kind=evaluation, or pass --allow-exploratory-discovery to accept exposure")
        rp = Path("working") / f"rule_{p['batch_id']}.json"
        (wd / rp).write_text(json.dumps(rule, indent=1))

        def rec_fn(r):
            out = json.loads(r["stdout"]) if r["exit"] == 0 else {}
            return {"prereg_id": prereg_id, "batch": p["batch_id"], "exit": r["exit"], "stderr": r["stderr"][-800:],
                    "selected": out.get("result", {}).get("selected", []),
                    "collection_before_sha256": out.get("collection_before_sha256"), "label": label,
                    "rule_sha256": sha256_file(wd / rp), "role": p["role"], "participant_id": p["participant_id"],
                    "kind": p["kind"], "repair_of": p.get("repair_of"),
                    "discovery_exposure_accepted": p["kind"] == "discovery",
                    **({"scoped_excluded_families": sorted(scoped)} if scoped and p["kind"] == "evaluation" else {}),
                    **({"authored_excluded_families": sorted(authored)} if authored and p["kind"] == "evaluation" else {}),
                    **({"draw_excluded_families": sorted(drawn)} if drawn and p["kind"] == "evaluation" else {}),
                    **({"earlier_drawn_families_drawable": sorted(released)}
                       if released and p["kind"] == "evaluation" else {}),
                    **({"drawable_without_claim_identity": sorted(nameless)}
                       if nameless and p["kind"] == "evaluation" else {}),
                    **({"commission_line": line} if line else {}),
                    **({**({"casebook": pop["casebook"], "casebook_definition_sha256": pop["definition_sha256"]}
                           if pop.get("casebook") else {}), **({"setting": pop["setting"]} if pop.get("setting") else {}),
                        "population_families": len(pop["families"]), "sampler_sha256": BANK_CASEBOOK_SAMPLER_SHA256}
                       if pop else {})}
        pop = rule.get("population")
        r, _ = _mutate(wd, L, "select", ("select", "--rule", str(wd / rp), "--seed", str(p["seed"]), "--kind", p["kind"],
                                          "--batch", p["batch_id"]), rec_fn, p["role"], p["participant_id"],
                       sampler=casebook_sampler() if pop else None)
    return r


def open_batch(wd, batch, participant_id=None):
    with _session(wd) as (wd, L):
        s = state(L)
        sel = s["selections"].get(batch)
        if sel and batch not in s["openings"] and spent_seal(s, sel.get("prereg_id")):
            raise SystemExit(f"seal_id: batch {batch} is tied to seal {spent_seal(s, sel['prereg_id'])}, which was "
                             "already unsealed; its first opening could no longer be blind")
        out = Path("opened") / f"{batch}.json"

        def rec_fn(r):
            # The sampler prints the opened originals.  They go to WD/opened/<batch>.json (protected; the
            # permitted stage for a reader packet); the ledger keeps only the digest.
            if r["exit"] == 0:
                (wd / "opened").mkdir(exist_ok=True)
                (wd / out).write_text(r["stdout"])
            return {"batch": batch, "exit": r["exit"], "stderr": r["stderr"][-400:],
                    "opened_file": str(out) if r["exit"] == 0 else None,
                    "stdout_sha256": sha_bytes(r["stdout"].encode()), "participant_id": participant_id}
        r, e = _mutate(wd, L, "open_batch", ("open-batch", batch), rec_fn, None, participant_id,
                       sampler=casebook_sampler() if _rule_population(wd, batch) else None)
    return {"exit": r["exit"], "stderr": r["stderr"], "opened_file": e["opened_file"], "stdout_sha256": e["stdout_sha256"]}


def close_batch(wd, batch, outcome, participant_id=None, note=None):
    with _session(wd) as (wd, L):
        r, _ = _mutate(wd, L, "close_batch", ("close-batch", batch, "--outcome", outcome),
                       lambda r: {"batch": batch, "outcome": outcome, "exit": r["exit"], "stderr": r["stderr"][-400:],
                                  "participant_id": participant_id, **({"note": note} if note else {})},
                       sampler=casebook_sampler() if _rule_population(wd, batch) else None)
    return r


# ----------------------------------------------------------------------------- record-first support

def reader_packet(wd, batch, questions_path, participant_id, out_dir):
    """A blinded reader's packet: the opened batch's original records (id, original hash, original text) and the
    neutral questions — nothing else (no family/domain metadata, no claims, encodings or answers).  Requires an
    actual recorded opening.  The ledger keeps digests only."""
    qraw = Path(questions_path).read_bytes()
    q = json.loads(qraw)
    if not isinstance(q, dict) or not isinstance(q.get("questions"), list) or not q["questions"]:
        raise SystemExit('questions file must be {"questions": [...]} (neutral, ordinary-language)')
    with _session(wd) as (wd, L):
        s = state(L)
        ops = s["openings"].get(batch)
        if not ops:
            raise SystemExit("no recorded opening of this batch: a reader packet is made only from an opened batch")
        stage = wd / ops[-1]["opened_file"]
        if not stage.exists() or sha_bytes(stage.read_bytes()) != ops[-1]["stdout_sha256"]:
            raise SystemExit("opened stage missing or altered; re-run open-batch (no new exposure) to regenerate it")
        cases = json.loads(stage.read_text())["result"]["cases"]
        pkt = {"packet": "CASCADELAB-READER-PACKET-1", "batch": batch, "participant_id": participant_id,
               "instructions": "Read each original record and answer the neutral questions from the record alone: "
                               "what it establishes, rules out, leaves open or does not address, with textual support.",
               "questions": q["questions"],
               "records": [{"id": c["id"], "original_sha256": c["original_sha256"], "original": c["original"]}
                           for c in cases]}
        raw = json.dumps(pkt, indent=1, ensure_ascii=False).encode()
        od = Path(out_dir)
        od.mkdir(parents=True, exist_ok=True)
        (od / f"reader_packet_{batch}_{participant_id}.json").write_bytes(raw)
        e = _append(wd, L, "reader_packet", batch=batch, participant_id=participant_id, packet_sha256=sha_bytes(raw),
                    questions_sha256=sha_bytes(qraw), case_ids=[c["id"] for c in cases],
                    prior_formalization_records=[r["seq"] for r in s["records"]
                                                 if r.get("batch") == batch and r["record_kind"] == "formalization"])
    return {"packet": str(od / f"reader_packet_{batch}_{participant_id}.json"), "packet_sha256": e["packet_sha256"],
            "seq": e["seq"]}


def add_record(wd, batch, kind, participant_id, path, note=None):
    """Freeze a record (reading, questions, formalization, comparison, supply, regression, outcome, note): the
    bytes are kept read-only under WD/records/ and their digest is chained."""
    if kind not in RECORD_KINDS:
        raise SystemExit(f"record kind must be one of {RECORD_KINDS}")
    raw = Path(path).read_bytes()
    with _session(wd) as (wd, L):
        st = state(L)
        if batch not in st["selections"] and batch not in st["recovered_batches"]:
            raise SystemExit("no such drawn batch in this ledger")
        (wd / "records").mkdir(exist_ok=True)
        rel = Path("records") / f"{len(L['events']):05d}_{batch}_{kind}_{participant_id}_{Path(path).name}"
        (wd / rel).write_bytes(raw)
        _readonly(wd / rel)
        e = _append(wd, L, "record", batch=batch, record_kind=kind, participant_id=participant_id,
                    file=str(rel), sha256=sha_bytes(raw), note=note)
    return {"file": str(rel), "sha256": e["sha256"], "seq": e["seq"]}


def record_first(L, batch):
    """Did a frozen reading precede the first formalization record of this batch?"""
    recs = [e for e in L["events"] if e["event"] == "record" and e.get("batch") == batch]
    rd = [e["seq"] for e in recs if e["record_kind"] == "reading"]
    fm = [e["seq"] for e in recs if e["record_kind"] == "formalization"]
    if not rd and not fm:
        return "no records"
    if not fm:
        return "reading frozen; no formalization recorded yet"
    if not rd:
        return "VIOLATED: formalization recorded with no frozen reading"
    return "ok: reading frozen first" if min(rd) < min(fm) else "VIOLATED: formalization recorded before the reading"


# ------------------------------------------------------------------- history reconciliation evidence

def history_evidence(wd, item, collection_path, participant_id, source_label=None):
    """Import ACTUAL source-bound history for an unresolved item from a maintained collection file (e.g. the Mac
    copy, once available): the evidence is DERIVED here by `history_from_collection` from that file (validated by
    the original sampler; its digest recorded), never accepted hand-written.  Opened selections are noted as uses
    through the original `note-use`; reserved-unopened families are excluded without inventing a use; conflicting
    entries stay excluded.  This does not retire the item: a separate `review_retirement` by a different
    participant is required (participant IDs are declarations, not authentication)."""
    raw = Path(collection_path).read_bytes()
    with _session(wd) as (wd, L):
        known = {u["item"] for u in unresolved(L)}
        if item not in known:
            raise SystemExit(f"{item!r} is not a currently unresolved item: {sorted(known)}")
        ev = history_from_collection(collection_path, source_label or Path(collection_path).name,
                                     frozen_sha=L["frozen_collection_sha256"])
        if not ev["uses"] and not ev["reserved_unopened_families"]:
            raise SystemExit("the collection records no openings or reservations: there is nothing to reconcile")
        idx = _index(wd)
        entries, conflicts, exposed, reserved = [], [], set(), set(ev["reserved_unopened_families"])
        for u in ev["uses"]:
            c = idx.get(u["case_id"])
            if c is None or c.get("original_sha256") != u.get("original_sha256"):
                conflicts.append({"case_id": u["case_id"], "why": "unknown case or original hash differs"})
                if c is not None and c.get("family"):
                    exposed.add(c["family"])                 # a conflicting entry never REDUCES exclusions
                continue
            entries.append({k: u[k] for k in ("case_id", "original_sha256", "commission", "purpose", "phase",
                                              "reference") if k in u})
            exposed.add(c["family"])
        evraw = json.dumps(ev, indent=1).encode()
        imp = Path("working") / f"history_evidence_{sha_bytes(evraw)[:16]}.json"
        (wd / imp).write_text(json.dumps(entries, indent=1))
        evs = Path("records") / f"history_evidence_{sha_bytes(evraw)[:16]}.json"
        (wd / "records").mkdir(exist_ok=True)
        if not (wd / evs).exists():
            (wd / evs).write_bytes(evraw)
            _readonly(wd / evs)
        r, e = _mutate(wd, L, "history_evidence", ("note-use", str(wd / imp)), lambda r: {
            "exit": r["exit"], "stderr": r["stderr"][-400:], "item": item, "participant_id": participant_id,
            "evidence_sha256": sha_bytes(evraw), "evidence_file": str(evs), "source": ev["source"],
            "source_collection_sha256": sha_bytes(raw), "uses_offered": len(entries), "conflicts": conflicts,
            "usage_notes_added": json.loads(r["stdout"])["result"]["usage_notes_added"] if r["exit"] == 0 else None,
            "families_exposed": sorted(exposed), "families_reserved": sorted(reserved)}, None, participant_id)
        _require_ok(r, "history-evidence note-use")
    return {"seq": e["seq"], "usage_notes_added": e["usage_notes_added"], "conflicts": conflicts,
            "families_exposed": len(exposed), "families_reserved": len(reserved), "still_unresolved_until_reviewed": True}


def review_retirement(wd, item, evidence_seq, participant_id, rationale):
    """Explicit review: retire an unresolved item on the strength of a specific evidence event, by a participant
    other than the one who imported it.  Even then draws remain exploratory unless claim-relative independence is
    separately established; the label only stops naming this item."""
    with _session(wd) as (wd, L):
        evs = [e for e in L["events"] if e["seq"] == evidence_seq and e["event"] == "history_evidence"
               and e.get("item") == item and e.get("exit") == 0]
        if not evs:
            raise SystemExit("no successful history_evidence event with that seq for that item")
        if evs[0].get("participant_id") == participant_id:
            raise SystemExit("the reviewer must differ from the participant who imported the evidence")
        if evs[0].get("conflicts"):
            raise SystemExit("the evidence has unresolved conflicts; resolve them first")
        if not rationale or len(rationale.strip()) < 20:
            raise SystemExit("state what was reviewed (source, coverage, gaps) in the rationale")
        e = _append(wd, L, "review_retirement", item=item, evidence_seq=evidence_seq, participant_id=participant_id,
                    rationale=rationale)
    return {"seq": e["seq"], "unresolved_now": [u["item"] for u in unresolved(L)]}


def history_from_collection(collection_path, source_label, frozen_sha=BANK_COLLECTION_SHA256):
    """One-time migration helper: turn a maintained collection (e.g. the Mac copy, once available) into
    metadata-only evidence.  Validated by the original sampler; every case must exist in the frozen population
    with the same original hash; outputs no narratives.  Opened batches and outside openings become uses;
    reserved-unopened batch families become reservations."""
    raw = Path(collection_path).read_bytes()
    d = json.loads(raw)
    with tempfile.TemporaryDirectory() as td:
        (Path(td) / "case_bank.py").write_bytes(sampler_tools()["tools/case_bank.py"])
        p = subprocess.run([sys.executable, "-I", "-B", str(Path(td) / "case_bank.py"), str(collection_path), "validate"],
                           capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit("the maintained collection does not validate with the original sampler: " + p.stderr[-300:])
    uses, reserved = [], set()
    for b in d.get("batches", []):
        if b.get("opened_at"):
            for x in b["selected"]:
                uses.append({"case_id": x["id"], "original_sha256": x["original_sha256"],
                             "commission": b["rule"].get("commission") or f"batch {b['id']}",
                             "purpose": f"{b['kind']} batch opening ({b.get('state')})", "phase": "maintained-history",
                             "reference": f"{source_label} sha256 {sha_bytes(raw)} batch {b['id']} opened_at {b['opened_at']}"})
        elif b.get("state") == "reserved":
            reserved |= {x["family"] for x in b["selected"]}
    for c in d.get("cases", []):
        for i, o in enumerate(c.get("opened_outside_batches", [])):
            uses.append({"case_id": c["id"], "original_sha256": c["original_sha256"],
                         "commission": o.get("commission") or "outside opening", "purpose": o.get("purpose") or "examination",
                         "phase": "maintained-history",
                         "reference": f"{source_label} sha256 {sha_bytes(raw)} opened_outside_batches[{i}] at {o['at']}"})
    ev = {"schema": "CASCADELAB-HISTORY-EVIDENCE-1", "source": source_label, "source_sha256": sha_bytes(raw),
          "frozen_collection_sha256": frozen_sha, "uses": uses, "reserved_unopened_families": sorted(reserved),
          "batches": [{k: b.get(k) for k in ("id", "kind", "state", "created_at", "opened_at", "closed_at", "seed",
                                             "algorithm", "population_sha256")} | {"families": [x["family"] for x in b["selected"]]}
                      for b in d.get("batches", [])]}
    return ev


# ------------------------------------------------------------------------------------- status

def status(wd, trust=None):
    wd = Path(wd).resolve()
    L = json.loads((wd / "LEDGER.json").read_text())
    if L.get("schema") == SCHEMA_V1:
        return {"schema": SCHEMA_V1, "ok": False, "why": f"v1 ledger: run `bank migrate {wd}`"}
    ch = verify_chain(L, trust)
    want = L.get("frozen_collection_sha256")
    orig_ok = (sha256_file(wd / "original" / "cases" / "collection.json") == want
               and sha256_file(wd / "original" / "tools" / "case_bank.py") == BANK_SAMPLER_SHA256)
    v = _run_sampler(wd, "validate")
    s = state(L) if ch["ok"] else None
    cur = sha256_file(_coll(wd))
    last = L["events"][-1]["collection_sha256"] if L["events"] else None
    batches = []
    if s:
        d = json.loads(_coll(wd).read_text())
        bst = {b["id"]: b for b in d.get("batches", [])}
        for bid, e in s["selections"].items():
            b = bst.get(bid, {})
            batches.append({"batch": bid, "kind": e.get("kind"), "state": b.get("state"), "label": e.get("label"),
                            "role": e.get("role"), "participant_id": e.get("participant_id"),
                            "families": [x["family"] for x in e.get("selected", [])],
                            "repair_of": e.get("repair_of"), "record_first": record_first(L, bid),
                            "independence_conflicts": [c for c in s["conflicts"] if bid in c.get("batches", [])]})
        for bid, e in s["recovered_batches"].items():
            if bid not in s["selections"]:
                b = bst.get(bid, {})
                batches.append({"batch": bid, "recovered_at_seq": e["seq"], "state": b.get("state"),
                                "label": "exploratory (recorded by recovery)",
                                "families": [x["family"] for x in b.get("selected", [])],
                                "record_first": record_first(L, bid)})
        for e in L["events"]:
            if e["event"] != "reconcile" or e.get("exit") != 0:
                continue
            for be in e.get("branch_events", []):
                if be["event"] == "select" and be.get("exit") == 0:
                    b = bst.get(be["batch"], {})
                    batches.append({"batch": be["batch"], "from_branch": e["from_branch"], "reconcile_seq": e["seq"],
                                    "kind": be.get("kind"), "state_in_authoritative_collection": b.get("state"),
                                    "label": be.get("label"), "role": be.get("role"),
                                    "participant_id": be.get("participant_id"),
                                    "families": [x["family"] for x in be.get("selected", [])],
                                    "independence_conflicts": [c for c in s["conflicts"] if be["batch"] in c.get("batches", [])]})
    out = {"schema": L.get("schema"), "kind": L.get("kind"), "ledger_id": L.get("ledger_id"),
           "branch": L.get("branch"), "chain_ok": ch["ok"], "chain_problems": ch["problems"][:10],
           "head": ch["head"], "seq": ch["seq"], **({k: ch[k] for k in ("anchored_through", "unanchored_events") if k in ch}),
           "original_unchanged": orig_ok, "working_sha256": cur,
           "working_matches_last_event": cur == last, "journal_pending": _journal(wd).exists(),
           "validate": v["stdout"].strip()[-300:], "validate_exit": v["exit"],
           "unresolved": unresolved(L) if ch["ok"] else "unknown (chain broken)",
           "excluded_families": len(s["excluded"]) if s else None,
           "drawn_families": (len(set().union(*(d["families"] for d in s["draws"].values())))
                              if s and s.get("draws") else 0),
           "draw_exclusion": "1.17.0: a drawn family is excluded only from later draws in its line of work, for its "
                             "claim record, or while its draw is open; `excluded_families` counts global exclusions",
           "preregistrations": sorted(s["preregistrations"]) if s else None, "batches": batches,
           "conflicts": s["conflicts"] if s else None,
           "sealed_claims": ({"seals": len(s["seals"]), "unsealed": len(s["unseals"]),
                              "draws_tied": len(s["seal_links"]), "answers_registered": len(s["answers"])}
                             if s else None),
           "reference_exclusions": ({"participant_commission_scopes": len(s["scoped"]), "searches": len(s["finds"])}
                                    if s else None),
           "events": [(e.get("seq"), e.get("event"), e.get("batch"), e.get("exit")) for e in L.get("events", [])][-40:]}
    if L.get("NOTICE"):
        out["NOTICE"] = L["NOTICE"]
    ho = [e for e in L.get("events", []) if e.get("event") in ("handoff", "restored", "reference_copy", "branch_from")]
    out["authority"] = ("HANDED OFF (read-only)" if ho and ho[-1]["event"] == "handoff" else
                        "READ-ONLY reference copy" if ho and ho[-1]["event"] == "reference_copy" else
                        f"writable {L.get('branch', 'main')}" + ("" if L.get("branch", "main") == "main" else
                                                                  " (a branch: not a head until reconciled)"))
    out["ok"] = bool(ch["ok"] and orig_ok and v["exit"] == 0 and (cur == last or out["journal_pending"]))
    return out


# --------------------------------------------------------------------------------- v1 migration

def migrate(wd):
    """Convert a v1 working directory once: a new chained ledger whose first event carries the v1 file's
    digest and its events, imports and exclusions verbatim (nothing is dropped or reinterpreted)."""
    wd = Path(wd).resolve()
    with _locked(wd):
        p = wd / "LEDGER.json"
        raw = p.read_bytes()
        L1 = json.loads(raw)
        if L1.get("schema") != SCHEMA_V1:
            raise SystemExit("not a v1 ledger")
        kind = "SYNTHETIC" if L1.get("SYNTHETIC") else "real"
        L = _header(kind, L1.get("archive_sha256"), L1.get("frozen_collection_sha256"),
                    16 if kind == "SYNTHETIC" else None)
        (wd / "records").mkdir(exist_ok=True)
        keep = Path("records") / "LEDGER_v1_before_migration.json"
        (wd / keep).write_bytes(raw)
        _readonly(wd / keep)
        atomic_write(p, json.dumps(L, indent=1).encode())
        e = _append(wd, L, "migrated_from_v1", v1_sha256=sha_bytes(raw), v1_file=str(keep),
                    v1_events=L1.get("events", []), v1_imports=L1.get("imports", []),
                    v1_preregistrations=L1.get("preregistrations", []),
                    v1_excluded_families=L1.get("exclusions", {}).get("families", []),
                    v1_basis=sorted(set(L1.get("exclusions", {}).get("basis", []))),
                    note="v1 preregistrations are kept as history only; register again under v2 to draw")
    return {"head": e["hash"], "v1_sha256": e["v1_sha256"]}


# ------------------------------------------------------------------------------- prereg helper

POOLED = "other fields"


def rule_template(wd, families=5, label="domains", seed="rule", exclude_more=(), participant_id=None, commission=None,
                  population=None, claim_record=None, pool_below=None, line=None):
    """A metadata-only stratified rule: `families` slots, each restricted to one distinct value of `label`
    (default: domains), chosen deterministically from the seed among values with eligible families.  Reads only
    the sampler `index` (no descriptions).  Eligibility = research use, current version, family not excluded by
    this ledger (for `participant_id` under `commission`, when given: 1.2.0 scoped exclusions) and not reserved.

    1.15.0 `pool_below` (small fields are pooled): values with fewer than `pool_below` eligible
    families share one slot whose `where` lists them all (POOLED), which competes for a place like any other value.
    A field graduates to its own slot once it reaches the threshold. The pooled values are recorded in the rule
    (`pooling`), so the draw is reproducible from the rule alone, as before. If pooling leaves fewer values than
    `families`, the unpooled spread is used (and the rule says so)."""
    with _session(wd) as (wd, L):
        r = _require_ok(_run_sampler(wd, "index"), "index")
        rows = json.loads(r["stdout"])["index"]
        s = state(L)
        # the same exclusions `select` will apply (1.13.0: including claim-origin ones), so no slot is built on
        # families the selection will then refuse
        fill_draw_claims(wd, s)
        excl = split_descendants(s, excluded_for(s, participant_id, commission, line, claim_record)
                                 | collection_batch_families(_coll(wd), s["selections"])
                                 | set(exclude_more) | authored_for(s, claim_record, participant_id, commission))
    elig = [x for x in rows if x.get("use", "research") == "research" and not x.get("superseded_by")
            and x.get("family") and x["family"] not in excl and not x.get("reserved")
            and (population is None or x["family"] in population)]
    vals = {}
    for x in elig:
        v = x.get(label)
        for vv in (v if isinstance(v, list) else [v] if v else []):
            vals.setdefault(vv, set()).add(x["family"])
    def pick(groups):
        order = sorted(groups, key=lambda v: sha_bytes(canon([str(seed), label, v])))
        return [v for v in order if len(groups[v]) >= 2][:families]
    pooling = None
    if pool_below:
        small = sorted(v for v in vals if len(vals[v]) < pool_below)
        if small:
            groups = {v: f for v, f in vals.items() if v not in small}
            groups[POOLED] = set().union(*(vals[v] for v in small))
            if len(pick(groups)) >= families:
                pooling = {"threshold": pool_below, "label": label, "pooled_values": small,
                           "pooled_families": len(groups[POOLED]),
                           "own_slot_values": len([v for v in groups if v != POOLED])}
            else:
                pooling = {"threshold": pool_below, "label": label, "pooled_values": [],
                           "not_applied": f"pooling would leave fewer than {families} values"}
    if pooling and pooling["pooled_values"]:
        chosen = pick(groups)
        where = {v: [v] for v in chosen if v != POOLED} | ({POOLED: small} if POOLED in chosen else {})
    else:
        chosen = pick(vals)
        where = {v: [v] for v in chosen}
    if len(chosen) < families:
        raise SystemExit(f"only {len(chosen)} {label} values with ≥2 eligible families; reduce --families")
    slug = lambda v: "other-fields" if v == POOLED else v
    return {"slots": [{"name": f"s{i + 1}-{slug(v)}", "where": {label: where[v]}} for i, v in enumerate(chosen)],
            **({"pooling": pooling} if pooling else {}),
            "lab_rule_template": {"label": label, "seed": str(seed), "eligible_families": len({x['family'] for x in elig}),
                                  "values_considered": len(vals),
                                  "note": "metadata-only; the sampler still enforces distinct families"}}


BRANCH_RE = __import__("re").compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$")


def check_branch_name(b):
    if not BRANCH_RE.match(b or "") or b == "main":
        raise SystemExit("branch names: letters, digits, . _ - (≤64), not 'main'")
    return b


def encode_b64(b):
    return base64.b64encode(b).decode()


def decode_b64(s):
    return base64.b64decode(s.encode())
