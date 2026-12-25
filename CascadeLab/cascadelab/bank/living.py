"""The living case bank: everyday operations on the authoritative working directory.

Every change runs through the ORIGINAL Gen 9 sampler (add, open-case, note-use, select, open-batch) under the
portable ledger's journal, so the population, its corrections and its exposure history stay one hash-chained
record. Case IDs, families, original wording and corrections are never rewritten: a correction is a new case
whose `corrects` names its predecessor (the predecessor stays recorded, openable and exposing, and leaves future
draws); a sibling is a new case in an existing family (one family is drawn at most once per batch); an optional
field is simply present on the cases that have it. Retirement withdraws a case (with its correction chain) from
future draws and leaves it openable for earlier investigations.

Draws, openings and authoring all record what was actually shown: the exact text goes to the working directory's
protected `opened/` area and its SHA-256 into the ledger, so any earlier view can be recovered as it was.
"""
import hashlib
import json
import re
import time
from pathlib import Path

from . import claims as C, workflow as W

BRIEF = """\
Add a case to the Cascade case bank.

A good case is short and concrete. Write it as an ordinary person or professional would report it:

  1. The situation — what, where, who, and at what point in time (a few sentences).
  2. A concrete question someone actually needs answered about it.
  3. What was observed, measured or documented, and what is stipulated (say which is which).
  4. A source, when a consequential premise depends on one (a standard, a manufacturer's instruction,
     a measurement method, a published report) — cite it; do any research the premise needs first.
  5. Keep kinds of value apart: what was measured or reported, what a table or standard gives, and what is
     stipulated for the example. An interpretation or disagreement that belongs to the record (an
     experimenter's disputed reading, a historian's provisional identification) stays, attributed.

Any field of inquiry is welcome: a house, a laboratory, a survey, an archive, a historical dispute, an
everyday decision. Preserve the concrete situation and the questions it raised, not what anyone concluded from
it: do not include an answer, an analysis, Cascade vocabulary or an encoding. Readers meet the original record
and neutral questions first, and a case should stay able to teach something its author did not anticipate.

Save it by giving the same command a JSON case (file or stdin):

  {"original": "<the case text, items 1-5>",                           required
   "family": "<existing family>",       a sibling: another variant in that family          (optional)
   "corrects": "<case ID>",             a correction of earlier wording (keeps its family)  (optional)
   "split_of": "<case ID>",             a variant that belongs in a family of its own: the reviewed text
                                        starts a new family carrying all of the old family's exposure, and the
                                        named case (with its corrections) is retired                (optional)
   "domains": ["..."],                  recommended: draws are spread across domains; use one or two from
                                        the vocabulary below
   "scale": "component" | "assembly" | "system", "complexity": "...", "difficulty": "...",
                                        other selection labels                              (optional)
   "source_channel": "documentation" | "literature" | "investigation" | "forum" | "model-variant" (constructed),
   "source_ref": "<exactly what was read: the document, sections or pages, and what was not read or not
                  retrieved; for a constructed case, 'none (constructed)' and any background consulted>",
   "shares_with": "<short label>",      the same label on every case that rests on one source or one physical
                                        subject (e.g. "ul-test-house-2012"): a draw that takes several such
                                        families says to weigh them as one                  (optional)}

Domain vocabulary. House trades: structure, plumbing, finished-surfaces, appliances, HVAC, drainage,
ventilation, thermal-envelope, combustion, roofing, fire, electrical, condensation, exteriors, landscaping,
pests, water-quality. Other fields: metrology (standards, units, calibration chains), laboratory (laboratory
analysis, chemistry included), experimental-physics, surveying (land and geodetic survey, datums), archives
(records, documents and collections as sources; provenance), health (clinical practice, pharmacy, public
health), law-and-regulation (permits, codes as legal instruments, land use), field-science (environmental,
ecological and geological observation outside a lab), social-research (surveys, interviews, people as
observers). Another value is accepted but reported back, since draws spread by domain. A case's setting
(residential or other, used by draws that name one) follows from its domains: residential when all are house
trades. Give "setting" only where that would be wrong (a house trade outside a house, say).

Alongside the case (not inside it) you may give:
  casebooks      the casebooks it belongs to: ["measurement-and-inquiry"]
  developed_for  if the case was written while developing a claim, the declarations the claim is about, by name (or
                 the claim's record id): ["Cascade.Some.name"]. Kept in the ledger, not shown to readers: a family
                 with such a case is never drawn as independent evidence for that claim, nor by you in this commission.

With neither "family" nor "corrects" the case starts a new family. The bank assigns and returns the ID. Your
authoring is recorded, with your commission, as your exposure to the case.
"""
LABELS = ("domains", "scale", "complexity", "difficulty", "source_channel")
# 1.15.0. Whole-bank draws: a domain with fewer eligible families than this shares one
# 'other fields' slot. 20 keeps every house trade (smallest: pests, 94) and water-quality (22) in its own slot as
# before, pools every field added since (each under 10 families), and lets a field graduate to its own slot once
# 20 eligible families can bear the per-slot rate of use.
POOL_BELOW = 20
# The domain vocabulary. bank_add accepts other values but says so.
DOMAINS = ("structure", "plumbing", "finished-surfaces", "appliances", "HVAC", "drainage", "ventilation",
           "thermal-envelope", "combustion", "roofing", "fire", "electrical", "condensation", "exteriors",
           "landscaping", "pests", "water-quality",
           "metrology", "laboratory", "experimental-physics", "surveying", "archives", "health", "law-and-regulation",
           "field-science", "social-research")
HOUSE_TRADES = DOMAINS[:17]
# 1.16.0. A case's setting is `residential` when every
# domain it carries is a house trade, `other` when it carries any other field; a case may state its own `setting`
# (one of SETTINGS), which then decides. A family is in a setting when any of its current cases is.
SETTINGS = ("residential", "other")
RESERVED = {"id", "original_sha256", "usage_notes", "opened_outside_batches", "use", "casebooks", "developed_for",
            "claim_record", "split_of"}
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,79}$")


SHARES_RE = re.compile(r"^[a-z0-9][a-z0-9-]{1,79}$")


def shared_sources(cases, families):
    """1.20.0: families that carry the same `shares_with` label rest on one source or one
    physical subject. They stay separate families and a draw may take several; it then says so. Returns the groups
    and how many independent sources the families amount to."""
    old = {c["corrects"] for c in cases.values() if c.get("corrects")}
    by = {}
    for c in cases.values():
        if c.get("shares_with") and c["id"] not in old and c.get("family") in families:
            by.setdefault(c["shares_with"], set()).add(c["family"])
    root = {f: f for f in families}

    def find(f):
        while root[f] != f:
            f = root[f]
        return f
    for fams in by.values():
        first, *rest = sorted(fams)
        for f in rest:
            root[find(f)] = find(first)
    return ([{"shares_with": k, "families": sorted(v)} for k, v in sorted(by.items()) if len(v) > 1],
            len({find(f) for f in families}))


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def _collection(wd):
    return json.loads(W._coll(wd).read_text())


def _cases(wd):
    return {c["id"]: c for c in _collection(wd)["cases"]}


def _next_id(existing, prefix_hint=None):
    """Continue the collection's dominant `<prefix><number>` pattern; otherwise a dated unique ID."""
    pats = {}
    for i in existing:
        m = re.match(r"^(.*?)(\d+)$", i)
        if m:
            pats.setdefault(m[1], []).append((int(m[2]), len(m[2])))
    if prefix_hint is None and pats:
        prefix_hint = max(pats, key=lambda p: len(pats[p]))
        if len(pats[prefix_hint]) * 2 < len(existing):
            prefix_hint = None
    if prefix_hint is not None and prefix_hint in pats:
        n, width = max(pats[prefix_hint])
        cand = f"{prefix_hint}{str(n + 1).zfill(width)}"
        while cand in existing:
            n += 1
            cand = f"{prefix_hint}{str(n + 1).zfill(width)}"
        return cand
    return f"CB-{time.strftime('%Y%m%d', time.gmtime())}-{_sha(str(time.time_ns()).encode())[:6]}"


def _store_shown(wd, kind, key, shown):
    """Keep exactly what was shown (protected area) and return its digest for the ledger.  The file is named by its
    content, so a repeat opening of an unchanged case shows the same bytes: 1.14.1 keeps the stored (read-only) copy
    instead of rewriting it, which raised PermissionError on every second opening."""
    raw = json.dumps(shown, ensure_ascii=False, indent=1).encode()
    p = Path("opened") / f"{kind}-{key}-{_sha(raw)[:12]}.json"
    (Path(wd) / "opened").mkdir(exist_ok=True)
    full = Path(wd) / p
    if full.exists():
        if _sha(full.read_bytes()) != _sha(raw):
            raise SystemExit(f"stored opening {p} differs from what is being shown; not overwriting it")
    else:
        full.write_bytes(raw)
        W._readonly(full)
    return str(p), _sha(raw)


def setting_of(case):
    """The case's setting: its own `setting` if it states one, otherwise derived from its domains (residential when
    every domain is a house trade, other when any is not); None for a case with neither."""
    if case.get("setting") in SETTINGS:
        return case["setting"]
    d = [x for x in (case.get("domains") or []) if isinstance(x, str)]
    if not d:
        return None
    return "residential" if set(d) <= set(HOUSE_TRADES) else "other"


def families_in_setting(cases, setting):
    """Families with a current research case in `setting`."""
    old = {c["corrects"] for c in cases.values() if c.get("corrects")}
    return {c["family"] for c in cases.values() if c.get("family") and c["id"] not in old
            and c.get("use", "research") == "research" and setting_of(c) == setting}


def _shown(case):
    """What a reader is shown when opening a case: the original and its authored fields, not usage history."""
    return {k: v for k, v in case.items() if k not in ("usage_notes", "opened_outside_batches")}


# ------------------------------------------------------------------------------------------------- add

def brief():
    return {"brief": BRIEF}


def _authored_by_request(wd, request_id):
    """The case an earlier attempt of this request already created, if any: from its `add_case` event, or from the
    recovery of an interrupted attempt (whose journalled file name carries the request id)."""
    L = W._ledger(wd)
    for e in L["events"]:
        if e.get("event") == "add_case" and e.get("exit") == 0 and e.get("request_id") == request_id:
            return {"case_id": e["case_id"], "family": e["family"], "seq": e["seq"], "kind": e.get("kind"),
                    "corrects": e.get("corrects"), "original_sha256": e.get("original_sha256")}
        if e.get("event") == "recovered_interrupted" and e.get("op") == "add_case" and \
                any(f".add_{request_id}.json" in str(a) for a in e.get("args", [])):
            added = (e.get("changes") or {}).get("cases_added", [])
            if added:
                c = next(x for x in json.loads(W._coll(wd).read_text())["cases"] if x["id"] == added[0])
                return {"case_id": c["id"], "family": c["family"], "seq": e["seq"], "kind": "recovered",
                        "corrects": c.get("corrects"), "original_sha256": c["original_sha256"]}
    return None


def add(wd, case, participant_id, commission="case-authoring", developed_for=None, claim_record=None, casebooks=None,
        request_id=None):
    """Save a new case.  1.13.0: the authoring is recorded with its origin (commission, and what it was developed for,
    if anything), which `select` uses to keep the case from serving as independent evidence for that claim; and the
    case may be placed in casebooks at once.  Everything is validated before the case is saved.  With a
    `request_id`, a retry after any interruption finds the case the earlier attempt created and only completes what
    is missing (authoring record, placement): a request never creates two cases."""
    from . import casebooks as CB
    split_of = None
    if isinstance(case, dict) and "split_of" in case:      # 1.16.0: a split, not an ordinary field
        case = dict(case)
        split_of = case.pop("split_of")
        if not isinstance(split_of, str) or not ID_RE.match(split_of):
            raise SystemExit('"split_of": the ID of the current case being moved into a family of its own')
        if "family" in case or "corrects" in case:
            raise SystemExit('"split_of" starts a new family: omit "family" and "corrects"')
    placement = CB.check_placement(wd, casebooks) if casebooks is not None else {}
    if isinstance(developed_for, list):            # 1.22.0: what it was developed for, each compared as a claim record
        if not 0 < len(developed_for) <= 20 or not all(isinstance(x, str) and 0 < len(x.strip()) <= C.MAX for x in developed_for):
            raise SystemExit(f"developed_for: 1-20 declarations or claim records, each of 1-{C.MAX} characters")
    for k, v, n in (("developed_for", developed_for, 1000), ("claim_record", claim_record, C.MAX)):
        if v is not None and not isinstance(v, list if k == "developed_for" else ()) and (not isinstance(v, str) or not v.strip() or len(v) > n):
            raise SystemExit(f"{k}: text of 1-{n} characters")
    if request_id is not None:
        with W._session(wd):          # recover an interrupted attempt first, so its case is visible to the lookup
            pass
        done = _authored_by_request(wd, request_id)
        if done:
            out = _complete_add(wd, done, participant_id, commission, placement, developed_for, claim_record,
                                retried=True)
            return _complete_split(wd, out, split_of, participant_id, commission) if split_of else out
    if not isinstance(case, dict) or not isinstance(case.get("original"), str) or not case["original"].strip():
        raise SystemExit('a case needs "original": the case text')
    bad = sorted(RESERVED & set(case))
    if bad:
        raise SystemExit(f"these fields are assigned by the bank and cannot be supplied: {bad}")
    if len(case["original"]) > 20000 or len(json.dumps(case)) > 60000:
        raise SystemExit("case too large")
    if "domains" in case and not (isinstance(case["domains"], list) and all(isinstance(x, str) for x in case["domains"])):
        raise SystemExit('"domains" must be a list of strings')
    if "setting" in case and case["setting"] not in SETTINGS:
        raise SystemExit(f'"setting" must be one of {list(SETTINGS)} (or omitted: derived from "domains")')
    if "shares_with" in case and not (isinstance(case["shares_with"], str) and SHARES_RE.match(case["shares_with"])):
        raise SystemExit('"shares_with": a short label of lowercase letters, digits and "-" (2-80 characters)')
    with W._session(wd) as (wd, L):
        cases = _cases(wd)
        c = dict(case)
        if split_of is not None:
            prev = cases.get(split_of)
            if prev is None:
                raise SystemExit(f"split_of: no case {split_of}")
            if any(x.get("corrects") == split_of for x in cases.values()):
                raise SystemExit(f"split_of: {split_of} has been corrected; split its current version")
            if prev.get("use", "research") != "research":
                raise SystemExit(f"split_of: {split_of} is {prev.get('use')}; only a current research case is split")
            fams = sorted({x["family"] for x in cases.values() if x.get("family")})
            c["family"] = _next_id(set(fams))
            kind = "split"
        elif "corrects" in c:
            prev = cases.get(c["corrects"])
            if prev is None:
                raise SystemExit(f"no case {c['corrects']} to correct")
            if "family" in c and c["family"] != prev.get("family"):
                raise SystemExit("a correction keeps its predecessor's family")
            c["family"] = prev.get("family")
            if prev.get("use", "research") != "research":
                c["use"] = prev["use"]
            kind = "correction"
        elif "family" in c:
            fams = {x.get("family") for x in cases.values()}
            if c["family"] not in fams:
                raise SystemExit(f"no family {c['family']}; omit \"family\" to start a new family")
            kind = "sibling"
        else:
            fams = sorted({x["family"] for x in cases.values() if x.get("family")})
            c["family"] = _next_id(set(fams))
            kind = "new family"
        c["id"] = _next_id(set(cases))
        cf = Path("working") / f".add_{request_id or c['id']}.json"
        (wd / cf).write_text(json.dumps(c, ensure_ascii=False))
        r, e = W._mutate(wd, L, "add_case", ("add", str(wd / cf)),
                         lambda r: {"exit": r["exit"], "stderr": r["stderr"][-400:], "case_id": c["id"],
                                    "family": c["family"], "kind": kind, "corrects": c.get("corrects"),
                                    "original_sha256": _sha(c["original"].encode()),
                                    "fields": sorted(k for k in c if k != "original"),
                                    "participant_id": participant_id,
                                    **({"request_id": request_id} if request_id else {}),
                                    **({"split_of": {"case_id": split_of, "family": cases[split_of].get("family")}}
                                       if split_of else {}),
                                    "origin": {"commission": commission,
                                               **({"developed_for": developed_for} if developed_for else {}),
                                               **({"claim_record": claim_record} if claim_record else {})}},
                         None, participant_id)
        (wd / cf).unlink(missing_ok=True)
        if r["exit"] != 0:
            raise SystemExit("the sampler refused the case: " + r["stderr"].strip()[-300:])
    done = {"case_id": c["id"], "family": c["family"], "seq": e["seq"], "kind": kind, "corrects": c.get("corrects"),
            "original_sha256": e["original_sha256"]}
    out = _complete_add(wd, done, participant_id, commission, placement, developed_for, claim_record)
    if split_of:
        out = _complete_split(wd, out, split_of, participant_id, commission)
    off = sorted(set(c.get("domains") or []) - set(DOMAINS))
    if off:   # 1.15.0: the case is saved; the warning says the labels are outside the shared vocabulary
        out = dict(out, domains_outside_vocabulary=off,
                   domains_note="These domain values are outside the shared vocabulary (bank_add with no arguments "
                                "lists it). Whole-bank draws spread by domain, so an ad hoc value splits a field; "
                                "if a vocabulary value fits, correct the case (corrects=) to use it.")
    return out


def _complete_add(wd, done, participant_id, commission, placement, developed_for, claim_record, retried=False):
    """The steps after a case exists, each skipped if already done: the authoring record, then casebook placement."""
    from . import casebooks as CB
    reason = f"authored by {participant_id}"
    if done["kind"] == "recovered":
        # the interrupted attempt never chained its add_case event: record the case's origin now, once
        L = W._ledger(wd)
        if not any(x.get("event") == "authored_origin" and x.get("case_id") == done["case_id"] for x in L["events"]):
            with W._session(wd) as (wdd, L2):
                W._append(wdd, L2, "authored_origin", case_id=done["case_id"], family=done["family"],
                          participant_id=participant_id,
                          origin={"commission": commission, **({"developed_for": developed_for} if developed_for else {}),
                                  **({"claim_record": claim_record} if claim_record else {})},
                          note="origin of a case whose authoring was interrupted before its add_case event")
    L = W._ledger(wd)
    op = next((x for x in L["events"] if x.get("event") == "open_case" and x.get("case_id") == done["case_id"]
               and x.get("reason") == reason and x.get("exit") == 0), None)
    if op is None:     # authoring is exposure: record it as an opening by the author
        op = open_case(wd, done["case_id"], participant_id, reason=reason, commission=commission,
                       purpose="case authoring", _return_case=False)
    for k, why in placement.items():
        CB.assign(wd, k, [{"family": done["family"], **({"note": why} if why else {})}], participant_id, commission)
    return {"id": done["case_id"], "family": done["family"], "kind": done["kind"], "corrects": done["corrects"],
            "original_sha256": done["original_sha256"], "ledger_seq": done["seq"], "authoring_recorded": op["seq"],
            **({"casebooks": sorted(placement)} if placement else {}),
            **({"developed_for_recorded": True} if developed_for or claim_record else {}),
            **({"completed_earlier_attempt": True} if retried else {})}


def _complete_split(wd, out, split_of, participant_id, commission):
    """1.16.0. After the split's new case exists in its new family: make sure the ledger
    records the split (the `add_case` event carries it; a recovered, interrupted add gets a `split_family` event),
    then retire the moved case with its correction chain. Each step is skipped if already done. From the split on,
    the new family carries every exposure of the family it left (see workflow.split_descendants)."""
    L = W._ledger(wd)
    cid, fam = out["id"], out["family"]
    rec = any((e.get("event") == "add_case" and e.get("exit") == 0 and e.get("case_id") == cid and e.get("split_of"))
              or (e.get("event") == "split_family" and e.get("family_to") == fam) for e in L["events"])
    from_family = _cases(wd)[split_of].get("family")
    if not rec:
        with W._session(wd) as (wdd, L2):
            W._append(wdd, L2, "split_family", case_id=split_of, family_from=from_family, new_case_id=cid,
                      family_to=fam, participant_id=participant_id, commission=commission,
                      note="split recorded after an interrupted add")
    cases = _cases(wd)
    ret = None
    if cases[split_of].get("use", "research") != "retired":
        ret = retire(wd, split_of, participant_id, f"split into family {fam} as {cid} (CascadeLab split, #327); "
                                                   f"the new family carries the exposure of {from_family}")
    return dict(out, split_of=split_of, family_from=from_family,
                retired=(ret or {}).get("retired", _chain(cases, split_of)),
                split_note=f"{cid} starts family {fam}, which carries every exposure of {from_family}: evaluation "
                           f"draws, reference openings (for their reader and commission) and authored origins. "
                           f"{split_of} and its corrections are retired (still openable).")


# ------------------------------------------------------------------------------------------- open

def open_case(wd, case_id, participant_id, reason, commission=None, purpose=None, _return_case=True):
    """Open a known case for reference.  1.2.0: `commission` is required, and the opening excludes the family from
    evaluation draws only for this participant within this commission; from 1.2.1, 1.1.0
    openings already in a ledger are read the same way (none if they recorded no commission)."""
    if not ID_RE.match(case_id or ""):
        raise SystemExit("case_id: letters, digits and . _ : - (1-80 characters, starting with a letter or digit)")
    if not reason or not reason.strip():
        raise SystemExit("reason: required (regression, rereading, comparison, …)")
    if not isinstance(commission, str) or not commission.strip() or len(commission) > 80:
        raise SystemExit("commission: required (1-80 characters): an opening is scoped to the commission it serves")
    if not isinstance(participant_id, str) or not participant_id.strip():
        raise SystemExit("participant_id: required")
    args = ["open-case", case_id, "--reason", reason, "--commission", commission, "--purpose", purpose or "examination"]
    with W._session(wd) as (wd, L):
        if case_id not in _cases(wd):
            raise SystemExit(f"no case {case_id}")
        holder = {}

        def rec(r):
            out = json.loads(r["stdout"])["result"]["case"] if r["exit"] == 0 else None
            if out:
                holder["case"] = _shown(out)
                holder["stored"], holder["sha"] = _store_shown(wd, "case", case_id, holder["case"])
            return {"exit": r["exit"], "stderr": r["stderr"][-400:], "case_id": case_id,
                    "family": out.get("family") if out else None, "reason": reason, "commission": commission,
                    "participant_id": participant_id, "shown_file": holder.get("stored"),
                    "shown_sha256": holder.get("sha"), "exclusion": W.SCOPED}
        r, e = W._mutate(wd, L, "open_case", args, rec, None, participant_id)
        if r["exit"] != 0:
            raise SystemExit("opening refused: " + r["stderr"].strip()[-300:])
    res = {"case_id": case_id, "seq": e["seq"], "shown_sha256": e["shown_sha256"],
           "excluded_from": f"evaluation draws by {participant_id} under {commission} (no one else, no other commission)"}
    if _return_case:
        res["case"] = holder["case"]
        res["exposure"] = exposure(wd, [case_id])["cases"][case_id]
    return res


# ------------------------------------------------------------------------------- outside use, flags, retire

def note_use(wd, case_id, participant_id, commission, purpose, reference=None):
    entry = {"case_id": case_id, "commission": commission, "purpose": purpose}
    if reference:
        entry["reference"] = reference
    with W._session(wd) as (wd, L):
        if case_id not in _cases(wd):
            raise SystemExit(f"no case {case_id}")
        f = Path("working") / f".use_{case_id}.json"
        (wd / f).write_text(json.dumps([entry], ensure_ascii=False))
        r, e = W._mutate(wd, L, "note_use", ("note-use", str(wd / f)),
                         lambda r: {"exit": r["exit"], "stderr": r["stderr"][-400:], "case_id": case_id,
                                    "family": _cases(wd)[case_id].get("family"), "commission": commission,
                                    "purpose": purpose, "reference": reference, "participant_id": participant_id},
                         None, participant_id)
        (wd / f).unlink(missing_ok=True)
        if r["exit"] != 0:
            raise SystemExit("usage note refused: " + r["stderr"].strip()[-300:])
    return {"case_id": case_id, "seq": e["seq"]}


def flag(wd, case_id, participant_id, text):
    if not text or len(text) > 4000:
        raise SystemExit("a flag needs a description (up to 4000 characters)")
    with W._session(wd) as (wd, L):
        cases = _cases(wd)
        if case_id not in cases:
            raise SystemExit(f"no case {case_id}")
        e = W._append(wd, L, "flag", case_id=case_id, family=cases[case_id].get("family"), text=text,
                      participant_id=participant_id)
    return {"case_id": case_id, "seq": e["seq"],
            "note": "flag recorded; the case stays drawable — retire it, or add a correction, if it should not be"}


def _chain(cases, case_id):
    """Every version linked to case_id by corrections (predecessors and successors)."""
    out, todo = set(), [case_id]
    while todo:
        x = todo.pop()
        if x in out:
            continue
        out.add(x)
        if cases[x].get("corrects"):
            todo.append(cases[x]["corrects"])
        todo += [c["id"] for c in cases.values() if c.get("corrects") == x]
    return sorted(out)


def retire(wd, case_id, participant_id, reason):
    if not reason or not reason.strip():
        raise SystemExit("retirement needs a reason")
    with W._session(wd) as (wd, L):
        cases = _cases(wd)
        if case_id not in cases:
            raise SystemExit(f"no case {case_id}")
        ids = _chain(cases, case_id)

        def action():
            before = W._coll(wd).read_bytes()
            d = json.loads(before)
            for c in d["cases"]:
                if c["id"] in ids:
                    c["use"] = "retired"
            W.atomic_write(W._coll(wd), (json.dumps(d, ensure_ascii=False, indent=2) + "\n").encode())
            r = W._run_sampler(wd, "validate")
            if r["exit"] != 0:                       # never leave an invalid collection behind
                W.atomic_write(W._coll(wd), before)
            return r

        r, e = W._journalled(wd, L, "retire", ("retire", case_id), action,
                             lambda r: {"exit": r["exit"], "stderr": r["stderr"][-400:], "case_id": case_id,
                                        "retired_ids": ids, "family": cases[case_id].get("family"),
                                        "reason": reason, "participant_id": participant_id,
                                        "collection_after_sha256": W.sha256_file(W._coll(wd))},
                             None, participant_id)
        if r["exit"] != 0:
            raise SystemExit("retirement left an invalid collection (recorded): " + r["stderr"][-300:])
    return {"retired": ids, "seq": e["seq"], "note": "withdrawn from future draws; still openable"}


# -------------------------------------------------------------------------------------------- exposure

def ledger_exposure(L):
    """Per case, from the ledger (1.2.0): `reference` exposure (single-case openings and shelf searches, each
    excluding the family only for its participant within its commission), `evaluation` exposure (family draws),
    and `noted` (1.2.1: outside uses, authoring and openings that recorded no commission; they exclude nothing).
    `global` is kept as an empty kind for readers of 1.2.0 output: since 1.2.1 nothing single-case excludes for
    everyone."""
    s = W.state(L)
    out = {}

    def put(cid, kind, item):
        out.setdefault(cid, {"reference": [], "evaluation": [], "global": [], "noted": []})[kind].append(item)
    for pos, e in W.positioned(L):
        k, ok = e.get("event"), e.get("exit", 0) == 0
        if not ok:
            continue
        where = {"seq": e.get("seq"), "position": list(pos), "at": e.get("at")}
        if k == "open_case" and e.get("case_id"):
            if e.get("participant_id") and e.get("commission"):
                put(e["case_id"], "reference", dict(where, how="opening" if e.get("exclusion") == W.SCOPED
                                                    else "opening (1.1.0; scoped from 1.2.1)",
                                                    participant_id=e.get("participant_id"),
                                                    commission=e.get("commission"), reason=e.get("reason"),
                                                    excludes=f"draws by {e.get('participant_id')} under {e.get('commission')}"))
            else:
                put(e["case_id"], "noted", dict(where, how="opening with no commission (1.1.0; excludes nothing)",
                                                participant_id=e.get("participant_id")))
        elif k == "find":
            for x in e.get("results", []):
                put(x["case_id"], "reference", dict(where, how="shelf search result",
                                                    participant_id=e.get("participant_id"), commission=e.get("commission"),
                                                    excludes=f"draws by {e.get('participant_id')} under {e.get('commission')}"))
        elif k == "note_use" and e.get("case_id"):
            put(e["case_id"], "noted", dict(where, how="outside use (excludes nothing)",
                                            participant_id=e.get("participant_id"), commission=e.get("commission")))
        elif k == "add_case" and e.get("case_id"):
            put(e["case_id"], "noted", dict(where, how="authoring (excludes nothing)",
                                            participant_id=e.get("participant_id")))
        elif k == "select" and e.get("batch"):
            pre = s["preregistrations"].get(e.get("prereg_id")) or {}
            for x in e.get("selected", []):
                put(x["id"], "evaluation", dict(where, how=f"{e.get('kind')} draw", batch=e["batch"],
                                                participant_id=e.get("participant_id"),
                                                commission=pre.get("commission"),
                                                opened=e["batch"] in s["openings"]))
    return out


def exposure(wd, ids=None):
    """Known exposure per case (openings, batch draws, outside uses, flags, retirement) and the ledger's gaps.
    1.2.0: each case also lists its exposure by kind (`reference`, `evaluation`, `global`).
    Missing history is never evidence that a case is unseen."""
    wd = Path(wd).resolve()
    L = W._ledger(wd)
    cases = _cases(wd)
    want = list(ids) if ids else []
    fam = {}
    for c in cases.values():
        fam.setdefault(c.get("family"), []).append(c["id"])
    sel = []
    for x in want:
        sel += fam.get(x, []) if x in fam and x not in cases else [x]
    for x in sel:
        if x not in cases:
            raise SystemExit(f"no case or family {x}")
    r = W._run_sampler(wd, "usage") if not sel else None
    usage = json.loads(r["stdout"]) if r and r["exit"] == 0 else {}
    if sel:
        usage = {}
        for x in sel:
            rr = W._require_ok(W._run_sampler(wd, "usage", "--case", x), "usage")
            usage.update(json.loads(rr["stdout"]))
    old = {}
    for c in cases.values():
        if c.get("corrects"):
            old.setdefault(c["corrects"], []).append(c["id"])
    flags = {}
    for e in L["events"]:
        if e["event"] == "flag":
            flags.setdefault(e["case_id"], []).append({"seq": e["seq"], "at": e["at"], "by": e.get("participant_id"),
                                                       "text": e["text"]})
    out = {}
    lx = ledger_exposure(L)
    parents = {}                                     # 1.16.0: split family -> the families it came from
    for a, b in W.state(L).get("splits", []):
        parents.setdefault(b, []).append(a)

    def ancestry(f):
        seen, todo = [], list(parents.get(f, []))
        while todo:
            a = todo.pop(0)
            if a not in seen:
                seen.append(a)
                todo += parents.get(a, [])
        return seen
    for x in (sel or sorted(cases)):
        c = cases[x]
        u = usage.get(x, {}).get("uses", [])
        out[x] = {"family": c.get("family"), "use": c.get("use", "research"),
                  "drawable": c.get("use", "research") == "research" and x not in old,
                  "corrects": c.get("corrects"), "superseded_by": old.get(x, []),
                  "known_uses": len(u), "uses": u, "flags": flags.get(x, []),
                  "exposure_by_kind": lx.get(x, {"reference": [], "evaluation": [], "global": [], "noted": []}),
                  **({"carries_exposure_of_families": ancestry(c.get("family"))} if ancestry(c.get("family")) else {})}
    return {"cases": out, "unresolved_history": [u["item"] for u in W.unresolved(L)],
            "ledger_kind": L.get("kind"), "ledger_head": W.head(L),
            "exposure_kinds": {"reference": "opened or found for reference: excluded from evaluation draws only for that "
                                            "participant within that commission",
                               "evaluation": "drawn in a family draw (batch): excluded from later draws only in the "
                                             "same line of work (its commission, those it continues, those that "
                                             "continue it), for the same claim record, or while the draw is open "
                                             "(1.17.0); otherwise recorded, not spent",
                               "global": "none since CascadeLab 1.2.1 (kept for compatibility)",
                               "noted": "outside uses, authoring, openings with no commission: excludes nothing"},
            "splits": "a family split from another (carries_exposure_of_families) is excluded wherever any of those "
                      "families is: their exposure is listed under their own cases (1.16.0)",
            "qualification": "Known exposure only. Missing history is not evidence that a case is unseen; "
                             "establish claim-relative independence by evidence for the specific claim."}


# ----------------------------------------------------------------------------------------------- draw

def draw(wd, request_id, families, participant_id, commission, purpose, *, role="investigator",
         kind="evaluation", claim=None, scope=None, counterexample_criterion=None, questions=None,
         label="domains", allow_exploratory_discovery=False, seal_id=None, casebook=None, claim_record=None,
         setting=None, commission_line=None):
    """Preregister → select → open → reader packet, idempotent by request id (each stage is checked against the
    ledger, so a retry resumes and never draws twice).  1.13.0: `casebook` restricts the population to that
    casebook's families (recorded in the rule; drawn by the casebook sampler); `claim_record` names the research
    record a claim is about, so families authored for it are excluded.  1.16.0: `setting` (residential or other)
    restricts the population to families in that setting (within the casebook, if one is named); the families are
    recorded in the rule, so the draw reproduces from it.  Casebook draws pool small fields too.
    1.17.0: `commission_line` is the commission followed by every commission it continues (the gateway supplies it
    from the research memory); an earlier draw's families are excluded only within that line of work, for the same
    claim record, or while the earlier draw is open (a used case is marked, not disabled)."""
    if commission_line is not None:
        if not (isinstance(commission_line, list) and commission_line and commission_line[0] == commission
                and all(isinstance(x, str) and x for x in commission_line)):
            raise SystemExit("commission_line: the commission followed by the commissions it continues")
    if setting is not None and setting not in SETTINGS:
        raise SystemExit(f"setting: one of {list(SETTINGS)}")
    questions = questions or ["What does this record establish, in its own words?",
                              "What does it rule out, if anything?",
                              "What does it leave open, or not address?"]
    wd = Path(wd).resolve()
    s = W.state(W._ledger(wd))
    if seal_id is not None and claim is not None:
        raise SystemExit("claim: omit it on a sealed draw (seal_id): the bank holds the claim")
    if request_id in s["preregistrations"] and s["seal_links"].get(request_id) != seal_id:
        raise SystemExit(f"seal_id: draw {request_id} was registered "
                         + (f"tied to {s['seal_links'][request_id]}" if s["seal_links"].get(request_id) else "unsealed")
                         + "; a retry must repeat it")
    if request_id not in s["preregistrations"]:
        cand = bound = None
        if seal_id is not None:
            if seal_id not in s["seals"]:
                raise SystemExit(f"seal_id: no seal {seal_id!r} in this ledger (seal the claim first with bank_seal)")
            cand = s["seals"][seal_id][1]["claim_digest"]
            claim = f"(sealed claim {seal_id}: held by the bank until answers are registered)"
        if seal_id is not None:          # 1.20.0: slots are built on the same exclusions `select` will apply
            bound, _ = W.seal_identity(wd, s, seal_id)
        pop = None
        if casebook is not None:
            from . import casebooks as CB
            fams, dsha = CB.members(wd, casebook)
            pop = {"casebook": casebook, "definition_sha256": dsha, "families": sorted(fams)}
        if setting is not None:
            sf = families_in_setting(_cases(wd), setting)
            fams = sf & set(pop["families"]) if pop else sf
            if not fams:
                raise SystemExit(f"setting: no {setting} families" + (f" in casebook {casebook}" if casebook else ""))
            pop = dict(pop or {}, setting=setting, families=sorted(fams))
        where = (f" within casebook {casebook}" if casebook else "") + (f" in the {setting} setting" if setting else "")
        # 1.15.0 / 1.16.0: small fields share one 'other fields' slot, in every draw
        pool = POOL_BELOW
        try:     # spread the draw across distinct label values when the eligible population allows it
            rule = W.rule_template(wd, families=families, label=label, seed=request_id,
                                   participant_id=participant_id, commission=commission,
                                   population=set(pop["families"]) if pop else None, claim_record=bound or claim_record,
                                   pool_below=pool, line=commission_line)
            rule.pop("lab_rule_template", None)
            pooled = (rule.get("pooling") or {}).get("pooled_values")
            rule["lab_strategy"] = f"stratified by {label}{where}" + (
                f"; {label} values with fewer than {pool} eligible families pooled into one '{W.POOLED}' slot "
                f"({len(pooled)} values)" if pooled else "")
        except SystemExit:   # otherwise any eligible families (unlabelled cases included)
            rule = {"slots": [{"name": f"s{i + 1}"} for i in range(families)],
                    "lab_strategy": f"unstratified{where} (fewer than {families} {label} values with eligible families)"}
        if pop:
            rule["population"] = pop
        claim = claim or "(exploratory draw: no frozen claim supplied)"
        reg = {"prereg_id": request_id, "batch_id": request_id, "claim": claim,
               "scope": scope or "as described by the purpose", "candidate_sha256": cand or _sha(claim.encode()),
               "counterexample_criterion": counterexample_criterion or "not stated (exploratory)", "rule": rule,
               "seed": request_id, "kind": kind, "commission": commission, "role": role,
               "participant_id": participant_id, "purpose": purpose,
               **({"casebook": casebook} if casebook else {}), **({"claim_record": claim_record} if claim_record else {}),
               **({"commission_line": commission_line} if commission_line else {})}
        if seal_id is not None:
            reg["seal_id"] = seal_id
        pf = wd / "prereg" / f".pending_{request_id}.json"
        pf.parent.mkdir(exist_ok=True)
        pf.write_text(json.dumps(reg, indent=1))
        W.preregister(wd, pf)
        pf.unlink(missing_ok=True)
    s = W.state(W._ledger(wd))
    if request_id not in s["selections"]:
        r = W.select(wd, request_id, allow_exploratory_discovery=allow_exploratory_discovery)
        if r.get("exit") != 0:
            raise SystemExit("the sampler could not satisfy this draw (recorded): " + str(r.get("stderr"))[-300:])
    s = W.state(W._ledger(wd))
    if request_id not in s["openings"]:
        r = W.open_batch(wd, request_id, participant_id)
        if r.get("exit") != 0:
            raise SystemExit("opening failed (recorded): " + str(r.get("stderr"))[-300:])
    out = wd / "packets" / request_id
    pkt = out / f"reader_packet_{request_id}_{participant_id}.json"
    if not pkt.exists():
        qf = wd / "prereg" / f".questions_{request_id}.json"
        qf.write_text(json.dumps({"questions": questions}))
        W.reader_packet(wd, request_id, qf, participant_id, out)
        qf.unlink(missing_ok=True)
    L = W._ledger(wd)
    sel = W.state(L)["selections"][request_id]
    packet = json.loads(pkt.read_text())
    rulef = json.loads((wd / "working" / f"rule_{request_id}.json").read_text())
    s2 = W.state(L)
    fams = [x["family"] for x in sel.get("selected", [])]
    groups, sources = shared_sources(_cases(wd), set(fams))
    named = claim_record or (seal_id and seal_id in s2["seals"] and s2["seals"][seal_id][1].get("identity_digest"))
    origins = [dict(o, family=f) for f in fams for o in s2["authored"].get(f, [])]
    return {"request_id": request_id, "batch": request_id, "packet": packet,
            "provenance": {"label": sel.get("label"), "kind": sel.get("kind"),
                           "strategy": rulef.get("lab_strategy"),
                           **({"pooling": rulef["pooling"]} if rulef.get("pooling") else {}),
                           "selected_case_ids": [r["id"] for r in packet["records"]],
                           "families": fams, "independent_sources": sources,
                           **({"shared_sources": groups, "shared_sources_note": "families in one group rest on one "
                               f"source or subject: weigh each group as one ({len(fams)} families, {sources} "
                               "independent sources)"} if groups else {}),
                           **({} if named else {"claim_identity": "none named: families already used for the same "
                               "claim could not be left out, so claim-specific independence is not certified"}),
                           **({"casebook": rulef["population"].get("casebook"),
                               "casebook_definition_sha256": rulef["population"].get("definition_sha256"),
                               "population_families": len(rulef["population"]["families"]),
                               **({"setting": rulef["population"]["setting"]}
                                  if rulef["population"].get("setting") else {})}
                              if rulef.get("population") else {"casebook": None}),
                           "authored_in_bank": origins,
                           "authored_note": ("Cases written in the bank carry their origin. The bank excludes families "
                                             "written for this claim record or by this participant in this "
                                             "commission; whether any other authored case bears independently on "
                                             "the claim is a judgment its origin informs.") if origins else None,
                           "ledger_head": W.head(L), "ledger_seq": L["events"][-1]["seq"],
                           "unresolved_history": [u["item"] for u in W.unresolved(L)], "ledger_kind": L.get("kind"),
                           **({"seal_id": seal_id, "sealed": "the claim is held by the bank; register answers with "
                               "bank_answers, then bank_unseal"} if seal_id else {}),
                           "qualification": "Labels are never 'fresh' or 'unseen'. Missing history is not evidence "
                                            "that a case is unseen; establish claim-relative independence by evidence "
                                            "for the specific claim."}}
