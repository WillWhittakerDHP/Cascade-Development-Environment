"""Casebooks (CascadeLab 1.13.0): distinct intellectual collections over the one bank.

Owner, 8 Dec 2026: one population, one family identity and one exposure ledger; casebooks are collections an
investigator can discover, read from, and draw from, alongside draws from the whole bank.

A casebook has a title, a description written to say what kinds of situations it holds and why they are worth
thinking with, optional one-line sketches of the situations (written by curators, never quoted from a case), and
members. Membership is by FAMILY, so every variant of a situation belongs together and a family drawn through one
casebook is the same family everywhere: exposure, holdouts and sealed examinations are unchanged. A member may carry
a curator's note on what makes it interesting for that casebook. Notes are shown with search and browse results;
they are never in a reader packet (packets carry only original text) and never in a case record.

Storage. Every change writes the complete definition as an immutable snapshot (`casebooks/def-<sha12>.json`) and
appends a `casebook` event naming its SHA-256, so the definition in force at any ledger position (and therefore the
population of any casebook draw) can be reconstructed. A casebook draw also records its exact family list in its
rule (casebook_sampler.py), so the draw itself never depends on this file.

Nothing here reads case narratives except to show them through `shelf` on request; the catalogue is metadata only
and reading it is not exposure.
"""
import json
import re
from pathlib import Path

from . import workflow as W

SCHEMA = "CASCADELAB-CASEBOOKS-1"
ID_RE = re.compile(r"^[a-z][a-z0-9-]{1,47}$")
LIMITS = {"title": 120, "description": 4000, "coverage": 4000, "sketch": 300, "sketches": 12, "note": 1000,
          "members": 500}
LABELS = ("domains", "scale", "complexity", "difficulty", "source_channel")
WHOLE_BANK = {"id": "(whole bank)", "title": "The whole bank",
              "description": "Every current case, whatever casebooks it belongs to. A draw that names no casebook "
                             "comes from here, spread across trade domains as before."}


def _empty():
    return {"schema": SCHEMA, "casebooks": {}}


def _events(L):
    """Casebook changes on this ledger. Casebooks are curated on the authoritative bank: a change made on a branch
    is imported with its events by a reconcile, but does not change the definitions in force here."""
    return [e for e in L["events"] if e.get("event") == "casebook" and e.get("exit", 0) == 0]


def current(wd, L=None):
    """(definitions, sha256) in force at the ledger head; ({}, None) before any casebook exists."""
    wd = Path(wd).resolve()
    L = L or W._ledger(wd)
    ev = _events(L)
    if not ev:
        return _empty(), None
    last = ev[-1]
    raw = (wd / last["stored"]).read_bytes()
    if W.sha_bytes(raw) != last["definition_sha256"]:
        raise W.LedgerError(f"casebook definition {last['stored']} does not match its recorded SHA-256")
    return json.loads(raw), last["definition_sha256"]


def members(wd, casebook, L=None):
    """(families, definition_sha256) of one casebook; refuses an unknown or empty casebook."""
    d, sha = current(wd, L)
    cb = d["casebooks"].get(casebook)
    if cb is None:
        known = ", ".join(sorted(d["casebooks"])) or "none yet"
        raise SystemExit(f"casebook: no casebook {casebook!r} (casebooks: {known}); bank_catalogue lists them")
    fams = set(cb["members"])
    if not fams:
        raise SystemExit(f"casebook: {casebook!r} has no members yet")
    return fams, sha


def membership(wd, families, L=None):
    """{family: [{casebook, title, note}]} for the given families (for search and browse results)."""
    d, _ = current(wd, L)
    out = {}
    for cid, cb in sorted(d["casebooks"].items()):
        for f in families:
            m = cb["members"].get(f)
            if m is not None:
                out.setdefault(f, []).append({"casebook": cid, "title": cb["title"],
                                              **({"note": m["note"]} if m.get("note") else {})})
    return out


def _text(v, k, n, required=True):
    if v is None and not required:
        return None
    if not isinstance(v, str) or not v.strip() or len(v) > n:
        raise SystemExit(f"{k}: {'required, ' if required else ''}text of 1-{n} characters")
    return v.strip()


def _who(participant_id, commission):
    for k, v in (("participant_id", participant_id), ("commission", commission)):
        if not isinstance(v, str) or not v.strip() or len(v) > 80:
            raise SystemExit(f"{k}: required, 1-80 characters")


def _save(wd, L, d, action, casebook, participant_id, commission, **summary):
    raw = json.dumps(d, indent=1, ensure_ascii=False, sort_keys=True).encode()
    sha = W.sha_bytes(raw)
    rel = Path("casebooks") / f"def-{sha[:12]}.json"
    (wd / "casebooks").mkdir(exist_ok=True)
    if not (wd / rel).exists():
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
    e = W._append(wd, L, "casebook", action=action, casebook=casebook, definition_sha256=sha, stored=str(rel),
                  participant_id=participant_id, commission=commission, **summary)
    return {"casebook": casebook, "action": action, "definition_sha256": sha, "seq": e["seq"], **summary}


def define(wd, casebook, participant_id, commission, title=None, description=None, sketches=None, coverage=None):
    """Create a casebook, or revise its title, description, sketches or coverage account (members are unchanged).
    `coverage`: what curators sought for it, what they found, where it is thin and what was not searched (after
    the CasePop coverage tally), so an investigator knows what the casebook can and cannot offer."""
    if not isinstance(casebook, str) or not ID_RE.match(casebook):
        raise SystemExit("casebook: an ID of 2-48 characters: lowercase letters, digits and '-', starting with a letter")
    _who(participant_id, commission)
    if sketches is not None:
        if not isinstance(sketches, list) or len(sketches) > LIMITS["sketches"]:
            raise SystemExit(f"sketches: a list of up to {LIMITS['sketches']} one-line sketches")
        sketches = [_text(s, "sketches[]", LIMITS["sketch"]) for s in sketches]
    with W._session(wd) as (wd, L):
        d, _ = current(wd, L)
        new = casebook not in d["casebooks"]
        cb = d["casebooks"].setdefault(casebook, {"members": {}, "created_by": participant_id, "created_at": W.now()})
        if new:
            cb["title"] = _text(title, "title", LIMITS["title"])
            cb["description"] = _text(description, "description", LIMITS["description"])
        else:
            if title is None and description is None and sketches is None and coverage is None:
                raise SystemExit("nothing to change: give a title, description, sketches or coverage")
            if title is not None:
                cb["title"] = _text(title, "title", LIMITS["title"])
            if description is not None:
                cb["description"] = _text(description, "description", LIMITS["description"])
        if sketches is not None:
            cb["sketches"] = sketches
        if coverage is not None:
            cb["coverage"] = _text(coverage, "coverage", LIMITS["coverage"])
        cb["revised_by"], cb["revised_at"] = participant_id, W.now()
        return _save(wd, L, d, "create" if new else "revise", casebook, participant_id, commission)


def _families(wd):
    """family -> current research case IDs (metadata only)."""
    d = json.loads(W._coll(wd).read_text())
    old = {c["corrects"] for c in d["cases"] if c.get("corrects")}
    out = {}
    for c in d["cases"]:
        if c.get("family"):
            out.setdefault(c["family"], [])
            if c.get("use", "research") == "research" and c["id"] not in old:
                out[c["family"]].append(c["id"])
    return out, {c["id"]: c.get("family") for c in d["cases"]}


def check_note(note):
    """A member note, validated (None if absent). Shared by assign and by bank_add's placement pre-check."""
    return _text(note, "members[].note", LIMITS["note"], required=False)


def check_placement(wd, casebooks):
    """Validate a bank_add placement completely before anything is saved: {casebook: note or None}."""
    if isinstance(casebooks, list):
        casebooks = {c: None for c in casebooks}
    if not isinstance(casebooks, dict) or not casebooks or not all(isinstance(k, str) for k in casebooks):
        raise SystemExit('casebooks: a list of casebook IDs, or {"<casebook>": "<why it belongs>"}')
    known = current(wd)[0]["casebooks"]
    out = {}
    for k, note in casebooks.items():
        if k not in known:
            raise SystemExit(f"casebooks: no casebook {k!r} (bank_catalogue lists them)")
        if note is not None and not isinstance(note, str):
            raise SystemExit(f"casebooks: the note for {k!r} must be text")
        out[k] = check_note(note) if note else None
    return out


def assign(wd, casebook, entries, participant_id, commission):
    """Add families (or the families of case IDs) to a casebook, each with an optional note. A family already in
    the casebook gets its note replaced when a new one is given."""
    _who(participant_id, commission)
    if not isinstance(entries, list) or not entries or len(entries) > LIMITS["members"]:
        raise SystemExit(f"members: a list of 1-{LIMITS['members']} entries, each {{\"family\" or \"case_id\", \"note\"}}")
    with W._session(wd) as (wd, L):
        d, _ = current(wd, L)
        cb = d["casebooks"].get(casebook)
        if cb is None:
            raise SystemExit(f"casebook: no casebook {casebook!r}; create it first (action=define)")
        fams, case_family = _families(wd)
        added, renoted = [], []
        for x in entries:
            if not isinstance(x, dict):
                raise SystemExit("members[]: each entry is an object with \"family\" or \"case_id\"")
            f = x.get("family") or case_family.get(x.get("case_id"))
            if not f or f not in fams:
                raise SystemExit(f"members[]: no family for {x.get('family') or x.get('case_id')!r}")
            note = check_note(x.get("note"))
            m = cb["members"].get(f)
            if m is None:
                cb["members"][f] = {"by": participant_id, "at": W.now(), **({"note": note} if note else {})}
                added.append(f)
            elif note and note != m.get("note"):
                m.update(note=note, by=participant_id, at=W.now())
                renoted.append(f)
        if not added and not renoted:
            return {"casebook": casebook, "action": "assign", "unchanged": True}
        return _save(wd, L, d, "assign", casebook, participant_id, commission, families_added=sorted(added),
                     families_renoted=sorted(renoted))


def unassign(wd, casebook, families, participant_id, commission, reason):
    _who(participant_id, commission)
    reason = _text(reason, "reason", 1000)
    if not isinstance(families, list) or not families:
        raise SystemExit("families: a nonempty list of family IDs")
    with W._session(wd) as (wd, L):
        d, _ = current(wd, L)
        cb = d["casebooks"].get(casebook)
        if cb is None:
            raise SystemExit(f"casebook: no casebook {casebook!r}")
        gone = sorted(f for f in families if cb["members"].pop(f, None) is not None)
        if not gone:
            return {"casebook": casebook, "action": "unassign", "unchanged": True}
        return _save(wd, L, d, "unassign", casebook, participant_id, commission, families_removed=gone, reason=reason)


def _spread(rows):
    out = {}
    for k in ("domains", "scale"):
        cnt = {}
        for r in rows:
            v = r.get(k)
            for vv in (v if isinstance(v, list) else [v] if v else []):
                cnt[vv] = cnt.get(vv, 0) + 1
        out[k] = dict(sorted(cnt.items(), key=lambda kv: (-kv[1], kv[0])))
    return out


def catalogue(wd):
    """What the bank holds: each casebook's title, description and sketches, its size and its spread across trades
    and scale; and the same for the whole bank. Metadata only: no case text, no family names, and nothing about
    which families are held in open draws, so reading the catalogue is not exposure."""
    wd = Path(wd).resolve()
    L = W._ledger(wd)
    d, sha = current(wd, L)
    coll = json.loads(W._coll(wd).read_text())
    old = {c["corrects"] for c in coll["cases"] if c.get("corrects")}
    cur = [c for c in coll["cases"] if c.get("family") and c.get("use", "research") == "research" and c["id"] not in old]
    by_fam = {}
    for c in cur:
        by_fam.setdefault(c["family"], c)

    def entry(meta, fams):
        rows = [by_fam[f] for f in fams if f in by_fam]
        return dict(meta, families=len(fams), current_families=len(rows), spread=_spread(rows))
    books = [entry(WHOLE_BANK, set(by_fam))]
    for cid, cb in sorted(d["casebooks"].items()):
        books.append(entry({"id": cid, "title": cb["title"], "description": cb["description"],
                            **({"sketches": cb["sketches"]} if cb.get("sketches") else {}),
                            **({"coverage": cb["coverage"]} if cb.get("coverage") else {}),
                            "curated_by": sorted({cb.get("created_by")} | {m.get("by") for m in cb["members"].values()}
                                                 - {None})}, set(cb["members"])))
    return {"casebooks": books, "definition_sha256": sha, "ledger_head": W.head(L),
            "how": {"read": "bank_find(casebook=ID) with no topic: a few cases chosen at random, to think with "
                            "(read=true returns their text). With a topic: search within the casebook.",
                    "draw": "bank_draw(casebook=ID, ...): independent families from that casebook, for an examination "
                            "of a claim; with no casebook, from the whole bank.",
                    "grow": "bank_add (a new case; it may name casebooks), bank_casebook (define a casebook, or "
                            "add or remove members with a note on why each belongs), bank_survey (read a casebook "
                            "or the whole bank systematically, sharing it out among readers)."},
            "exposure": "Reading this catalogue is not exposure. Reading cases (bank_find, bank_open) excludes "
                        "those families only from evaluation draws by you under your commission; informal "
                        "reading excludes nothing. Draws are what spend families."}
