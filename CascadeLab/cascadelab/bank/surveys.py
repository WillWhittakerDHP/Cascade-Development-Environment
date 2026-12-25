"""Surveys (CascadeLab 1.13.0): systematic reading of a casebook or the whole bank while the bank keeps changing.

A survey fixes its population when it starts: every current family in its scope (the whole bank, or one
casebook), in an order fixed by a hash of the survey ID and the family. That list is an immutable snapshot named in
a `survey` ledger event. Positions never move:

  * `read(survey, offset, limit)` shows the families at positions offset .. offset+limit-1, each with ALL its
    current variants (siblings), since one variant need not show what the family offers;
  * a family that is in an open draw, reserved, or no longer current when its position is read is DEFERRED: it is
    not shown and nothing is said about it beyond its position, so examinations are respected;
  * `remaining` reads the next uncovered, now-available positions in order (deferred families, once released);
  * `extend` appends families added to the scope since the survey began (or since its last extension) at the END,
    so readers' existing assignments never shift.

Coverage is computed from the ledger: a family is covered once a survey reading has shown it. A survey reading is a
reading like any other: each family shown is excluded from evaluation draws by that reader under that commission
only, and informal reading excludes nothing.
"""
import json
import re
from pathlib import Path

from . import workflow as W

SURVEY_RE = re.compile(r"^[a-z][a-z0-9-]{2,47}$")
MAX_PAGE = 25


def _events(L, survey=None):
    return [e for e in L["events"] if e.get("event") == "survey" and (survey is None or e.get("survey") == survey)]


def _key(survey, family):
    return W.sha_bytes(W.canon([survey, family]))


def _current_families(wd, casebook=None, L=None):
    """family -> current research case IDs (in ID order), within the casebook if given."""
    d = json.loads(W._coll(wd).read_text())
    old = {c["corrects"] for c in d["cases"] if c.get("corrects")}
    out = {}
    for c in d["cases"]:
        if c.get("family") and c.get("use", "research") == "research" and c["id"] not in old:
            out.setdefault(c["family"], []).append(c["id"])
    if casebook is not None:
        from . import casebooks as CB
        fams, _ = CB.members(wd, casebook, L)
        out = {f: v for f, v in out.items() if f in fams}
    return out


def definition(wd, survey, L=None):
    """(order, scope casebook or None, last snapshot sha) of a survey; refuses an unknown survey."""
    wd = Path(wd).resolve()
    L = L or W._ledger(wd)
    ev = _events(L, survey)
    if not ev:
        raise SystemExit(f"survey: no survey {survey!r} (start one with action=start)")
    last = ev[-1]
    raw = (wd / last["stored"]).read_bytes()
    if W.sha_bytes(raw) != last["order_sha256"]:
        raise W.LedgerError(f"survey order {last['stored']} does not match its recorded SHA-256")
    d = json.loads(raw)
    return d["order"], d.get("casebook"), last["order_sha256"]


def _store(wd, L, survey, d, action, participant_id, commission, **kw):
    raw = json.dumps(d, indent=1, ensure_ascii=False).encode()
    sha = W.sha_bytes(raw)
    rel = Path("surveys") / f"{survey}-{sha[:12]}.json"
    (wd / "surveys").mkdir(exist_ok=True)
    if not (wd / rel).exists():
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
    e = W._append(wd, L, "survey", survey=survey, action=action, order_sha256=sha, stored=str(rel),
                  families=len(d["order"]), casebook=d.get("casebook"), participant_id=participant_id,
                  commission=commission, **kw)
    return {"survey": survey, "action": action, "families": len(d["order"]), "seq": e["seq"], **kw}


def start(wd, survey, participant_id, commission, casebook=None):
    if not isinstance(survey, str) or not SURVEY_RE.match(survey):
        raise SystemExit("survey: an ID of 3-48 characters: lowercase letters, digits and '-', starting with a letter")
    with W._session(wd) as (wd, L):
        if _events(L, survey):
            raise SystemExit(f"survey: {survey!r} already exists; a survey's order is fixed once (use action=extend)")
        fams = _current_families(wd, casebook, L)
        order = sorted(fams, key=lambda f: _key(survey, f))
        return _store(wd, L, survey, {"survey": survey, "casebook": casebook, "order": order}, "start",
                      participant_id, commission)


def extend(wd, survey, participant_id, commission):
    """Append families that have entered the survey's scope since it began; existing positions are unchanged."""
    with W._session(wd) as (wd, L):
        order, casebook, _ = definition(wd, survey, L)
        have = set(order)
        new = sorted((f for f in _current_families(wd, casebook, L) if f not in have), key=lambda f: _key(survey, f))
        if not new:
            return {"survey": survey, "action": "extend", "unchanged": True, "families": len(order)}
        return _store(wd, L, survey, {"survey": survey, "casebook": casebook, "order": order + new}, "extend",
                      participant_id, commission, appended=len(new), first_new_offset=len(order))


def _covered(L, survey):
    out = set()
    for e in L["events"]:
        if e.get("event") == "find" and e.get("survey") == survey and e.get("exit", 0) == 0:
            out |= {x["family"] for x in e.get("results", [])}
    return out


def _on_shelf(wd, L):
    from . import shelf as SH
    fams, _ = SH.eligible_families(wd, L)
    return fams                                  # families on the shelf now (not held, not reserved)


def status(wd, survey):
    wd = Path(wd).resolve()
    L = W._ledger(wd)
    order, casebook, sha = definition(wd, survey, L)
    cov = _covered(L, survey)
    uncovered = [i for i, f in enumerate(order) if f not in cov]
    new = [f for f in _current_families(wd, casebook, L) if f not in set(order)]
    return {"survey": survey, "casebook": casebook, "families": len(order), "covered": len(order) - len(uncovered),
            "uncovered_positions": uncovered[:500], "uncovered": len(uncovered),
            "added_since": len(new), "order_sha256": sha,
            "next": ("read the uncovered positions with bank_find(survey=…, remaining=true)" if uncovered else
                     "every position has been read") +
                    ("; families have been added since: bank_survey(action=extend) appends them at the end"
                     if new else "")}


def page(wd, L, survey, offset, limit, remaining):
    """Families to show for a survey reading: (shown [(family, [case IDs])], deferred positions, next offset)."""
    if not isinstance(limit, int) or not 1 <= limit <= MAX_PAGE:
        raise SystemExit(f"limit: an integer 1-{MAX_PAGE}")
    order, casebook, sha = definition(wd, survey, L)
    cur = _current_families(wd, casebook, L)
    shelf = _on_shelf(wd, L)
    if remaining:
        cov = _covered(L, survey)
        picks = [i for i, f in enumerate(order) if f not in cov and f in shelf and f in cur][:limit]
        return [(order[i], cur[order[i]], i) for i in picks], [], None, sha
    if not isinstance(offset, int) or isinstance(offset, bool) or offset < 0:
        raise SystemExit("offset: an integer 0 or more")
    shown, deferred = [], []
    for i in range(offset, min(offset + limit, len(order))):
        f = order[i]
        if f in shelf and f in cur:
            shown.append((f, cur[f], i))
        else:
            deferred.append(i)
    nxt = offset + limit if offset + limit < len(order) else None
    return shown, deferred, nxt, sha
