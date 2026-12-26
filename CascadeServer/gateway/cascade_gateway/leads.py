"""Opening leads for the Architect and the Lexicographer.

A specialist issued as architect-N or lexicographer-N gets, with the first call it makes to the server under its
participant id, a short ranked list of what is worth looking at in its scope: rows of the served edition's
`leads/leads.json` (CascadeMemory/consolidation/leads.py) and the sweep's candidates.  Nothing is written by hand, no
model is called, and nobody owes a lead anything.

The scope is what the assignment names (`participant_issue(scope=…)`, or declarations, modules and files its purpose
mentions), or the whole corpus.  What a participant has been given is remembered by lead, so asking again for the same
scope gives only what is new or changed since, and a wider scope gives what it adds.  An independent reading or a
juror's (`independent`, or a purpose that says so) is given nothing: neither the leads nor how many there are.
"""
from __future__ import annotations

import json
import re

from . import candidates as CA, core as C, edition as ED, facts as F

ROOT = C.STATE / "opening-leads"
ROLE = re.compile(r"^(architect|lexicographer)-\d+$")
SHOWN, PER_KIND, KEPT, PAGE = 9, 2, 20000, 50
SWEEP = {"architect": {"duplicate": "equal", "equivalent": "equal", "already_adopted": "equal", "generalization": "general",
                       "limit_on_hypothesis": "general", "unused_assumption": "unused", "repeated_construction": "general",
                       "proved_inside": "rebuilt", "common_part": "rebuilt"},
         "lexicographer": {"duplicate": "names", "already_adopted": "names"}}
ORDER = {"architect": ("not_compiled", "family", "equal", "general", "rebuilt", "unused", "import", "only_mathlib"),
         "lexicographer": ("label", "names", "version", "dangling", "convention")}
WHAT = {"not_compiled": "files that do not compile", "family": "families not consolidated", "equal": "statements that may be one",
        "general": "generalizations and special cases", "rebuilt": "reasoning one proof makes again, the reuse checked in Lean", "unused": "hypotheses a proof never uses",
        "import": "imports no term refers to", "only_mathlib": "statements Mathlib may have",
        "label": "commission or role labels",
        "names": "one thing under several names", "dangling": "comments naming what no declaration has", "version": "names that say old, new or a version",
        "convention": "departures from the naming conventions"}
INDEPENDENT = re.compile(r"\b(judge|juror|jury|blind(?:ly)?|independent(?:ly)?|first reading|sealed)\b", re.I)
NAMED = re.compile(r"(?:Cascade[\w./'!?₀-₉]*[\w'!?₀-₉]|[\w/]+\.lean)")
WITHHELD = "nothing is suggested to an independent reading"


def _file(commission, participant):
    if not re.fullmatch(r"[A-Za-z0-9-]{1,40}", commission) or not ROLE.match(participant or ""):
        raise C.GatewayError("opening leads are for an issued architect-N or lexicographer-N")
    return ROOT / f"{commission}--{participant}.json"


def _read(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def _write(path, doc):
    ROOT.mkdir(parents=True, exist_ok=True)
    C.atomic_json(path, doc)


def check_scope(scope):
    if scope is not None and (not isinstance(scope, list) or len(scope) > 50
                              or any(not isinstance(s, str) or not re.fullmatch(r"\S{1,300}", s) for s in scope)):
        raise C.GatewayError("scope: up to 50 names of declarations, namespaces, modules, files or developments, or leave it out")


def assign(commission, participant, purpose, scope, independent):
    """Remember what a participant was issued for. Issuing the same participant again (a retry) changes nothing."""
    if not ROLE.match(participant or ""):
        return
    f = _file(commission, participant)
    if f.exists():
        return
    if independent is None:
        independent = bool(INDEPENDENT.search(purpose or ""))
    _write(f, {"scope": scope or sorted(set(NAMED.findall(purpose or "")))[:50], "named": bool(scope),
               "independent": bool(independent), "first": True, "told": []})


def _touches(scope):
    """(a test of one row's names and files, the entries that match nothing in the corpus)."""
    f, _ = F.load()
    names, prefixes, unknown = set(), [], []
    rows = f.rows if f else {}
    files = {r["file"] for r in rows.values()}
    for s in scope:
        s = s.strip().rstrip("./")
        r = rows.get(s)
        path = s if "/" in s else s.replace(".", "/")
        path = path if path.startswith("CascadeMemory/") else "CascadeMemory/" + path.removeprefix("Cascade/")
        stem = path.removesuffix(".lean")
        if r:
            names.add(s)
        elif any(x == stem + ".lean" or x.startswith(stem + "/") for x in files):
            prefixes.append((stem + ".lean", stem + "/"))
        elif any(n.startswith(s + ".") for n in rows):
            names.update(n for n in rows if n.startswith(s + "."))
        else:
            unknown.append(s)
    return (lambda ns, fs: any(n in names for n in ns) or any(x == a or x.startswith(b) for x in fs for a, b in prefixes)), unknown


def _rows(role):
    d, _ = ED.served()
    doc = ED._read(d / "leads" / "leads.json") if d else None
    if doc is None:
        raise C.GatewayError("no opening leads are served: " + (ED.stamp().get("why") or "the served edition predates them"))
    out = [(r["kind"], r["score"], r["key"], r["text"], r["names"], r["files"]) for r in doc["leads"] if r["kind"] in ORDER[role]]
    run, f = CA.latest_run(), F.load()[0]
    for c in (run or {}).get("candidates", ()):
        kind = SWEEP[role].get(c["kind"])
        names = [m["name"] for m in c["members"]]
        if kind == "rebuilt" and (c["detail"].get("trial") or {}).get("result") != "kernel":
            continue
        if not kind or kind == "names" and len({n.rsplit(".", 1)[-1] for n in names}) < 2:
            continue
        files = sorted({r["file"] for n in names if f and (r := f.get(n))})
        out.append((kind, c["score"], c["fingerprint"], f"{c['kind'].replace('_', ' ')}: " + ", ".join(names[:4])
                    + (f" and {len(names) - 4} more" if len(names) > 4 else ""), names, files))
    return out


def give(commission, participant, scope=None, kind=None, offset=0):
    """What this participant has not been given for the scope; with `kind`, every lead of that kind, told or not."""
    role = (ROLE.match(participant or "") or [None, None])[1]
    f = _file(commission, participant)
    had = _read(f)
    if had is None:
        raise C.GatewayError(f"{participant} was not issued in {commission} since opening leads exist; issue one with participant_issue")
    if had["independent"]:
        return {"withheld": WITHHELD}
    if kind is not None and kind not in ORDER[role]:
        raise C.GatewayError(f"kind: one of {', '.join(ORDER[role])}")
    scope = had["scope"] if scope is None else scope
    test, unknown = _touches(scope) if scope else (None, [])
    if unknown and not had["named"] and scope == had["scope"]:        # words of the purpose that name nothing here
        scope, unknown = [s for s in scope if s not in unknown], []
        test = _touches(scope)[0] if scope else None
    rows = [r for r in _rows(role) if test is None or test(r[4], r[5])]
    rows.sort(key=lambda r: (ORDER[role].index(r[0]), -r[1], r[3]))
    told = set(had["told"])
    new = rows if kind else [r for r in rows if r[2] not in told]
    counts = {}
    for r in new:
        counts[r[0]] = counts.get(r[0], 0) + 1
    out = {"role": role, "scope": scope or "the whole corpus", **({"not_in_the_corpus": unknown} if unknown else {})}
    if kind:
        page = [r for r in new if r[0] == kind]
        out[kind] = [r[3] for r in page[offset:offset + PAGE]]
        if offset + PAGE < len(page):
            out["next_offset"] = offset + PAGE
    elif not new:
        out["unchanged"] = "nothing new or changed since what you were given" if rows else "no leads touch this scope"
    else:
        shown, taken = [], {}
        for limit in (PER_KIND, SHOWN):                     # a couple of each kind first, then the best of what is left
            for r in new:
                if len(shown) < SHOWN and r not in shown and taken.get(r[0], 0) < limit:
                    shown.append(r)
                    taken[r[0]] = taken.get(r[0], 0) + 1
        shown.sort(key=new.index)
        out["leads"] = [r[3] for r in shown]
        out["found"] = {k: f"{n} {WHAT[k]}" for k, n in sorted(counts.items(), key=lambda x: ORDER[role].index(x[0]))}
        out["more"] = 'opening_leads(kind="…") lists one kind in full; inspect_definition, existing and sweep_candidates show what is behind one'
        out["note"] = "Generated, not judged: take up, reorder or set aside as the question needs. Nothing is owed on them."
    if not kind:
        _write(f, {**had, "first": False, "told": (had["told"] + [r[2] for r in new])[-KEPT:]})
    return {**out, "from": ED.stamp()}


def with_first_call(commission, participant):
    """The leads to put beside the answer of a participant's first call, or None. Never fails the call."""
    if not isinstance(participant, str) or not ROLE.match(participant) or not isinstance(commission, str):
        return None
    try:
        from . import research as R
        commission = R.canonical(commission)
        had = _read(_file(commission, participant))
        if not had or not had["first"] or had["independent"]:
            return None
        return give(commission, participant)
    except C.GatewayError:
        return None
    except Exception as e:  # noqa: BLE001 — a lead is a courtesy; the call it rides on is not
        print(f"opening leads failed: {type(e).__name__}: {e}", flush=True)
        return None
