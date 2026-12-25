"""Applications of the mathematics to cases (CascadeLab 1.20.0).

The bank refers to the Lean and never the reverse. An application says which declarations were used on an existing
case, which premises each one requires, what in the case or elsewhere supplies each premise, and what is still open.
`relation` is `application`, or `built-from` where a construction or witness was made from the case.

  record(…)    one application; the text is kept in the protected store, the ledger keeps identities and digests
  read(…)      the applications of a declaration, or on a case, that this reader may see
  cited(…)     what one application cites, for a reviewer who has read it

A `conclusion` states its `scope` and may name the draws it rests on (`evidence`, 1.21.0). The bank keeps what was
said and never says that it is established: for each draw it reports whether the draw holds the applied case's own
family, and whoever serves the application computes its standing from the ledger and the reviews.

Recording is exposure: from then on the case's family is no independent evidence for those declarations, in any
commission and under any later name (`workflow.authored_for`). Reading is exposure as a `bank_find` reading is.
What is held in an open draw, reserved or retired is withheld by the shelf's own rule, and a family a reader drew
under a seal still unopened is withheld from that reader.
"""
import json
import re
from pathlib import Path

from . import claims as C, shelf as SH, workflow as W

RELATIONS = ("application", "built-from")
WITHHELD = ("Applications on cases in an open draw, reserved or retired, and on cases you are examining blind, are "
            "withheld. This answer does not say whether there are any.")


def _text(k, v, n, required=True):
    if v is None and not required:
        return None
    if not isinstance(v, str) or not v.strip() or len(v) > n:
        raise SystemExit(f"{k}: text of 1-{n} characters")
    return v


def _draws(s, ids, family):
    """For each named draw, whether it holds the applied case's family, split families included. A name that is no
    draw here is given back as it came: whether it is a completed draw is read from the ledger, not from here."""
    kin = W.split_descendants(s, {family})
    return [{"request_id": x, "holds_applied_family": bool(kin & s["draws"].get(x, {}).get("families", set()))}
            for x in ids or []]


def _visible(wd, L, s, participant_id, commission):
    """Applications this reader may see: not on a case held in an open draw, reserved, retired or examined blind, and
    not corrected by a later one."""
    fams, d = SH.eligible_families(wd, L)
    fams -= _blind(s, participant_id, commission)
    use = {c["id"] for c in d["cases"] if c.get("use", "research") == "research" and c.get("family") in fams}
    replaced = {e["replaces"] for _, e in s["applications"] if e.get("replaces")}
    return [e for _, e in s["applications"] if e["case_id"] in use and e["application_id"] not in replaced]


def _blind(s, participant_id, commission):
    """Families this participant drew under a seal that is still unopened."""
    out = set()
    for batch, d in s["draws"].items():
        e = s["selections"][batch]
        if d.get("seal_id") and not s["unseals"].get(d["seal_id"]) and d["commission"] == commission \
                and e.get("participant_id") == participant_id:
            out |= d["families"]
    return out


def _known(s, participant_id, commission):
    """Families this participant has read under this commission: opened, found, or drawn."""
    out = set(s["scoped"].get((participant_id, commission), set()))
    for batch, d in s["draws"].items():
        if batch in s["openings"] and d["commission"] == commission \
                and s["selections"][batch].get("participant_id") == participant_id:
            out |= d["selected"]
    return out


def record(wd, case_id, declarations, participant_id, commission, relation="application", outstanding=None,
           conclusion=None, replaces=None, digests=None, request_id=None, scope=None, evidence=None):
    """`declarations`: [{"declaration": "Name@digest", "premises": [{"premise": …, "evidence": …}]}], the first being
    the claim the application is about. A premise without `evidence` is outstanding. `digests`: per reference, the
    statement, definition-closure and gloss digests read now, against which `read` reports what has changed."""
    if relation not in RELATIONS:
        raise SystemExit(f"relation: one of {list(RELATIONS)}")
    if not isinstance(declarations, list) or not 1 <= len(declarations) <= 20:
        raise SystemExit("declarations: 1-20 of {\"declaration\": …, \"premises\": […]}")
    decls = []
    for d in declarations:
        if not isinstance(d, dict) or set(d) - {"declaration", "premises"} or C.parse(d.get("declaration")) is None:
            raise SystemExit("declarations: each is {\"declaration\": \"Name@statement digest\", \"premises\": […]}")
        prem = d.get("premises") or []
        if not isinstance(prem, list) or len(prem) > 40:
            raise SystemExit("premises: up to 40 of {\"premise\": …, \"evidence\": …}")
        rows = []
        for p in prem:
            if not isinstance(p, dict) or set(p) - {"premise", "evidence"}:
                raise SystemExit("premises: each is {\"premise\": …, \"evidence\": … (omit it if outstanding)}")
            ev = _text("evidence", p.get("evidence"), 2000, False)
            rows.append({"premise": _text("premise", p.get("premise"), 1000), **({"evidence": ev} if ev else {}),
                         "status": "supplied" if ev else "outstanding"})
        decls.append({"declaration": d["declaration"], "premises": rows})
    if len({d["declaration"] for d in decls}) != len(decls):
        raise SystemExit("declarations: name each once")
    if outstanding is not None and not isinstance(outstanding, list):
        raise SystemExit("outstanding: a list of conditions still open")
    if conclusion is None and (scope is not None or evidence is not None):
        raise SystemExit("scope, evidence: these belong to a conclusion; give it, or leave them out")
    if conclusion is not None and scope is None:
        raise SystemExit("scope: a conclusion states the scope it is claimed at")
    if evidence is not None and not (isinstance(evidence, list) and len(evidence) <= 20 and all(
            isinstance(x, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9._-]{5,63}", x) for x in evidence)):
        raise SystemExit("evidence: up to 20 request ids of draws")
    evidence = list(dict.fromkeys(evidence or []))
    body = {"case_id": case_id, "relation": relation, "declarations": decls,
            "outstanding": [_text("outstanding", x, 1000) for x in outstanding or []],
            **({"conclusion": _text("conclusion", conclusion, 4000), "scope": _text("scope", scope, 2000),
                "evidence": evidence} if conclusion is not None else {}),
            "commission": commission, "participant_id": participant_id}
    refs = [d["declaration"] for d in decls]
    aid = "app-" + W.sha_bytes(("application:" + (request_id or json.dumps(body, sort_keys=True))).encode())[:16]
    with W._session(wd) as (wd, L):
        s = W.state(L)
        cases = {c["id"]: c for c in json.loads(W._coll(wd).read_text())["cases"]}
        c = cases.get(case_id)
        if c is None:
            raise SystemExit(f"no case {case_id}")
        mine = {e["application_id"]: e for _, e in s["applications"]}
        if aid in mine:
            return {"application_id": aid, "seq": mine[aid]["seq"], "replayed": True,
                    **({"evidence": _draws(s, evidence, c["family"])} if conclusion is not None else {})}
        if c["family"] not in _known(s, participant_id, commission):
            raise SystemExit(f"case_id: {participant_id} has not read {case_id} under {commission}; open it first")
        if any(c["family"] in d["families"] and not d["closed"] for d in s["draws"].values()) \
                or c["family"] in _blind(s, participant_id, commission):
            raise SystemExit("case_id: this case is in a draw still open or under a seal still unopened; register the "
                             "answers, unseal and close it before recording an application")
        if replaces is not None:
            if replaces not in mine or mine[replaces]["case_id"] != case_id:
                raise SystemExit("replaces: an earlier application on this case")
            body["replaces"] = replaces
        body.update(application_id=aid, at=W.now(), digests={r: digests[r] for r in refs if (digests or {}).get(r)})
        raw = json.dumps(body, ensure_ascii=False, indent=1).encode()
        rel = Path("applications") / f"{aid}.json"
        (wd / "applications").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "application", application_id=aid, case_id=case_id, family=c["family"],
                      claim_record=refs[0], declarations=refs, relation=relation, participant_id=participant_id,
                      commission=commission, **({"replaces": replaces} if replaces else {}), stored=str(rel),
                      stored_sha256=W.sha_bytes(raw))
    return {"application_id": aid, "seq": e["seq"], "family": c["family"],
            "supplied": sum(p["status"] == "supplied" for d in decls for p in d["premises"]),
            "outstanding": sum(p["status"] == "outstanding" for d in decls for p in d["premises"])
            + len(body["outstanding"]),
            **({"evidence": _draws(s, evidence, c["family"])} if conclusion is not None else {}),
            "excluded_from": "evaluation draws for any of these declarations, in every commission and under any later "
                             "name: a case used with a result is not independent evidence for it"}


def _stored(wd, e):
    raw = (wd / e["stored"]).read_bytes()
    if W.sha_bytes(raw) != e["stored_sha256"]:
        raise SystemExit(f"application {e['application_id']}: the stored record does not match the ledger")
    return json.loads(raw)


def cites(wd):
    """Every citation the applications make, [{"declaration", "closure"}]: the reference and the closure digest it was
    cited at, None where none was recorded."""
    with W._session(wd) as (wd, L):
        out = {(r, (then.get(r) or {}).get("closure")) for _, e in W.state(L)["applications"]
               for then in [_stored(wd, e).get("digests") or {}] for r in e["declarations"]}
    return [{"declaration": r, "closure": c} for r, c in sorted(out, key=lambda x: (x[0], x[1] or ""))]


def standing(ref, then):
    """What a cited declaration is now, and whether what was assessed is what now stands."""
    r = C.now(ref, (then or {}).get("closure"))
    new = ((r.get("now") or {}).get("digests") or {}) if r["status"] == "identity" else {}
    names = {"statement": "its statement", "closure": "a definition it rests on", "gloss": "its gloss"}
    if not new:
        verdict = "unsettled: this declaration cannot be identified with a present one, so nothing assessed carries over"
    else:
        old = dict(then or {}, statement=C.parse(ref)["digests"][0])
        if old.get("closure") and old["closure"] == new.get("closure"):
            del old["statement"]           # it differs only by what the constants it names are called
        moved = [w for k, w in names.items() if (k in old) and old.get(k) != new.get(k)]
        verdict = (f"changed since: {', '.join(moved)}; the assessment stands only for what it examined" if moved
                   else "current")
    return {"now": r, "standing": verdict}


def read(wd, commission, participant_id, purpose=None, declaration=None, case_id=None, count_only=False, limit=10):
    """Applications of `declaration` (a `Name@digest` reference) or on `case_id`, newest first. `count_only` gives the
    number this reader could see and shows nothing."""
    if (declaration is None) == (case_id is None):
        raise SystemExit("name one of declaration and case_id")
    if declaration is not None and C.parse(declaration) is None:
        raise SystemExit("declaration: Name@statement digest")
    if not isinstance(limit, int) or not 1 <= limit <= SH.MAX_RESULTS:
        raise SystemExit(f"limit: an integer 1-{SH.MAX_RESULTS}")
    if not count_only:
        for k, v, n in (("commission", commission, 80), ("participant_id", participant_id, 80), ("purpose", purpose, 300)):
            _text(k, v, n)
    with W._session(wd) as (wd, L):
        s = W.state(L)
        hits = [e for e in _visible(wd, L, s, participant_id, commission)
                if (e["case_id"] == case_id if case_id else any(C.may_be_same(declaration, r) for r in e["declarations"]))]
        if count_only:
            return {"applications": len(hits), "withheld": WITHHELD}
        shown = []
        for e in list(reversed(hits))[:limit]:
            a = _stored(wd, e)
            then = a.pop("digests", {})
            for x in a["declarations"]:
                x.update(standing(x["declaration"], then.get(x["declaration"])))
            if a.get("conclusion"):
                a["evidence"] = _draws(s, a.get("evidence"), e["family"])
            shown.append(dict(a, family=e["family"]))
        view = {"declaration": declaration, "case_id": case_id, "applications": shown}
        raw = json.dumps(view, ensure_ascii=False, indent=1).encode()
        rel = Path("opened") / f"applications-{W.sha_bytes(raw)[:12]}-{len(L['events'])}.json"
        (wd / "opened").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "find", mode="applications", commission=commission,
                      participant_id=participant_id, purpose=purpose, about=declaration or case_id,
                      results=[{"case_id": a["case_id"], "family": a["family"]} for a in shown],
                      shown_file=str(rel), shown_sha256=W.sha_bytes(raw), exclusion=W.SCOPED)
    return dict(view, seq=e["seq"], more=max(0, len(hits) - len(shown)), withheld=WITHHELD,
                excluded_from=f"evaluation draws by {participant_id} under {commission}: every family listed here")


def cited(wd, application_id, commission, participant_id):
    """The declarations one application cites, and what each is now, for a reviewer who has read it under this
    commission. One that is withheld, unread, replaced or absent is refused in the same words."""
    with W._session(wd) as (wd, L):
        s = W.state(L)
        known = _known(s, participant_id, commission)
        e = next((e for e in _visible(wd, L, s, participant_id, commission)
                  if e["application_id"] == application_id and e["family"] in known), None)
        then = _stored(wd, e).get("digests") or {} if e else {}
    if e is None:
        raise SystemExit(f"application: {participant_id} has read no present application of that id under {commission} "
                         "(bank_applications shows them; one that was replaced is reviewed under its later id)")
    return {"application_id": application_id, "declarations": [
        {"declaration": r, "now": C.now(r, (then.get(r) or {}).get("closure"))} for r in e["declarations"]]}
