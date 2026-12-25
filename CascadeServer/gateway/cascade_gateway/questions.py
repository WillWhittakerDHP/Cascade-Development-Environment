"""Residual questions: what a comparison could not settle, kept until somebody settles it.

The comparison engine is the only producer (`assess.questions`).  A question is the declarations and the digest of its
evidence, so the same question on unchanged evidence is one question however often it is raised.  It is kept here with
where it came from, whose expertise it asks for, who was sent, and what they said:

    open         nobody has been sent, or whoever was sent handed it on to another specialist
    dispatched   a participant was issued for it (`participant_issue` with the key in its purpose)
    answered     its return says what it found; `disposition` is the specialist's own label, `open` unless it says
                 `settled` or `inapplicable`.  Nobody is sent again on the same evidence
    superseded   a later comparison raised the matter on other evidence

A question confers nothing.  It names an expertise, never a permission, and nobody owes it an answer: one that is
never dispatched stays visible.  Questions from a commission's own work are shown to that commission; those of main,
an edition or a toolchain belong to no commission and are shown to engineering ones.
"""
from __future__ import annotations

import asyncio
import json
import re
import threading
import time

from . import core as C, edition as ED, facts as F

ROOT = C.STATE / "questions"
KEY = re.compile(r"\bQ-([0-9a-f]{16})\b")
SPECIALISTS = ("lexicographer", "formalizer", "critic", "architect", "migration-assistant")
RESPONSES = ("deterministic remedy", "judgment-dependent", "premise disputed", "question reframed")
DISPOSITIONS = ("open", "settled", "inapplicable")
LOST = 24 * 3600                    # a participant issued this long ago with no answer was not dispatched, or was lost
SHOWN = 5
ANSWER = ("Before you finish, settled or not, call question_answer with key={key}, a response ("
          + ", ".join(RESPONSES) + "), a disposition (" + ", ".join(DISPOSITIONS) + "; open when it is not settled) and, when the question is not yours, "
          "`refer`: another specialist. The mathematics goes in the corpus; what you found goes in your final message.")
SAID = ("commission", "participant", "at", "response", "disposition", "handed_from")
_LOCK = threading.RLock()


def _read(path, default=None):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


def _save(q):
    C.atomic_json(ROOT / f"{q['key']}.json", q)


def _question(key):
    q = _read(ROOT / f"{key}.json") if KEY.fullmatch(key or "") else None
    return q and {**q, "answers": [{k: a[k] for k in SAID if a.get(k)} for a in q["answers"]]}


def _all():
    return [q for p in sorted(ROOT.glob("Q-*.json")) if (q := _question(p.stem))]


def specialist(asks):
    return asks.strip().lower().replace(" ", "-")


def raise_(doc, application, commission=None, at=None):
    """Keep what one assessment found: its counts once, and its questions by key.  Returns the keys."""
    with _LOCK:
        ROOT.mkdir(parents=True, exist_ok=True)
        at = at or C.now()
        inputs = doc.get("inputs") or {}
        ends = {s: {k: (inputs.get(s) or {}).get(k) for k in ("revision", "release", "facts_digest", "lean", "foundation")
                    if (inputs.get(s) or {}).get(k)} for s in ("a", "b")}
        record = {"key": doc.get("key"), "application": application, "commission": commission, "at": at, "between": ends,
                  "ran": (doc.get("execution") or {}).get("status"), "classes": doc.get("classes"),
                  "additions": doc.get("additions"), "unresolved": (doc.get("coverage") or {}).get("unresolved"),
                  "version": doc.get("version"), "refused": len(doc.get("refused") or ()),
                  "questions": ["Q-" + q["key"] for q in doc.get("questions") or ()]}
        had = {json.loads(x)["key"] for x in _lines()}
        if record["key"] not in had:
            with open(ROOT / "comparisons.jsonl", "a", encoding="utf-8") as f:
                f.write(json.dumps(record, ensure_ascii=False) + "\n")
        kept = _all()
        for q in doc.get("questions") or ():
            key = "Q-" + q["key"]
            old = next((x for x in kept if x["key"] == key), None)
            if old:
                if record["key"] not in old["raised_by"]:
                    old["raised_by"].append(record["key"])
                    _save(old)
                continue
            new = {"key": key, "state": "open", "asks": specialist(q["asks"]), "kind": q["kind"], "what": q["what"],
                   "declarations": q["declarations"], "count": q["count"], "modules": q["modules"], "evidence": q["evidence"],
                   "successors": q.get("successors") or [], "application": application, "commission": commission,
                   "between": ends, "raised_at": at, "raised_by": [record["key"]], "sent": [], "answers": []}
            for x in kept:
                if x["state"] != "superseded" and x.get("disposition") not in ("settled", "inapplicable") \
                        and (x["application"], x["commission"], x["kind"]) == (application, commission, q["kind"]) \
                        and set(x["declarations"]) & set(q["declarations"]):
                    x.update(state="superseded", superseded_by=key)
                    _save(x)
            _save(new)
        return record["questions"]


def _lines():
    try:
        return [x for x in (ROOT / "comparisons.jsonl").read_text(encoding="utf-8").splitlines() if x.strip()]
    except OSError:
        return []


def absorb():
    """The questions of the served edition's comparisons, taken in once per edition."""
    if ED.PIN.get():
        return
    d, doc = ED.served()
    if d is None:
        return
    with _LOCK:
        seen = _read(ROOT / "absorbed.json", [])
        if d.name in seen:
            return
        for name, application in (("since", "integration"), ("edition", "edition")):
            if got := _read(d / "comparison" / f"{name}.json"):
                raise_(got, application, at=doc.get("built_at"))
        ROOT.mkdir(parents=True, exist_ok=True)
        C.atomic_json(ROOT / "absorbed.json", [*seen, d.name][-200:])


def _age(t):
    return time.time() - t


def awaiting(q):
    """Whether somebody could be sent: nobody was on this evidence, or whoever was never came back."""
    return q["state"] == "open" or q["state"] == "dispatched" and _age(q["sent"][-1]["time"]) > LOST


def _stands(q, corpus):
    """What became of a declaration is no question while it is in the served corpus and is its own successor."""
    detail = q["evidence"].get("detail") or {}
    own = {x.get("name") for x in (*(detail.get("candidates") or ()), detail.get("proposed")) if isinstance(x, dict)}
    return q["kind"] == "migration_evidence_missing" and q["count"] == len(q["declarations"]) \
        and all(n in own and corpus.get(n) for n in q["declarations"])


def _unsettled(q):
    return q["state"] != "superseded" and q.get("disposition") not in ("settled", "inapplicable")


def _mine(q, commission):
    return q["commission"] == commission or q["commission"] is None and str(commission or "").startswith("CE-")


def _line(q):
    n = q["count"]
    of = ", ".join(q["declarations"][:2]) + (f" and {n - 2} more" if n > 2 else "")
    where = "" if awaiting(q) else f" ({q['sent'][-1]['participant']} of {q['sent'][-1]['commission']} was sent)" if q["state"] == "dispatched" \
        else f" (answered, still open: {q['answers'][-1].get('response') or 'no label'})"
    return f"{q['key']} · {q['asks']} · {q['what'].rstrip('.')}: {of}{where}"


def _rows(commission):
    """The unsettled questions of a commission's view, those awaiting a specialist first."""
    if not commission or commission.startswith(("CT-", "C0")):       # an isolated trial is told of nothing outside it
        rows = [q for q in _all() if commission and q["commission"] == commission and _unsettled(q)]
    else:
        absorb()
        rows = [q for q in _all() if _mine(q, commission) and _unsettled(q)]
    corpus = F.load()[0] if rows else None
    return sorted((q for q in rows if not (corpus and _stands(q, corpus))), key=lambda q: (not awaiting(q), q["raised_at"]))


def listed(commission):
    rows = _rows(commission)
    return {"unsettled": len(rows), "questions": [_line(q) for q in rows]}


def outstanding(commission):
    """What is unsettled in this commission's view, compactly; None when nothing is."""
    rows = _rows(commission)
    if not rows:
        return None
    wait = [q for q in rows if awaiting(q)]
    out = {"unsettled": len(rows), "awaiting_a_specialist": len(wait), "questions": [_line(q) for q in rows[:SHOWN]]}
    if len(rows) > SHOWN:
        out["more"] = f"{len(rows) - SHOWN} more: residual_questions lists them"
    if wait:
        out["next"] = (f'residual_questions(commission="{commission}", participant_id="lead", key="{wait[0]["key"]}") gives one '
                       "with its evidence and how to send the specialist it asks for")
    return out


def packet(key, commission):
    q = _question(key)
    if q is None or not _mine(q, commission):
        raise C.NotFound(f"no question {key} in this commission's view")
    f = F.load()[0]
    ends = []
    for n in dict.fromkeys([*q["declarations"], *q["successors"]]):
        d = f.get(n) if f else None
        ends.append({"name": n, **({"now": d["sig"][:400], "file": f"{d['file']}:{d['line']}"} if d else {"now": "not in the served corpus"})})
    out = {**{k: q[k] for k in ("key", "state", "asks", "kind", "what", "count", "modules", "evidence", "application", "between",
                               "raised_at", "sent", "answers")}, "declarations": ends}
    if awaiting(q):
        out["dispatch"] = {"issue": {"commission": commission, "role": q["asks"], "purpose": q["key"], "issuer_participant": "lead"},
                           "then": f"dispatch cascade-{q['asks']} with that participant_id, this commission and this packet. "
                                   "It has this commission's authority and no more: an engineering operation it finds "
                                   "warranted is named in its final message, for an engineering session.",
                           "tell_it": ANSWER.format(key=q["key"])}
    else:
        out["dispatch"] = "none: this was sent or answered on this evidence, and is not asked again until the evidence changes"
    return out


def issuing(commission, role, purpose):
    """The question a participant is about to be issued for, or None; refuses the wrong specialist and a repeat."""
    m = KEY.search(purpose or "")
    if not m:
        return None
    q = _question(m.group(0))
    if q is None or not _mine(q, commission):
        raise C.NotFound(f"no question {m.group(0)} in this commission's view")
    if role != q["asks"]:
        raise C.GatewayError(f"{q['key']} asks for the {q['asks']}, not the {role}")
    if not awaiting(q):
        raise C.GatewayError(f"{q['key']} was " + ("superseded by " + q["superseded_by"] if q["state"] == "superseded" else
                             f"already sent to {q['sent'][-1]['participant']} of {q['sent'][-1]['commission']} on this evidence"))
    return q["key"]


def issued(key, commission, participant):
    with _LOCK:
        q = _question(key)
        if not any((s["commission"], s["participant"]) == (commission, participant) for s in q["sent"]):
            q["sent"].append({"commission": commission, "participant": participant, "at": C.now(), "time": time.time()})
        q["state"] = "dispatched"
        _save(q)


def answer(commission, participant, key, response, disposition, refer=None):
    """What a participant sent for a question says of it: labels from fixed lists, and nothing else is kept."""
    for name, value, among in (("response", response, RESPONSES), ("disposition", disposition, DISPOSITIONS),
                               *([("refer", refer, SPECIALISTS)] if refer else [])):
        if value not in among:
            raise C.GatewayError(f"{name}: one of {', '.join(among)}")
    with _LOCK:
        q = _question(key)
        if q is None or not any((s["commission"], s["participant"]) == (commission, participant) for s in q["sent"]):
            raise C.GatewayError(f"{participant} of {commission} was not issued for a question {str(key)[:40]}")
        said = {"response": response, "disposition": disposition}
        mine = {"commission": commission, "participant": participant}
        if any(a.items() >= {**mine, **said}.items() for a in q["answers"]):
            return {"question": key, "state": q["state"], "recorded": said, "replayed": True}
        q["answers"].append({**mine, "at": C.now(), **said})
        asked = {q["asks"], *(a.get("handed_from") for a in q["answers"])}
        if refer and refer not in asked and disposition == "open":
            q["answers"][-1]["handed_from"] = q["asks"]          # handed on, once to each: it never goes back
            q.update(asks=refer, state="open")
        elif q["state"] != "superseded":
            q.update(state="answered", disposition=disposition)
        _save(q)
        return {"question": key, "state": q["state"], "recorded": said,
                **({"asks": q["asks"]} if q["state"] == "open" else {"disposition": q.get("disposition")})}


def last_edition():
    """The served corpus against the last adopted edition, compactly; None when no comparison was made of it."""
    d, doc = ED.served()
    got = _read(d / "comparison/edition.json") if d else None
    if not got:
        return None
    cov, version = got.get("coverage") or {}, got.get("version") or {}
    return {"edition": got.get("edition"), "revision": got.get("revision"), "current": ED.stamp().get("current"),
            "ran": (got.get("execution") or {}).get("status"), "classes": got.get("classes"), "additions": got.get("additions"),
            "unresolved": cov.get("unresolved"), "coverage": {k: cov.get(k) for k in ("declarations_a", "classified", "exclusions")},
            "migration": {k: (got.get("sigma") or {}).get(k) for k in ("entries", "reused", "removals")},
            "version": version, "questions": ["Q-" + q["key"] for q in got.get("questions") or ()], "reads": got.get("reads"),
            "note": "What the corpus has done to the last edition's mathematics so far. A number is given only when nothing "
                    "is unresolved; otherwise it is a lower bound. It proposes no edition."}


def report(commission=None):
    """What was settled mechanically and what needed a model.  Counts by question, never scores."""
    absorb()
    comparisons, qs = [json.loads(x) for x in _lines()], _all()
    if not str(commission or "CE-").startswith("CE-"):
        comparisons = [c for c in comparisons if c["commission"] == commission]
        qs = [q for q in qs if q["commission"] == commission]
    by = {}
    for c in comparisons:
        r = by.setdefault(c["application"], {"comparisons": 0, "did_not_run": 0, "settled_mechanically": 0, "unresolved": 0})
        r["comparisons"] += 1
        r["did_not_run"] += c["ran"] != "completed"
        r["settled_mechanically"] += sum((c.get("classes") or {}).values())
        r["unresolved"] += c.get("unresolved") or 0
    answers = [(q, a) for q in qs for a in q["answers"]]
    lead = lambda *rs: [f"{q['key']} · {a['response']}" for q, a in answers if a.get("response") in rs]  # noqa: E731
    count = lambda xs: {k: xs.count(k) for k in sorted(set(xs))}  # noqa: E731
    return {**({"since_the_last_edition": e} if (e := last_edition()) else {}), "by_application": by,
            "questions": {"all": len(qs), "sent": sum(bool(q["sent"]) for q in qs), "answered": sum(bool(q["answers"]) for q in qs),
                          "waiting": sum(awaiting(q) for q in qs),
                          "disposition": count(["superseded" if q["state"] == "superseded" else q.get("disposition") or "open" for q in qs]),
                          "kind": count([q["kind"] for q in qs]),
                          "response": count([a.get("response") or "unknown" for _, a in answers])},
            "each": [{"key": q["key"], "kind": q["kind"], "asks": q["asks"], "state": q["state"],
                      "response": (q["answers"] or [{}])[-1].get("response") or ("unknown" if q["answers"] else None),
                      "disposition": q.get("disposition") or "open"} for q in qs][-100:],
            "judgments": lead("judgment-dependent"), "disputes_and_reframings": lead("premise disputed", "question reframed"),
            "note": "Counts are of questions, not of effort, and none is a score."}


async def beside(commission):
    return await asyncio.to_thread(beside_now, commission)


def beside_now(commission):
    """`outstanding`, for an answer it rides on: it never fails that answer."""
    try:
        return outstanding(commission)
    except Exception as e:  # noqa: BLE001
        return {"not_known": f"{type(e).__name__}: {e}"[:200]}
