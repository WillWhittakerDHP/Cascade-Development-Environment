"""The reference shelf (CascadeLab 1.2.0; casebooks 1.13.0): cases to think with, found by topic or read at random
from a casebook.

`find(topic, commission, participant_id, purpose)` searches only families eligible for reference and returns case
IDs with one-line descriptions; the search and exactly what it showed are recorded. Viewing goes through
`living.open_case` as before.

Eligibility (Owner decisions, 2026-12-03):
  * no holdouts: a family with any case in a draw that is not yet closed (an evaluation draw still being read is
    the holdout; any other unclosed draw is a reservation) is not on the shelf;
  * nothing reserved: families the ledger records as reserved (history evidence, reconciled branches) are not on it;
  * D3: not treated specially (the Owner set the D3 designation aside for the shelf);
  * the case is a current research case (not retired, not superseded by a correction).

Looking is exposure. Each result line shows part of the case, so every family returned is excluded from evaluation
draws by this participant under this commission, exactly as an opening is, and nowhere else.

No result, description, score or count says anything about families outside the eligible set: descriptions come
from the returned case alone, and nothing is reported about what was not returned.
"""
import json
import re
from pathlib import Path

from . import workflow as W

WORD = re.compile(r"[^\W_]{3,}", re.UNICODE)
STOP = {"the", "and", "for", "with", "that", "this", "from", "are", "was", "were", "has", "have", "not", "but",
        "its", "into", "about", "what", "which", "when", "where", "who", "how", "case", "cases"}
LABELS = ("domains", "scale", "complexity", "difficulty", "source_channel")
MAX_RESULTS = 25


def terms(topic):
    return sorted({w.lower() for w in WORD.findall(topic or "")} - STOP)


def _text(c):
    parts = [c.get("original", "")]
    for k in ("title", "summary", *LABELS):
        v = c.get(k)
        parts += v if isinstance(v, list) else [v] if isinstance(v, str) else []
    return " ".join(p for p in parts if isinstance(p, str)).lower()


def describe(c, n=160):
    """One line from this case alone: its own title or summary if it has one, else its first sentence."""
    for k in ("title", "summary"):
        if isinstance(c.get(k), str) and c[k].strip():
            line = " ".join(c[k].split())
            break
    else:
        t = " ".join((c.get("original") or "").split())
        m = re.match(r"(.+?[.?!])(\s|$)", t)
        line = m.group(1) if m else t
    return line if len(line) <= n else line[: n - 1].rstrip() + "…"


def eligible_families(wd, L, coll=None):
    """Families on the shelf: not in any unclosed draw, not recorded as reserved.  1.16.0 (#327): a family split from
    a family in an unclosed draw is held with it."""
    s = W.state(L)
    d = coll or json.loads(W._coll(wd).read_text())
    held = W.split_descendants(s, {x["family"] for b in d.get("batches", []) if b.get("state") != "closed"
                                   for x in b.get("selected", [])})
    fams = {c.get("family") for c in d["cases"] if c.get("family")}
    return fams - held - s["reserved_families"], d


def _variants(d, family, old):
    return [c for c in d["cases"] if c.get("family") == family and c.get("use", "research") == "research"
            and c["id"] not in old]


def find(wd, topic, commission, participant_id, purpose, limit=10, casebook=None, read=False, nonce=None,
         survey=None, offset=0, remaining=False, variants=False):
    """Search the shelf by topic, read at random (1.13.0), or read a survey's positions (1.13.0).

    * `topic`: the cases whose text, labels or casebook notes contain the most topic words; ties are ordered by a hash
      of the asker and topic, so different investigators do not all see the same first cases.
    * no topic: a random selection of families (one current case each) from `casebook` or the whole bank: reading to
      think with, not an examination. `nonce` seeds it (the service passes the request id: a retry repeats it).
    * `survey`: the families at the survey's fixed positions offset.. (surveys.py), or with `remaining` the next
      uncovered ones that are available now. Positions never shift; held families are deferred, not shown.
    * `variants`: show every current variant of each family shown (always so in a survey); otherwise one
      representative, with the number of variants the family has.
    * `read`: return each case's text (a reading is recorded exactly as an opening is).

    Exposure is the same in every mode: each family shown is excluded from evaluation draws by this participant
    under this commission only."""
    for k, v, n in (("commission", commission, 80), ("participant_id", participant_id, 80), ("purpose", purpose, 300)):
        if not isinstance(v, str) or not v.strip() or len(v) > n:
            raise SystemExit(f"{k}: required, text of 1-{n} characters")
    if topic is not None and (not isinstance(topic, str) or len(topic) > 300):
        raise SystemExit("topic: text up to 300 characters")
    want = terms(topic) if topic else []
    if topic and not want:
        raise SystemExit("topic: needs at least one word of three or more letters (common words are ignored)")
    if survey is not None and (want or casebook is not None):
        raise SystemExit("survey: a survey reading takes no topic or casebook (the survey fixed its own scope)")
    if (offset or remaining) and survey is None:
        raise SystemExit("offset: pages a survey (bank_survey); for a random reading give no offset")
    if not isinstance(limit, int) or not 1 <= limit <= MAX_RESULTS:
        raise SystemExit(f"limit: an integer 1-{MAX_RESULTS}")
    from . import casebooks as CB, surveys as SV
    with W._session(wd) as (wd, L):
        fams, d = eligible_families(wd, L)
        old = {c["corrects"] for c in d["cases"] if c.get("corrects")}
        dsha = None
        extra = {}
        if survey is not None:
            picked, deferred, nxt, osha = SV.page(wd, L, survey, offset, limit, remaining)
            byid = {c["id"]: c for c in d["cases"]}
            groups = [[byid[i] for i in ids] for _, ids, _ in picked]
            positions = [pos for _, _, pos in picked]
            variants = True
            extra = {"survey": survey, "offset": offset, "remaining": bool(remaining), "positions": positions,
                     "deferred_positions": deferred, "next_offset": nxt, "survey_order_sha256": osha}
            mode = "survey"
        else:
            if casebook is not None:
                book, dsha = CB.members(wd, casebook, L)
                fams = fams & book
            pool = [c for c in d["cases"] if c.get("family") in fams and c.get("use", "research") == "research"
                    and c["id"] not in old]
            key = W.canon([commission, participant_id, topic or "", casebook or "", nonce or ""]).decode()
            if want:
                notes0 = CB.membership(wd, {c["family"] for c in pool}, L)
                hits = []
                for c in pool:
                    txt = _text(c) + " " + " ".join(m.get("note", "") for m in notes0.get(c["family"], [])).lower()
                    score = sum(1 for t in want if t in txt)
                    if score:
                        hits.append((-score, W.sha_bytes((key + c["id"]).encode()), c))
                hits.sort(key=lambda h: (h[0], h[1]))
                reps = [(sc, c) for sc, _, c in hits[:limit]]
                mode = "search"
            else:
                nonce = nonce or W.now()
                key = W.canon([commission, participant_id, casebook, nonce]).decode()
                one = {}
                for c in sorted(pool, key=lambda c: W.sha_bytes((key + c["id"]).encode())):
                    one.setdefault(c["family"], c)
                reps = [(0, c) for c in sorted(one.values(),
                                                key=lambda c: W.sha_bytes((key + c["family"]).encode()))][:limit]
                mode = "random"
                extra = {"nonce": nonce}
            groups = [_variants(d, c["family"], old) if variants else [c] for _, c in reps]
            scores = {c["family"]: -sc for sc, c in reps}
        notes = CB.membership(wd, {g[0]["family"] for g in groups if g}, L)
        shown = []
        for g in groups:
            f = g[0]["family"]
            n = len(_variants(d, f, old))
            for c in g:
                shown.append({"case_id": c["id"], "family": f, "description": describe(c),
                              **{k: c[k] for k in LABELS if k in c},
                              **({"matched_terms": scores[f]} if want else {}),
                              **({"family_variants": n} if n > 1 else {}),
                              **({"casebooks": notes[f]} if notes.get(f) else {}),
                              **({"original": c["original"]} if read else {})})
        view = {"topic": topic, "terms": want, "results": shown}
        if mode != "search" or casebook is not None:
            view.update(casebook=casebook, mode=mode, **extra)
        raw = json.dumps(view, ensure_ascii=False, indent=1).encode()
        rel = Path("opened") / f"find-{W.sha_bytes(raw)[:12]}-{len(L['events'])}.json"
        (wd / "opened").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "find", topic=topic, terms=want, commission=commission, participant_id=participant_id,
                      purpose=purpose, results=[{"case_id": x["case_id"], "family": x["family"]} for x in shown],
                      shown_file=str(rel), shown_sha256=W.sha_bytes(raw), exclusion=W.SCOPED,
                      **({"casebook": casebook, "casebook_definition_sha256": dsha} if casebook is not None else {}),
                      **({"mode": mode} if mode != "search" or casebook is not None else {}),
                      **({"nonce": nonce} if mode == "random" else {}),
                      **({"survey": survey, "offset": offset, "remaining": bool(remaining),
                          "positions": extra["positions"]} if survey is not None else {}),
                      **({"read": True} if read else {}))
    out = {"topic": topic, "terms": want, "results": shown, "seq": e["seq"],
           "excluded_from": (f"evaluation draws by {participant_id} under {commission}: every family listed here "
                             "(seeing its line is looking at it); no one else, no other commission"),
           "next": ("each case's text is above; open one with bank_open to reread it later" if read else
                    "open a case with bank_open (same commission) to read it, or ask again with read=true")}
    if mode != "search" or casebook is not None:
        out.update(casebook=casebook, mode=mode, **extra)
    return out
