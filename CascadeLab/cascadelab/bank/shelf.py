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
    """Families on the shelf: not in any unclosed draw, not recorded as reserved."""
    s = W.state(L)
    d = coll or json.loads(W._coll(wd).read_text())
    held = {x["family"] for b in d.get("batches", []) if b.get("state") != "closed" for x in b.get("selected", [])}
    fams = {c.get("family") for c in d["cases"] if c.get("family")}
    return fams - held - s["reserved_families"], d


def find(wd, topic, commission, participant_id, purpose, limit=10, casebook=None, read=False, nonce=None, offset=0):
    """Search the shelf by topic, or (1.13.0) read from a casebook.

    * `topic` given: the cases whose text, labels or casebook notes contain the most topic words; ties are ordered
      by a hash of the asker and topic, so different investigators do not all see the same first cases.
    * no topic: a random selection of families (one current case each) from the casebook, or from the whole bank -
      reading to think with, not an examination. `nonce` seeds the order (the service passes the request id, so a
      retry shows the same cases); with the same nonce, `offset` pages through that one order, so readers can share
      out the whole bank or a whole casebook without overlap.
    * `casebook` given: only that casebook's families.
    * `read`: return each case's text with its line (a reading is recorded exactly as an opening is).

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
    if not isinstance(offset, int) or isinstance(offset, bool) or offset < 0:
        raise SystemExit("offset: an integer 0 or more")
    if offset and (want or not nonce):
        raise SystemExit("offset: pages through a random reading; give the same nonce (request id) and no topic")
    if not isinstance(limit, int) or not 1 <= limit <= MAX_RESULTS:
        raise SystemExit(f"limit: an integer 1-{MAX_RESULTS}")
    from . import casebooks as CB
    with W._session(wd) as (wd, L):
        fams, d = eligible_families(wd, L)
        book = None
        if casebook is not None:
            book, dsha = CB.members(wd, casebook, L)
            fams = fams & book
        old = {c["corrects"] for c in d["cases"] if c.get("corrects")}
        pool = [c for c in d["cases"] if c.get("family") in fams and c.get("use", "research") == "research"
                and c["id"] not in old]
        notes = CB.membership(wd, {c["family"] for c in pool}, L)
        key = W.canon([commission, participant_id, topic or "", casebook or "", nonce or ""]).decode()
        if want:
            hits = []
            for c in pool:
                txt = _text(c) + " " + " ".join(m.get("note", "") for m in notes.get(c["family"], [])).lower()
                score = sum(1 for t in want if t in txt)
                if score:
                    hits.append((-score, W.sha_bytes((key + c["id"]).encode()), c))
            hits.sort(key=lambda h: (h[0], h[1]))
            chosen = [(sc, c) for sc, _, c in hits[:limit]]
        else:                                   # a random reading: one current case per family
            nonce = nonce or W.now()
            key = W.canon([casebook, nonce]).decode()      # one order per nonce, shared by everyone paging it
            one = {}
            for c in sorted(pool, key=lambda c: W.sha_bytes((key + c["id"]).encode())):
                one.setdefault(c["family"], c)
            order = sorted(one.values(), key=lambda c: W.sha_bytes((key + c["family"]).encode()))
            chosen = [(0, c) for c in order[offset:offset + limit]]
        shown = [{"case_id": c["id"], "family": c["family"], "description": describe(c),
                  **{k: c[k] for k in LABELS if k in c},
                  **({"matched_terms": -sc} if want else {}),
                  **({"casebooks": notes[c["family"]]} if notes.get(c["family"]) else {}),
                  **({"original": c["original"]} if read else {})}
                 for sc, c in chosen]
        view = {"topic": topic, "terms": want, "results": shown}
        if casebook is not None or not want:
            view.update(casebook=casebook, mode="search" if want else "random",
                        **({"nonce": nonce, "offset": offset} if not want else {}))
        raw = json.dumps(view, ensure_ascii=False, indent=1).encode()
        rel = Path("opened") / f"find-{W.sha_bytes(raw)[:12]}-{len(L['events'])}.json"
        (wd / "opened").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "find", topic=topic, terms=want, commission=commission, participant_id=participant_id,
                      purpose=purpose, results=[{"case_id": x["case_id"], "family": x["family"]} for x in shown],
                      shown_file=str(rel), shown_sha256=W.sha_bytes(raw), exclusion=W.SCOPED,
                      **({"casebook": casebook, "casebook_definition_sha256": dsha} if casebook is not None else {}),
                      **({"mode": view["mode"]} if casebook is not None or not want else {}),
                      **({"nonce": nonce, "offset": offset} if not want else {}),
                      **({"read": True} if read else {}))
    out = {"topic": topic, "terms": want, "results": shown, "seq": e["seq"],
           "excluded_from": (f"evaluation draws by {participant_id} under {commission}: every family listed here "
                             "(seeing its line is looking at it); no one else, no other commission"),
           "next": ("each case's text is above; open one with bank_open to reread it later" if read else
                    "open a case with bank_open (same commission) to read it, or ask again with read=true")}
    if casebook is not None or not want:
        out.update(casebook=casebook, mode=view["mode"])
    if not want:
        out.update(nonce=nonce, offset=offset, next_offset=offset + len(shown) if len(shown) == limit else None)
    return out
