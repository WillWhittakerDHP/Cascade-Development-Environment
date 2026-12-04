"""The reference shelf (CascadeLab 1.2.0): cases to think with, found by topic.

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


def find(wd, topic, commission, participant_id, purpose, limit=10):
    for k, v, n in (("commission", commission, 80), ("participant_id", participant_id, 80), ("purpose", purpose, 300)):
        if not isinstance(v, str) or not v.strip() or len(v) > n:
            raise SystemExit(f"{k}: required, text of 1-{n} characters")
    if not isinstance(topic, str) or len(topic) > 300:
        raise SystemExit("topic: required, text up to 300 characters")
    want = terms(topic)
    if not want:
        raise SystemExit("topic: needs at least one word of three or more letters (common words are ignored)")
    if not isinstance(limit, int) or not 1 <= limit <= MAX_RESULTS:
        raise SystemExit(f"limit: an integer 1-{MAX_RESULTS}")
    with W._session(wd) as (wd, L):
        fams, d = eligible_families(wd, L)
        old = {c["corrects"] for c in d["cases"] if c.get("corrects")}
        hits = []
        for c in d["cases"]:
            if c.get("family") not in fams or c.get("use", "research") != "research" or c["id"] in old:
                continue
            txt = _text(c)
            score = sum(1 for t in want if t in txt)
            if score:
                hits.append((-score, c["id"], c))
        hits.sort(key=lambda h: (h[0], h[1]))
        shown = [{"case_id": c["id"], "family": c["family"], "description": describe(c),
                  **{k: c[k] for k in LABELS if k in c}, "matched_terms": -sc}
                 for sc, _, c in hits[:limit]]
        raw = json.dumps({"topic": topic, "terms": want, "results": shown}, ensure_ascii=False, indent=1).encode()
        rel = Path("opened") / f"find-{W.sha_bytes(raw)[:12]}-{len(L['events'])}.json"
        (wd / "opened").mkdir(exist_ok=True)
        (wd / rel).write_bytes(raw)
        W._readonly(wd / rel)
        e = W._append(wd, L, "find", topic=topic, terms=want, commission=commission, participant_id=participant_id,
                      purpose=purpose, results=[{"case_id": x["case_id"], "family": x["family"]} for x in shown],
                      shown_file=str(rel), shown_sha256=W.sha_bytes(raw), exclusion=W.SCOPED)
    return {"topic": topic, "terms": want, "results": shown, "seq": e["seq"],
            "excluded_from": (f"evaluation draws by {participant_id} under {commission}: every family listed here "
                              "(seeing its line is looking at it); no one else, no other commission"),
            "next": "open a case with bank_open (same commission) to read it"}
