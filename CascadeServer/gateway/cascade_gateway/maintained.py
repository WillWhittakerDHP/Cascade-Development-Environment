"""Maintained treatments of inherited cards (#444).

A maintained subject under CascadeMemory/ records what became of each inherited card it took up. `memory.py build all`
generates that as CascadeMemory/subjects/cards.json. This module reads the file from the server's repository checkout
and adds one field, `maintained`, to what research_get and research_on return for a listed card: which subject treats
it, as what, in which passages, and what stays with the card.

Nothing else in a response changes, no card is edited and nothing is stored: the field is whatever the checked-out
index says, so it changes or disappears when the subject's account does. A card that is not listed gets no field. A
missing or unreadable index adds nothing and leaves retrieval as it was. Only the checked-out index is read, so a
candidate revision of a subject (a Lab workspace, a lab/* branch) is never shown here.

Three sizes of the same fact:
  research_get(id)              `treated`: one entry per subject, with the passages' titles and what stays with the card
  research_get(id, section=…)   `summary`: one line per subject (a section read is asked for to stay small)
  research_on(concept, …)       `cards`:   one line per listed card among those shown, at most LIST_MAX
A line is 'subject: disposition (passage ids)'. `referenced` and `outside` say "not carried" in the line itself, so a
card that was only pointed to or set aside never reads as incorporated.

The field is the same whichever store answered (production or a working edition): it is about the card's key and comes
only from the checked-out index, so nothing an edition holds reaches it. Where the copy read is at another revision
than the one the subject read, research_get says so (`card_revision_differs`).

The index follows every deploy (apply.sh checks the commit out before any step runs); this code changes only when
the gateway is installed (step 60).
"""
from __future__ import annotations

import json
import re

from . import core as C

INDEX = "CascadeMemory/subjects/cards.json"
FORMAT = "MEMORY-CARDS-1"
DISPOSITIONS = {
    "incorporated": "the subject states what the card said",
    "partly": "the subject states part; the rest stays with the card",
    "referenced": "the subject points to the card; the card remains the account",
    "outside": "read for the subject and set aside as not belonging to it; the card remains the account",
}
# How a disposition reads in a one-line list, where there is no room for `means`.
SHORT = {"incorporated": "incorporated", "partly": "partly",
         "referenced": "referenced, not carried", "outside": "outside, not carried"}
NOTE_MAX = 1500          # no note in the index is this long today (the longest is 1200); a cut is marked
LIST_MAX = 40            # lines in a research_on result
CARRIES = ("Only `incorporated` and `partly` mean the subject carries the card's mathematics; `referenced` and "
           "`outside` leave the card as the account.")
# A line says what the subject recorded when it read the card; only a full research_get compares revisions.
AS_READ = "Recorded at the card revision the subject read; a full research_get(id) says if the card moved since."
_CACHE: dict = {"key": None, "cards": {}}


def _index_commit() -> str | None:
    """The commit of the repository checkout the index is read from (a deploy checks it out detached)."""
    try:
        head = (C.REPO_SNAPSHOT / ".git" / "HEAD").read_text().strip()
    except OSError:
        return None
    return head if re.fullmatch(r"[0-9a-f]{40}", head) else None


def index() -> dict:
    """{card id: entry} from the checked-out index; {} when it is missing, unreadable or of another format."""
    path = C.REPO_SNAPSHOT / INDEX
    try:
        st = path.stat()
        key = (str(path), st.st_mtime_ns, st.st_size)
    except OSError:
        _CACHE.update(key=None, cards={})
        return {}
    if _CACHE["key"] != key:
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
            cards = data["cards"] if data.get("format") == FORMAT and isinstance(data.get("cards"), dict) else {}
        except Exception:  # noqa: BLE001 — whatever is wrong with the file, it is read once and adds nothing
            cards = {}
        _CACHE.update(key=key, cards=cards)
    return _CACHE["cards"]


def _treated(entry) -> list:
    """The entry's well-formed treatments as (subject, title, disposition, [(passage id, title)], note). Anything
    malformed is left out, so one bad row never hides the others."""
    rows = entry.get("treated") if isinstance(entry, dict) else None
    out = []
    for t in rows if isinstance(rows, list) else []:
        if not (isinstance(t, dict) and isinstance(t.get("subject"), str) and t["subject"]
                and isinstance(t.get("disposition"), str) and t["disposition"] in DISPOSITIONS):
            continue
        secs = t.get("sections")
        secs = [(s["id"], s["title"] if isinstance(s.get("title"), str) and s["title"] else s["id"])
                for s in (secs if isinstance(secs, list) else [])
                if isinstance(s, dict) and isinstance(s.get("id"), str) and s["id"]]
        title = t["title"] if isinstance(t.get("title"), str) and t["title"] else t["subject"]
        note = " ".join(t["note"].split()) if isinstance(t.get("note"), str) else ""
        out.append((t["subject"], title, t["disposition"], secs, note))
    return out


def lines(entry) -> list:
    """One compact line per subject: 'subject: disposition (passage ids)'."""
    return [f"{subject}: {SHORT[disp]}" + (f" ({', '.join(i for i, _t in secs)})" if secs else "")
            for subject, _title, disp, secs, _note in _treated(entry)]


def _cut(note: str) -> str:
    if len(note) <= NOTE_MAX:
        return note
    at = note.rfind(". ", NOTE_MAX // 2, NOTE_MAX) + 1 or NOTE_MAX
    return (f"{note[:at].rstrip()} … [{len(note) - at} more characters not shown: the whole note is in "
            "CascadeMemory/subjects/cards.md]")


def detail(card_id, revision=None) -> dict | None:
    """What research_get adds for one card, or None when the index does not list it. `revision` is the revision of
    the copy being returned, when the response carries one."""
    entry = index().get(card_id) if isinstance(card_id, str) else None
    treated = _treated(entry)
    if not treated:
        return None
    out = []
    for subject, title, disp, secs, note in treated:
        row = {"subject": subject, "title": title, "disposition": disp, "means": DISPOSITIONS[disp],
               "passages": [{"id": i, "title": t} for i, t in secs], "stays_with_the_card": _cut(note)}
        if secs:
            row["read"] = (f"CascadeMemory/subjects/{subject}/views/mathematics.md#{secs[0][0]}; or "
                           f"python3 CascadeMemory/memory.py show {subject} --section {secs[0][0]} --view investigation")
        out.append(row)
    res = {"treated": out,
           "note": "Generated from the maintained subjects' own record of this card (CascadeMemory/subjects/cards.json "
                   "in the server's repository checkout); the card itself is unchanged and remains readable in full. "
                   + CARRIES}
    read = entry.get("card_revision")
    if isinstance(read, str) and read:
        res["card_revision_read"] = read
        if isinstance(revision, str) and revision and revision != read:
            res["card_revision_differs"] = (f"this copy of the card is at revision {revision}; the subject read "
                                            f"{read}, and its record describes that revision")
    commit = _index_commit()
    if commit:
        res["index_commit"] = commit
    return res


def _sendable(field) -> bool:
    """Whether the field can be sent as JSON. An index edited by hand can hold text that parses and cannot be encoded
    (a lone surrogate); adding it would turn the card read into an error, so it is left out instead."""
    try:
        json.dumps(field, ensure_ascii=False).encode("utf-8")
        return True
    except Exception:  # noqa: BLE001
        return False


def summary(card_id) -> dict | None:
    """What a section read (toc, one heading, sources, revisions) adds: the lines only."""
    entry = index().get(card_id) if isinstance(card_id, str) else None
    ls = lines(entry)
    if not ls:
        return None
    return {"summary": ls,
            "note": "What a maintained subject (CascadeMemory) records about this card, as 'subject: disposition "
                    "(its passages)'. " + CARRIES + " " + AS_READ + " research_get(id) without section gives the passages and "
                    "what stays with the card."}


def _ids(res) -> list:
    """Card ids in a research_on result, in the order shown. orient: `records` is {kind: ['id · …']}; dossier:
    `records` is [{id: …}]; full: `by_kind` is {kind: [{id: …}]}."""
    out = []
    for part in (res.get("records"), res.get("by_kind")):
        groups = list(part.values()) if isinstance(part, dict) else [part]
        for group in groups:
            for r in group if isinstance(group, list) else []:
                cid = r.get("id") if isinstance(r, dict) else r.split(" ", 1)[0] if isinstance(r, str) else None
                if isinstance(cid, str) and cid and cid not in out:
                    out.append(cid)
    return out


def annotate_get(res, requested: str | None = None):
    """Add `maintained` to a research_get result for a listed card. Never raises; never touches another field."""
    try:
        if not isinstance(res, dict) or "maintained" in res:
            return res
        rec = res.get("record")
        full = isinstance(rec, dict)                      # a section read has no `record`; it names the card as `id`
        was = res.get("resolved_from")
        cid = next((c for c in (rec.get("id") if full else None, res.get("id"),
                                was.get("id") if isinstance(was, dict) else None, requested)
                    if isinstance(c, str) and c), None)
        d = detail(cid, rec.get("revision")) if full else summary(cid)
        if d and _sendable(d):
            res["maintained"] = d
    except Exception:  # noqa: BLE001 — discovery is a convenience; retrieval must not depend on it
        pass
    return res


def annotate_on(res):
    """Add `maintained` to a research_on result: one line for each listed card among those shown."""
    try:
        if not isinstance(res, dict) or "maintained" in res:
            return res
        idx = index()
        if not idx:
            return res
        cards, subjects, more = {}, {}, 0
        for cid in _ids(res):
            ls = lines(idx[cid]) if cid in idx else []
            if not ls:
                continue
            if len(cards) >= LIST_MAX:
                more += 1
                continue
            cards[cid] = "; ".join(ls)
            for subject, title, _disp, _secs, _note in _treated(idx[cid]):
                subjects.setdefault(subject, title)
        if cards:
            out = {"cards": cards, "subjects": subjects,
                   "note": "What a maintained subject (CascadeMemory) records about cards shown here, as 'subject: "
                           "disposition (its passages)'. " + CARRIES + " " + AS_READ + " research_get(id) gives the passages and "
                           "what stays with the card."}
            if more:
                out["more"] = f"{more} more of the cards shown are listed; research_get(id) says so for each"
            if _sendable(out):
                res["maintained"] = out
    except Exception:  # noqa: BLE001
        pass
    return res
