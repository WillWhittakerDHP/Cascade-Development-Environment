"""Maintained treatments of inherited cards (#444).

A maintained subject under CascadeMemory/ records what became of each inherited card it took up. `memory.py build all`
generates that as CascadeMemory/subjects/cards.json. This module reads the file from the deployed repository snapshot
and adds one field, `maintained`, to what research_get and research_on return for a listed card: which subject treats
it, as what, in which passages, and what stays with the card.

Nothing else in a response changes, no card is edited and nothing is stored: the field is whatever the deployed index
says, so it changes or disappears when the subject's account does. A card that is not listed gets no field. A missing
or unreadable index adds nothing and leaves retrieval as it was. Only the deployed index is read, so a candidate
revision of a subject (a Lab workspace, a lab/* branch) is never shown here.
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
NOTE_MAX = 700
_CACHE: dict = {"key": None, "cards": {}}
ID_RE = re.compile(r"^[a-z0-9]{8}$")


def _snapshot_commit() -> str | None:
    """The commit of the deployed repository snapshot (a deploy checks it out detached)."""
    try:
        head = (C.REPO_SNAPSHOT / ".git" / "HEAD").read_text().strip()
    except OSError:
        return None
    return head if re.fullmatch(r"[0-9a-f]{40}", head) else None


def index() -> dict:
    """{card id: entry} from the deployed index; {} when it is missing, unreadable or of another format."""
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
        except (OSError, ValueError, KeyError, AttributeError):
            cards = {}
        _CACHE.update(key=key, cards=cards)
    return _CACHE["cards"]


def _treated(entry) -> list:
    out = []
    for t in (entry or {}).get("treated") or []:
        if isinstance(t, dict) and t.get("disposition") in DISPOSITIONS and isinstance(t.get("subject"), str):
            out.append(t)
    return out


def line(entry) -> str | None:
    """One compact line for a list: 'Subject title: disposition → §a, §b'."""
    parts = []
    for t in _treated(entry):
        secs = ", ".join("§" + s["id"] for s in t.get("sections") or [] if isinstance(s, dict) and s.get("id"))
        parts.append(f"{t.get('title') or t['subject']}: {t['disposition']}" + (f" → {secs}" if secs else ""))
    return "; ".join(parts) or None


def detail(card_id: str) -> dict | None:
    """What research_get adds for one card, or None when the deployed index does not list it."""
    entry = index().get(card_id) if isinstance(card_id, str) else None
    treated = _treated(entry)
    if not treated:
        return None
    out = []
    for t in treated:
        note = " ".join(str(t.get("note") or "").split())
        secs = [{"id": s["id"], "title": s.get("title") or s["id"]} for s in t.get("sections") or []
                if isinstance(s, dict) and s.get("id")]
        row = {"subject": t["subject"], "title": t.get("title") or t["subject"], "disposition": t["disposition"],
               "means": DISPOSITIONS[t["disposition"]], "passages": secs,
               "stays_with_the_card": note[:NOTE_MAX] + (" …" if len(note) > NOTE_MAX else "")}
        if secs:
            row["read"] = (f"CascadeMemory/subjects/{t['subject']}/views/mathematics.md#{secs[0]['id']}; or "
                           f"memory.py show {t['subject']} --section {secs[0]['id']} --view investigation")
        out.append(row)
    res = {"treated": out,
           "note": "Generated from the maintained subjects' own record of this card (CascadeMemory/subjects/cards.json "
                   "at the deployed commit); the card itself is unchanged and remains readable in full. Only "
                   "`incorporated` and `partly` mean the subject carries the card's mathematics."}
    if entry.get("card_revision"):
        res["card_revision_read"] = entry["card_revision"]
    commit = _snapshot_commit()
    if commit:
        res["deployed_commit"] = commit
    return res


def _ids(records) -> list:
    """Card ids in a research_on result: orient and full give lines 'id · …' grouped by kind, a dossier gives dicts."""
    out = []
    groups = records.values() if isinstance(records, dict) else [records]
    for group in groups:
        for r in group if isinstance(group, list) else []:
            cid = r.get("id") if isinstance(r, dict) else r.split(" ", 1)[0] if isinstance(r, str) else None
            if isinstance(cid, str) and ID_RE.match(cid) and cid not in out:
                out.append(cid)
    return out


def annotate_get(res, requested: str | None = None):
    """Add `maintained` to a research_get result for a listed card. Never raises; never touches another field."""
    try:
        if not isinstance(res, dict) or "maintained" in res:
            return res
        rec = res.get("record")
        cid = (rec.get("id") if isinstance(rec, dict) else None) or res.get("id") or requested
        d = detail(cid)
        if d:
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
        lines = {cid: line(idx.get(cid)) for cid in _ids(res.get("records")) if cid in idx}
        lines = {k: v for k, v in lines.items() if v}
        if lines:
            res["maintained"] = {"cards": lines,
                                 "note": "A maintained subject records what became of these cards (generated from "
                                         "CascadeMemory/subjects/cards.json at the deployed commit). Only "
                                         "`incorporated` and `partly` mean the subject carries the card's "
                                         "mathematics; `referenced` and `outside` leave the card as the account. "
                                         "research_get(id) gives the passages and what stays with the card."}
    except Exception:  # noqa: BLE001
        pass
    return res
