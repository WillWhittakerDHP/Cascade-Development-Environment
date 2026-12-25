"""Mathematical orientation from the served edition: the landscape, one development, one declaration.

The first two are read from the edition's generated `views/` (CascadeMemory/consolidation/views.py) and the third is
composed from its facts; nothing is described here, and every answer says which edition it is from and whether that is
current.
"""
from __future__ import annotations

import json
import re

from . import core as C, edition as ED, facts as F

SHOWN = 12                      # names listed on one line of a declaration view; the rest are counted
PASSAGE = 700                   # characters of a paragraph that cites a publication
NAME_RE = re.compile(r"^[A-Za-z0-9_]+$")


def _views():
    d, _ = ED.served()
    if d is None or not (d / "views" / "VIEWS.json").is_file():
        raise C.GatewayError("no generated views are served: " + (ED.stamp().get("why") or "the served edition predates them"))
    return d / "views"


def landscape(detail="compact"):
    if detail not in ("compact", "extended"):
        raise C.GatewayError('detail: "compact" or "extended"')
    d = _views()
    return {"landscape": (d / ("landscape.md" if detail == "compact" else "landscape-extended.md")).read_text(encoding="utf-8"),
            "from": ED.stamp()}


def development(name, detail="budgeted", group=None):
    """One generated page; `group`: the statements about one of its constructions, in full."""
    d = _views()
    have = ED._read(d / "VIEWS.json")["developments"]
    name = str(name).split("/")[0]               # word search names parts, "Settling/Parity"
    hit = name if name in have else next((x for x in have if x.lower() == str(name).lower()), None)
    if hit is None or not NAME_RE.match(hit):
        raise C.NotFound(f"no development {str(name)[:60]!r}; there are: {', '.join(have)}")
    if detail not in ("budgeted", "full"):
        raise C.GatewayError('detail: "budgeted" or "full"')
    if group is not None:
        groups = json.loads((d / "developments" / f"{hit}.groups.json").read_text(encoding="utf-8"))
        full = [g for g in groups if g == group or g.endswith("." + group)]
        if len(full) != 1:
            raise C.NotFound(f"{hit} has {'several constructions' if full else 'no construction'} {group[:80]!r}"
                             + (": " + ", ".join(sorted(full)[:10]) if full else ""))
        text = groups[full[0]]
    else:
        text = (d / "developments" / (f"{hit}.full.md" if detail == "full" else f"{hit}.md")).read_text(encoding="utf-8")
    return {"development": hit, "view": text, "from": ED.stamp()}


def _some(names):
    names = sorted(names)
    return names if len(names) <= SHOWN else names[:SHOWN] + [f"and {len(names) - SHOWN} more"]


def declaration(name):
    """A written declaration as the facts give it, without its proof; None when the edition has no such declaration.
    `file_opens` is the opening comment of its file, which is where the corpus names the publications it stands beside."""
    f, _ = F.load()
    r = f and f.get(name)
    if not r:
        return None
    users = f.users.get(name) or {"statement": [], "proof": []}
    row = lambda n: f.get(n) or {}
    limits = [n for n in users["statement"] + users["proof"] if "limit" in row(n).get("roles", ())]
    out = {"kind": r["kind"], "statement": r.get("sig"), "value": r.get("value"), "parts": r.get("parts"), "doc": r.get("doc"),
           "home": f"{r['file']}:{r['line']}", "module": r["module"], "tier": r["tier"],
           "file_opens": f.headers.get(r["file"]),
           "established": r["established"] if r["kind"] == "theorem" else None, "axioms": r.get("axioms"),
           "roles": r.get("roles"), "assumes_open": {w: f.wanted[w]["state"] for w in r.get("assumes", ()) if w in f.wanted},
           "rests_on_open": _some(r.get("rests_on_open", ())), "specializes": r.get("specializes"),
           "witness_for": _some(r.get("witness_for", ())), "stated_with": _some(r["refs"]["statement"]),
           "proof_uses": _some(r["refs"]["proof"]), "used_in_statements_of": _some(users["statement"]),
           "used_in_proofs_of": _some(users["proof"]), "limits_involving_it": _some(limits), "digests": r["digests"]}
    if r["kind"] == "wanted":
        w = f.wanted[name]
        out["open_statement"] = {k: v for k, v in w.items() if v and k not in ("tree", "name", "module", "file", "line")}
    return {k: v for k, v in out.items() if v not in (None, [], {})} | {"from": ED.stamp()}


def citing(sources):
    """{source id: [{"file", "names", "passage"}]}: where the served corpus cites these publications, read from the opening
    comments of its files and the docstrings of its declarations. {} when no edition is served."""
    f, _ = F.load()
    if not f:
        return {}
    texts = [(file, None, text) for file, text in f.headers.items()]
    texts += [(r["file"], n, r["doc"]) for n, r in f.rows.items() if r.get("doc")]
    out = {}
    for file, name, text in texts:
        for part in re.split(r"\n\s*\n", text or ""):
            for s in set(re.findall(r"\bSRC-\d+\b", part)) & set(sources):
                named = [name] if name else sorted(set(re.findall(r"`([A-Za-z_][\w.'₀-₉!?]*)`", part)))
                out.setdefault(s, []).append({"file": file, "names": named, "passage": " ".join(part.split())[:PASSAGE]})
    return {s: sorted(v, key=lambda c: c["file"]) for s, v in out.items()}
