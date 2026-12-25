"""The corpus facts of the served edition (CASCADE-FACTS-1; CascadeMemory/consolidation/facts.py makes them).

One row per declaration somebody wrote, in the adopted foundation, the research corpus and the maintained files: where
it is, its digests, what it names, what it is established by, its roles, and the open statements (`Cascade.Wanted`)
it assumes or rests on.  This module reads them and nothing else: a view, a review or the sweep that needs a fact asks
here, so there is one extraction and one answer.  None is served until a corpus edition is.
"""
from __future__ import annotations

import hashlib
import json
import threading
from functools import cached_property
from pathlib import Path

from . import core as C, edition as ED

SCHEMA = "CASCADE-FACTS-1"
_CACHE: dict = {}
_READING = threading.Lock()                  # one reader of an edition not read yet; the others wait for what it reads


class Facts:
    def __init__(self, path: Path, meta: dict, rows: dict, wanted: dict, headers: dict | None = None):
        self.path, self.meta, self.rows, self.wanted = path, meta, rows, wanted
        self.headers = headers or {}                # file -> its opening comment; none in an edition made before them

    def get(self, name):
        return self.rows.get(name)

    @cached_property
    def users(self):
        """name -> {"statement": [...], "proof": [...]}: the written declarations that name it, and where."""
        out: dict = {}
        for n, r in self.rows.items():
            for side, names in r["refs"].items():
                for x in names:
                    out.setdefault(x, {"statement": [], "proof": []})[side].append(n)
        return out

    @cached_property
    def closures(self):
        """closure digest -> the names of the statements that have it."""
        out: dict = {}
        for n, r in self.rows.items():
            out.setdefault(r["digests"]["closure"], []).append(n)
        return out

    def trace(self, name, direction, transitive=False):
        """What a written declaration names, or what names it, in the foundation and the corpus together, nearest first."""
        def near(n):
            if direction == "used_by":
                u = self.users.get(n) or {"statement": (), "proof": ()}
            else:
                u = (self.rows.get(n) or {}).get("refs") or {"statement": (), "proof": ()}
            return {x: [s for s in ("statement", "proof") if x in u[s]] for s in ("statement", "proof") for x in u[s]}
        seen, level, far = {name}, [name], 0
        out = []
        while level and (transitive or not far):
            far, after = far + 1, []
            for n in level:
                for x, places in sorted(near(n).items()):
                    if x in seen:
                        continue
                    seen.add(x)
                    after.append(x)
                    r = self.rows.get(x) or {}
                    out.append({"name": x, "in": places, **{k: r[k] for k in ("kind", "module", "tier") if r.get(k)},
                                **({"distance": far, "through": n} if transitive else {})})
            level = after
        return out

    def like(self, name, limit=5):
        """Declarations a wrongly written full name may have meant: the same components with the root added or
        dropped, else the longest matching ending."""
        parts = [p for p in name.split(".") if p]
        parts = parts[1:] if parts[:1] == ["Cascade"] else parts
        for k in range(len(parts)):
            end = ".".join(parts[k:])
            hit = sorted(n for n in self.rows if n == end or n.endswith("." + end))
            if hit:
                return hit[:limit]
        return []

    def stated_with(self, name):
        """Every written construction a statement unfolds through, nearest first."""
        seen, queue, out = {name}, list((self.rows.get(name) or {}).get("refs", {}).get("statement", ())), []
        while queue:
            n = queue.pop(0)
            if n in seen or n not in self.rows:
                continue
            seen.add(n)
            if self.rows[n]["kind"] != "theorem":
                out.append(n)
                queue += self.rows[n]["refs"]["statement"]
        return out


def load(directory=None):
    """(Facts | None, why). The served edition's, or those in `directory` (tests, a Phase C edition)."""
    d = Path(directory) if directory else None
    if d is None:
        home, _ = ED.served()
        if home is None:
            return None, ED.stamp().get("why") or "no corpus edition is served yet"
        d = home / "facts"
    hit = _CACHE.get(str(d))                    # an edition already read never waits for one being read
    if hit:
        return hit, None
    with _READING:
        hit = _CACHE.get(str(d))
        return (hit, None) if hit else _read(d)


def _read(d):
    try:
        meta = json.loads((d / "FACTS.json").read_text(encoding="utf-8"))
        if meta.get("schema") != SCHEMA:
            return None, f"the facts at {d} have schema {meta.get('schema')!r}, not {SCHEMA}"
        raw = {n: (d / n).read_bytes() for n in ("facts.jsonl", "wanted.json", "headers.json")
               if n != "headers.json" or n in meta["files"]}
        bad = [n for n, b in raw.items() if hashlib.sha256(b).hexdigest() != meta["files"].get(n)]
        if bad:
            return None, f"{bad[0]} is not the file FACTS.json describes"
        strings: dict = {}                      # names repeat in every reference list: keep one copy of each
        keep = lambda pairs: {k: [strings.setdefault(x, x) if isinstance(x, str) else x for x in v]
                              if isinstance(v, list) else v for k, v in pairs}
        rows: dict = {}
        for line in raw.pop("facts.jsonl").splitlines():
            r = json.loads(line, object_pairs_hook=keep)
            rows.setdefault(r["name"], r)
        wanted, headers = json.loads(raw["wanted.json"]), json.loads(raw.get("headers.json", "{}"))
    except (OSError, ValueError, KeyError) as e:
        return None, f"the edition's facts cannot be read: {e}"
    f = Facts(d, meta, rows, wanted, headers)
    while len(_CACHE) > 1:                      # the served edition, and a pinned revision's while a trial reads it
        _CACHE.pop(next(iter(_CACHE)))
    _CACHE[str(d)] = f
    return f, None


def served():
    """The served edition's facts, or a refusal: without them nothing can be read or judged against the mathematics."""
    f, why = load()
    if f is None:
        raise C.GatewayError(f"the corpus facts are not served, so nothing can be read or judged against them: {why}")
    return f
