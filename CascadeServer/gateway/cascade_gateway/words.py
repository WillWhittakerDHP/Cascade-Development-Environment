"""Ranked word search over the served edition's facts (decision 24): search_theorems(match="words").

A declaration is found by the words of its own name, its docstring, the names of the constants its statement mentions
and the area it lives in, in that order of weight, and faintly by the opening comment of its file.  Names are split
where Lean's conventions join words (dots, underscores, capitals).  Ranking is BM25 over those words, times how many of
the query's words were found; the parts of the corpus (the second level of the module tree) are ranked from the same
scores.  Nothing is read or written by a model; the index is computed from the edition in memory and goes with it.
"""
from __future__ import annotations

import math
import re
import threading
from array import array

from . import core as C, edition as ED, facts as F

_INDEXING = threading.Lock()

WEIGHTS = {"name": 3.0, "doc": 2.0, "constants": 1.0, "area": 1.0}
ASIDE = {"Controls"}      # kept, not maintained: ranked behind
HEADER, HEADER_LENGTH = 0.5, 0.15     # a word of the file's opening comment, once; every declaration in the file shares it
LABEL = re.compile(r"\b[A-Z]{1,2}-?\d{2,3}\b")               # a commission's number in a header says nothing of its mathematics
K, B = 1.2, 0.5
WORD = re.compile(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+|\d+|[^\W\d_a-zA-Z]+")
STOP = set("a an and any are as at be been but by can could did do does every for from had has have how i if in into is it its "
           "just let may no nor not of on one only or our out over same should so some such than that the their them then there "
           "these they this those to under up was we were what when where which while who why will with would you your "
           "cascade iff eq mk of two each both between same way".split())
SUFFIXES = ("ations", "ation", "encies", "ency", "ences", "ence", "ents", "ent", "ities", "ity", "ings", "ing", "ions", "ion",
            "ables", "able", "ively", "ive", "ally", "ly", "ied", "ies", "ed", "es", "s", "e", "y")


def stem(w):
    """Enough to join the forms of one English word; both sides pass through it, so only consistency matters."""
    for s in SUFFIXES:
        if w.endswith(s) and len(w) - len(s) >= 4 - (s == "s"):
            w = w[:-len(s)]
            break
    return w[:-1] if len(w) > 4 and w[-1] == w[-2] else w


def words(text):
    return [stem(w) for w in (m.lower() for m in WORD.findall(text or "")) if len(w) > 1 and w not in STOP]


class Index:
    def __init__(self, facts):
        self.names, self.aside, self.lengths, post, last = [], [], array("f"), {}, {}
        self.parts = []
        opening = {f: set(words(LABEL.sub(" ", t))) for f, t in getattr(facts, "headers", {}).items()}
        for n, r in facts.rows.items():
            if r["kind"] == "opaque" or n.startswith("_private."):
                continue
            head, _, own = n.rpartition(".")
            count: dict = {}
            for field, ws in (("name", words(own)), ("doc", words(r.get("doc"))),
                              ("constants", [w for x in r["refs"]["statement"] for w in
                                             last.setdefault(x, words(x.rpartition(".")[2]))]),
                              ("area", set(words(head)) | set(words((r["module"] or "").replace("CascadeMemory", ""))))):
                for w in ws:
                    count[w] = count.get(w, 0.0) + WEIGHTS[field]
            total = sum(count.values())
            for w in opening.get(r["file"], ()):
                count[w] = count.get(w, 0.0) + HEADER
                total += HEADER_LENGTH
            i = len(self.names)
            self.parts.append("/".join([p for p in (r["module"] or "").split(".") if p not in ("CascadeMemory", "Cascade")][:2]))
            self.aside.append(any(p in ASIDE for p in (r["module"] or "").split(".")[:2]))
            self.names.append(n)
            self.lengths.append(total)
            for w, c in count.items():
                ids, cs = post.setdefault(w, (array("I"), array("f")))
                ids.append(i)
                cs.append(c)
        self.post, self.mean = post, (sum(self.lengths) / len(self.names) if self.names else 1.0)

    def search(self, query):
        """[(score, name, the query's words found)], best first, and the words no declaration has."""
        want = {stem(w): w for w in (m.lower() for m in WORD.findall(query)) if len(w) > 1 and w not in STOP}
        got, total = {}, len(self.names)
        for s, w in want.items():
            ids, cs = self.post.get(s, ((), ()))
            idf = math.log(1 + (total - len(ids) + 0.5) / (len(ids) + 0.5))
            for i, c in zip(ids, cs):
                e = got.setdefault(i, [0.0, []])
                e[0] += idf * c * (K + 1) / (c + K * (1 - B + B * self.lengths[i] / self.mean))
                e[1].append(w)
        for i, e in got.items():
            if self.aside[i]:
                e[0] /= 3
        out = sorted((-e[0] * len(e[1]) / len(want), self.names[i], e[1]) for i, e in got.items())
        return [(-s, n, ws) for s, n, ws in out], [w for s, w in want.items() if s not in self.post], list(want.values())


def by_part(hits, part, best=3, among=400):
    """The parts the best hits lie in, each scored by its own best declarations, the first counting most."""
    got: dict = {}
    for score, n, _ in hits[:among]:
        got.setdefault(part[n], []).append(score)
    return sorted((p for p in got if p), key=lambda p: (-sum(s / (i + 1) for i, s in enumerate(got[p][:best])), p))


def index():
    """(the served edition's facts, its word index), made once however many ask at the same time."""
    f, why = F.load()
    if f is None:
        raise C.GatewayError(f"word search reads the served edition's facts: {why}")
    with _INDEXING:
        ix = f.__dict__.get("_words") or f.__dict__.setdefault("_words", Index(f))
    return f, ix


def search(query, limit=20):
    f, ix = index()
    hits, unknown, want = ix.search(query)
    if not want:
        raise C.GatewayError("query: give the words of your question that carry meaning")
    rows = []
    for score, n, ws in hits[:limit]:
        r = f.get(n)
        rows.append({k: v for k, v in {
            "name": n, "kind": r["kind"], "module": r["module"], "tier": r["tier"], "file": r["file"], "line": r["line"],
            "statement": (r.get("sig") or "")[:600], "doc": (r.get("doc") or "")[:300], "roles": r.get("roles"),
            "words": ws, "score": round(score, 2)}.items() if v})
    part = {n: "" if a else p for n, a, p in zip(ix.names, ix.aside, ix.parts)}
    return {"query": query, "match": "words", "parts": by_part(hits, part)[:5], "results": rows,
            "matched": len(hits), "searched": len(ix.names),
            **({"words_nothing_has": unknown} if unknown else {}), "population": ED.stamp(),
            "note": "ranked by the words of names, docstrings, the constants a statement mentions and, faintly, its file's opening "
                    "comment; `parts` are the parts of the corpus the best results lie in, best first. An empty or poor result "
                    "says only that these words are not used there: try the landscape's own terms, or a pattern"}
