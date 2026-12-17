"""Text stage (CE-35), vocabulary: the names in use, before anyone renames anything.

Terms come from three places: the `concepts` a card lists, the terms a card defines in its prose (a bold or
quoted term in a defining sentence), and titles (where a known term appears). From these the stage reports

  lexical variants      terms with one normal form (case, hyphen, space, plain plural): a spelling choice
  co-used terms         concept labels carried by nearly the same set of cards: candidates only, by co-occurrence
  differing glosses     one term defined in different words in different cards: both glosses quoted
  prose and Lean names  a defined term whose defining sentence names a Lean declaration spelled differently

Nothing here says two terms mean the same thing or that one gloss is right. Standard library only."""
import re

import common
import text_md as md

BOLD = r"\*\*([^*\n]{2,60}?)\*\*"
ITAL = r"(?<![*\w])\*([^*\n]{2,50}?)\*(?![*\w])"
QUOT = r"[“‘\"']([^”’\"'\n]{2,50})[”’\"']"
ANY = r"(?:" + BOLD + r"|" + ITAL + r"|" + QUOT + r")"
# (how, pattern): the first non-empty group of the match is the term
DEFINING = [
    ("is-bold", re.compile(r"\b(?:is|are|be|being)\s+(?:called\s+|said to be\s+|termed\s+|named\s+)?(?:an?\s+|the\s+)?"
                           + BOLD + r"\s+(?:when|if|iff|whenever|provided|for|at|on|in|of|relative|:)")),
    ("bold-is", re.compile(BOLD + r"\s+(?:is|are|means|denotes|:=|=)\s")),
    ("bold-when", re.compile(BOLD + r"\s*(?:\([^)]{0,80}\)\s*)?(?:when|if|iff|whenever)\b")),
    ("call", re.compile(r"\b(?:[Ww]e\s+)?(?:[Cc]all(?:ed|s)?|[Tt]ermed|[Nn]amed|[Ss]aid to be)\s+[^.;]{0,90}?" + ANY)),
    ("say", re.compile(r"\b[Ss]ay (?:that\s+)?[^.;]{2,80}?\b(?:is|are)\s+(?:an?\s+)?" + ANY)),
    ("definition", re.compile(r"\bDefinition\b[^.]{0,60}?" + ANY)),
    ("write", re.compile(r"\b[Ww]rite\s+" + ANY + r"\s+for\b")),
    ("mean", re.compile(r"\b[Bb]y\s+(?:an?\s+|the\s+)?" + ANY + r"\s+we mean\b")),
]
LABEL_LIKE = re.compile(r"^\W{0,6}\*\*[^*]+\*\*\W{0,3}$|[.:]$")
DECL = re.compile(r"`([A-Za-z_][\w'.₀-₉]*)`")
CAMEL = re.compile(r"[A-Z]+(?![a-z])|[A-Z]?[a-z0-9]+")
STOP = {"a", "an", "the", "of", "and", "or", "is", "to", "in", "for", "on", "at", "by", "with", "its", "it", "that",
        "this", "be", "are", "as", "when", "if", "we", "call", "say", "which", "such", "one", "any", "each", "every"}


def clean_term(t):
    t = " ".join(md.plain(t).split()).strip(" .,:;()[]")
    return t


EMPHASIS = {"not", "every", "any", "all", "some", "no", "only", "before", "after", "now", "last", "first", "same",
            "both", "each", "never", "always", "one", "two", "exactly", "and", "or", "if", "iff", "must", "may",
            "cannot", "is", "are", "does", "do", "none", "either", "neither", "also", "then", "here", "there"}


def plausible(t):
    """A term, not a word set in bold for stress."""
    w = md.words(t)
    if len(w) == 1 and w[0].lower() in EMPHASIS:
        return False
    return 1 <= len(w) <= 6 and len(t) >= 3 and not t.isdigit() and not re.fullmatch(r"[A-Z]?\W*", t) \
        and re.search(r"[A-Za-z]{3}", t) is not None


def camel_words(name):
    return [w.lower() for w in CAMEL.findall(name)]


def definitions(blocks):
    """Terms a record defines in prose: [{term, how, gloss, line, decls}], one per (term, sentence). The gloss is
    the defining sentence. `decls` are definition-style Lean names in the same sentence (no underscore in the
    last component: a snake_case name is a theorem by convention and says nothing about the term's name)."""
    out, seen = [], set()
    for b in blocks:
        if b["kind"] not in ("para", "item") or b["tail"]:
            continue
        for a, e, sent in md.sentences(b["text"]):
            for how, rx in DEFINING:
                for m in rx.finditer(sent):
                    term = clean_term(next((g for g in m.groups() if g), ""))
                    if not plausible(term):
                        continue
                    # a bold run that is a paragraph label ("**Scope.**") is not a term
                    if how in ("bold-is", "bold-when") and m.start() == 0 and b["text"].lstrip("-* ").startswith("**") \
                            and LABEL_LIKE.search(term + sent[m.end(1):m.end(1) + 1]):
                        continue
                    key = (md.norm_term(term), b["line"], a)
                    if key in seen or not key[0]:
                        continue
                    seen.add(key)
                    decls = sorted({d for d in DECL.findall(sent)
                                    if "_" not in d.rsplit(".", 1)[-1] and re.search(r"[A-Za-z]{3}", d)
                                    and ("." in d or d[:1].isupper())
                                    and re.fullmatch(r"[A-Z][A-Za-z0-9]+", d.split(".")[0])})
                    out.append({"term": term, "how": how, "gloss": " ".join(sent.split()), "line": b["line"],
                                "decls": decls})
    return out


def gloss_tokens(gloss, term):
    drop = set(md.norm_text(term).split()) | STOP
    return {md.singular(w) for w in md.norm_text(gloss).split() if w not in drop and len(w) > 2}


def jaccard(a, b):
    return len(a & b) / len(a | b) if a or b else 1.0


def name_differs(term, decl):
    """Does the Lean name spell the term differently? Compared as sets of words, plain plurals and a leading
    "is" ignored. `Confused` and "confused" agree; `IsSupport` and "support" agree; `Fut` and "future" differ."""
    last = decl.rsplit(".", 1)[-1]
    dw = [md.singular(w) for w in camel_words(last)]
    if dw[:1] == ["is"] and len(dw) > 1:
        dw = dw[1:]
    tw = [md.singular(w) for w in md.norm_text(term).split() if w not in ("a", "an", "the")]
    a, b = set(dw), set(tw)
    return not (a <= b or b <= a), " ".join(dw)       # one name containing the other's words is not a difference


def build(records, blocks_of, definitions_of):
    """The vocabulary of the current cards. `records` is the list of record dicts; blocks_of and definitions_of
    map id -> blocks and id -> definitions(). Returns a dict of plain tables for text.py to turn into findings."""
    cur = [r for r in records if r.get("current", True)]
    hist = [r for r in records if not r.get("current", True)]
    by_id = {r["id"]: r for r in records}
    concept_cards, concept_hist, surface = {}, {}, {}
    for r in cur:
        for c in r.get("concepts") or []:
            c = " ".join(str(c).split())
            if c:
                concept_cards.setdefault(c, set()).add(r["id"])
    for r in hist:
        for c in r.get("concepts") or []:
            c = " ".join(str(c).split())
            if c:
                concept_hist.setdefault(c, set()).add(r["id"])
    defined = {}                    # surface term -> [(card, gloss, line, how, decls)]
    for r in cur:
        for d in definitions_of.get(r["id"], []):
            defined.setdefault(d["term"], []).append((r["id"], d["gloss"], d["line"], d["how"], d["decls"]))
    titles = {r["id"]: " " + md.norm_text(r.get("title") or "") + " " for r in cur}

    # terms table
    terms = {}
    for t in set(concept_cards) | set(defined) | set(concept_hist):
        nt = " " + md.norm_text(t) + " "
        in_title = sorted(i for i, s in titles.items() if len(nt) > 5 and nt in s) if t in concept_cards or \
            t in defined else []
        cards = concept_cards.get(t, set())
        dcards = {c for c, *_ in defined.get(t, [])}
        kinds = {}
        for i in cards | dcards:
            k = by_id[i].get("kind") or "?"
            kinds[k] = kinds.get(k, 0) + 1
        terms[t] = {"concept_cards": sorted(cards), "historical": len(concept_hist.get(t, ())),
                    "title_cards": in_title, "defined_in": sorted(dcards), "kinds": kinds}

    # lexical variants: same normal form, different spelling
    groups = {}
    for t in terms:
        if terms[t]["concept_cards"] or terms[t]["defined_in"]:
            groups.setdefault(md.norm_term(t), set()).add(t)
    variants = []
    for norm, forms in sorted(groups.items()):
        if not norm or len({f for f in forms}) < 2:
            continue
        low = {}
        for f in forms:
            low.setdefault(f.lower(), []).append(f)
        only_case = len(low) < 2
        variants.append({"norm": norm, "forms": sorted(forms), "only_case": only_case,
                         "cards": {f: sorted(set(terms[f]["concept_cards"]) | set(terms[f]["defined_in"]))
                                   for f in sorted(forms)}})

    # concept labels carried by nearly the same cards
    pair = {}
    card_concepts = {}
    for c, ids in concept_cards.items():
        if len(ids) >= 4:
            for i in ids:
                card_concepts.setdefault(i, []).append(c)
    for i, cs in card_concepts.items():
        cs = sorted(cs)
        for x in range(len(cs)):
            for y in range(x + 1, len(cs)):
                pair[(cs[x], cs[y])] = pair.get((cs[x], cs[y]), 0) + 1
    coused = []
    for (a, b), n in sorted(pair.items()):
        if md.norm_term(a) == md.norm_term(b):
            continue
        union = len(concept_cards[a] | concept_cards[b])
        if n >= 4 and n / union >= 0.8:
            coused.append({"terms": [a, b], "shared": n, "union": union,
                           "cards": sorted(concept_cards[a] & concept_cards[b])})

    # one term, different glosses in different cards
    by_norm = {}
    for t, uses in defined.items():
        for u in uses:
            by_norm.setdefault(md.norm_term(t), []).append((t,) + u)
    collisions = []
    for norm, uses in sorted(by_norm.items()):
        cards = sorted({u[1] for u in uses})
        if len(cards) < 2:
            continue
        first = {}
        for u in sorted(uses, key=lambda u: (u[1], u[3])):
            first.setdefault(u[1], u)
        best = None
        ids = sorted(first)
        for x in range(len(ids)):
            for y in range(x + 1, len(ids)):
                ua, ub = first[ids[x]], first[ids[y]]
                j = jaccard(gloss_tokens(ua[2], ua[0]), gloss_tokens(ub[2], ub[0]))
                if best is None or j < best[0]:
                    best = (j, ua, ub)
        if best and best[0] < 0.5:
            collisions.append({"norm": norm, "forms": sorted({u[0] for u in uses}), "cards": cards,
                               "overlap": round(best[0], 3),
                               "pair": [{"card": best[1][1], "line": best[1][3], "gloss": best[1][2]},
                                        {"card": best[2][1], "line": best[2][3], "gloss": best[2][2]}],
                               "glosses": {i: common.text_digest(first[i][2]) for i in ids}})

    # prose name against the Lean name its defining sentence gives
    lean = []
    for t, uses in sorted(defined.items()):
        for card, gloss, line, how, decls in uses:
            if len(decls) != 1:
                continue
            differs, spelled = name_differs(t, decls[0])
            if not differs:
                continue
            cites = by_id[card].get("citations") or []
            cited = any(isinstance(c, dict) and str(c.get("decl", "")).endswith(decls[0].split(".")[-1])
                        for c in cites)
            lean.append({"term": t, "decl": decls[0], "decl_words": spelled, "card": card, "line": line,
                         "gloss": gloss, "cited": cited})
    return {"terms": terms, "variants": variants, "coused": coused, "collisions": collisions, "lean_names": lean,
            "defined": defined, "skipped_multi_decl": sum(1 for uses in defined.values() for u in uses
                                                          if len(u[4]) > 1)}
