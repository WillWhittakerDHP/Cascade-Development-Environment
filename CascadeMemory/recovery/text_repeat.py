"""Text stage (CE-35), repeated explanations: paragraphs that say the same thing in more than one current card.

Each prose paragraph and list entry of a current card is put in a normal form (visible words, lower case). Two
paragraphs with the same normal form are the same text. Two whose sets of four-word runs overlap strongly are
near-duplicates; one mostly contained in a longer one is counted as contained. "Same text" is all that is claimed:
whether two cards state the same mathematics is not decided here.

Migration boilerplate (the families text_residue names) is kept out of the comparison and counted on its own.
Standard library only; hashing by zlib.crc32, so a rerun gives the same result."""
import zlib

import common
import text_md as md
import text_residue as residue

MIN_WORDS = 12          # shorter paragraphs are not compared: a short label repeats without meaning anything
SHINGLE = 4
NEAR = 0.6              # Jaccard of four-word runs
CONTAINED = 0.8         # share of the shorter paragraph's runs found in the longer
MAX_POSTING = 40        # a run in more paragraphs than this is not used to find candidates (checked exactly after)


def boilerplate_family(block):
    """The migration pattern a block belongs to, or None. Everything in the migration tail is boilerplate."""
    for a, b, fam, pat in residue.find(block["text"]):
        if fam == "migration" and a < 40:
            return pat
    return "migration-tail" if block["tail"] else None


def paragraphs(rec, blocks):
    """[(line, text, norm, words, family, source)] for the prose paragraphs and list entries of one record.
    family is the migration pattern of a boilerplate block or None; source says the block is a source line (a
    Lean, Sources, Evidence or Review line, anything under such a heading, or a paragraph that is mostly pins)
    rather than exposition."""
    out, prev_label = [], False
    for b in blocks:
        if b["kind"] not in ("para", "item"):
            if b["kind"] != "code":
                prev_label = False
            continue
        source = bool(residue.strong_reason(b, prev_label)) or residue.citation_like(b["text"])
        if b["kind"] == "para":
            prev_label = bool(residue.PROV_LABEL.match(b["text"])) and b["text"].rstrip().endswith(":")
        norm = md.norm_text(b["text"])
        out.append((b["line"], b["text"], norm, len(norm.split()), boilerplate_family(b), source))
    return out


def shingles(norm):
    w = norm.split()
    return {zlib.crc32(" ".join(w[i:i + SHINGLE]).encode("utf-8")) for i in range(len(w) - SHINGLE + 1)}


class Sets:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def join(self, a, b):
        a, b = self.find(a), self.find(b)
        if a != b:
            self.p[max(a, b)] = min(a, b)


def build(current, paragraphs_of):
    """Repeated paragraphs among current records.

    paragraphs_of: id -> paragraphs(). Returns {clusters: [{how, members: [(card, line, words)], norms, words_once,
    words_all, excerpt, links: [(a, b, score, how)]}], counts: {...}, boilerplate: {pattern: {...}}}."""
    counts = {"paragraphs": 0, "words": 0, "short": 0, "short_words": 0, "compared": 0, "compared_words": 0,
              "boilerplate": 0, "boilerplate_words": 0, "within_record_repeats": 0}
    boiler, classes, texts, source_of = {}, {}, {}, {}
    for r in sorted(current, key=lambda r: r["id"]):
        seen_here = set()
        for line, text, norm, n, fam, source in paragraphs_of[r["id"]]:
            counts["paragraphs"] += 1
            counts["words"] += n
            if fam:
                counts["boilerplate"] += 1
                counts["boilerplate_words"] += n
                b = boiler.setdefault(fam, {"paragraphs": 0, "words": 0, "cards": set(), "norms": {}})
                b["paragraphs"] += 1
                b["words"] += n
                b["cards"].add(r["id"])
                b["norms"][norm] = b["norms"].get(norm, 0) + 1
                continue
            if n < MIN_WORDS:
                counts["short"] += 1
                counts["short_words"] += n
                continue
            counts["compared"] += 1
            counts["compared_words"] += n
            if norm in seen_here:
                counts["within_record_repeats"] += 1
                continue
            seen_here.add(norm)
            classes.setdefault(norm, []).append((r["id"], line, n))
            texts.setdefault(norm, text)
            source_of.setdefault(norm, []).append(source)
    norms = sorted(classes)
    index = {n: i for i, n in enumerate(norms)}
    sh = [shingles(n) for n in norms]
    posting = {}
    for i, s in enumerate(sh):
        for h in s:
            posting.setdefault(h, []).append(i)
    shared = {}
    for h, ids in posting.items():
        if 1 < len(ids) <= MAX_POSTING:
            for x in range(len(ids)):
                for y in range(x + 1, len(ids)):
                    k = (ids[x], ids[y])
                    shared[k] = shared.get(k, 0) + 1
    sets, links = Sets(), []
    for (i, j), n in sorted(shared.items()):
        if n < 3:
            continue
        a, b = sh[i], sh[j]
        inter = len(a & b)
        jac = inter / len(a | b)
        small = min(len(a), len(b))
        cont = inter / small if small else 0.0
        cards_i = {c for c, _, _ in classes[norms[i]]}
        cards_j = {c for c, _, _ in classes[norms[j]]}
        if cards_i == cards_j and len(cards_i) == 1:
            continue                                            # two similar paragraphs of one card
        if jac >= NEAR:
            how = "near"
        elif cont >= CONTAINED and small >= 2 * MIN_WORDS:
            how = "contained"
        else:
            continue
        sets.join(i, j)
        links.append((i, j, round(jac, 3), how))
    groups = {}
    for i in range(len(norms)):
        groups.setdefault(sets.find(i), []).append(i)
    link_of = {}
    for i, j, score, how in links:
        link_of.setdefault(sets.find(i), []).append((i, j, score, how))
    clusters = []
    for root, ids in sorted(groups.items()):
        members = sorted(m for i in ids for m in classes[norms[i]])
        cards = sorted({m[0] for m in members})
        if len(cards) < 2:
            continue
        how = "same" if len(ids) == 1 else "near"
        longest = max(ids, key=lambda i: (len(norms[i].split()), norms[i]))
        flags = [s for i in ids for s in source_of[norms[i]]]
        clusters.append({
            "how": how, "members": members, "cards": cards,
            "text": "source lines" if all(flags) else "exposition" if not any(flags) else "mixed",
            "variants": len(ids),
            "norm_digests": sorted(md_digest(norms[i]) for i in ids),
            "words_all": sum(m[2] for m in members),
            "words_once": len(norms[longest].split()),
            "excerpt": md.excerpt(texts[norms[longest]], 0, 0, 200),
            "links": [(md_digest(norms[i]), md_digest(norms[j]), s, h) for i, j, s, h in
                      sorted(link_of.get(root, []))][:12],
            "min_score": min((s for _, _, s, _ in link_of.get(root, [])), default=1.0),
        })
    for fam, b in boiler.items():
        b["cards"] = len(b["cards"])
        b["distinct"] = len(b["norms"])
        b["repeated"] = sum(n for n in b["norms"].values() if n > 1)
        del b["norms"]
    counts["distinct_compared"] = len(norms)
    return {"clusters": clusters, "counts": counts, "boilerplate": boiler}


def md_digest(norm):
    return common.text_digest(norm, 12)
