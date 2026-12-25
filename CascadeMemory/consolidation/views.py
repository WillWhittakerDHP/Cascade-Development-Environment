#!/usr/bin/env python3
"""The generated reference views: how the corpus reads, from facts.py alone.

    views.py build [--facts DIR] [--out DIR]      write every view and VIEWS.json
    views.py check DIR [--facts DIR]              regenerate and refuse any difference, a hand edit included
    views.py show NAME [--full] [--group DEF]     one development, to standard output

    landscape.md            every development in a few lines: counts, central constructions, strongest links
    landscape-extended.md   the same with the signatures of the central constructions and every link
    landscape.json          the compact entries one by one with a digest each, so a reader is sent only what changed
    developments/N.md       one development within a budget: definitions, headline statements, limits, open statements
    developments/N.full.md  the same without the budget
    developments/N.groups.json   for each of its constructions, the statements about it in full
    atlas.json              the same corpus as a map: its modules, what each rests on, and where each is drawn
    open.md                 every open statement with its state and what bears on it

A development is a first-level area of the module tree, the adopted foundation's modules and the corpus's together.
Nothing here is written by hand and nothing chooses by opinion: a central construction is one that many declarations of
its development name; each statement of the form `… ↔ …` is named beside the construction it concerns, whether or not
anything uses it; and a headline statement is one used from another development, one that nothing uses, a limit or
an open statement.  The same facts and settings (views.json) give the same bytes."""
import argparse
import hashlib
import json
import math
import pathlib
import re
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent
SCHEMA = "CASCADE-VIEWS-1"
SETTINGS = HERE / "views.json"
DEFS = ("definition", "abbrev", "structure", "inductive", "opaque", "axiom", "instance")
TYPES = ("structure", "inductive", "opaque", "axiom")
ROLE_WORDS = ("limit", "separation", "obstruction", "characterization", "equivalence", "bridge")


def sha(b):
    return hashlib.sha256(b if isinstance(b, bytes) else b.encode()).hexdigest()


def one_line(text, n=None):
    text = re.sub(r"\s+", " ", text or "").strip()
    first = re.split(r"(?<=[.;])\s", text)[0]
    if n and len(first) > n:
        first = first[:n].rsplit(" ", 1)[0] + "…"
    return first


def plural(n, word):
    return f"{n} {word}" + ("" if n == 1 else "s")


class Corpus:
    def __init__(self, facts_dir, cfg):
        d = pathlib.Path(facts_dir)
        self.cfg, self._arranged = cfg, {}
        self.rows = {}
        with (d / "facts.jsonl").open(encoding="utf-8") as f:
            for line in f:
                r = json.loads(line)
                self.rows.setdefault(r["name"], r)
        self.wanted = json.loads((d / "wanted.json").read_text(encoding="utf-8"))
        self.meta = json.loads((d / "FACTS.json").read_text(encoding="utf-8"))
        self.uses = {n: r["refs"]["statement"] + r["refs"]["proof"] for n, r in self.rows.items()}
        self.users = {}
        for n, xs in self.uses.items():
            for x in xs:
                self.users.setdefault(x, []).append(n)
        self.dev, self.aside = {}, {}
        for n, r in self.rows.items():
            area = area_of(r["module"])
            if area in cfg["not_mathematics"]:
                self.aside.setdefault(area, []).append(n)
            else:
                self.dev.setdefault(area, []).append(n)
        self.home = {n: a for a, ns in self.dev.items() for n in ns}
        self.links = {a: {} for a in self.dev}              # a rests on b: how many references
        for n, xs in self.uses.items():
            a = self.home.get(n)
            for x in xs:
                b = self.home.get(x)
                if a and b and a != b:
                    self.links[a][b] = self.links[a].get(b, 0) + 1
        self.back = {a: {} for a in self.dev}
        for a, bs in self.links.items():
            for b, k in bs.items():
                self.back[b][a] = k

    def counts(self, area):
        c = {"definitions": 0, "theorems": 0, "conditional": 0, "limits": 0, "open": 0, "adopted": 0}
        for n in self.dev[area]:
            r = self.rows[n]
            c["adopted"] += r["tier"] == "foundation"
            if r["kind"] == "wanted":
                c["open"] += self.wanted[n]["state"] in ("open", "undecided")
            elif r["kind"] == "theorem":
                c["theorems"] += 1
                c["conditional"] += bool(r.get("assumes"))
                c["limits"] += "limit" in r.get("roles", ())
            else:
                c["definitions"] += 1
        return c

    def central(self, area, k=None):
        """The development's constructions, those named by most of its declarations first and its examples last."""
        got = []
        for n in self.dev[area]:
            r = self.rows[n]
            if r["kind"] in DEFS and r["kind"] != "instance" and not r.get("private"):
                got.append((example(r), -len(self.users.get(n, ())), n))
        got.sort()
        return [n for *_, n in got[:k]]

    def headline(self, area):
        """name -> why it is shown in full: the statements read first."""
        out = {}
        for n in self.dev[area]:
            r = self.rows[n]
            if r["kind"] != "theorem" or r.get("private"):
                continue
            away = {self.home[u] for u in self.users.get(n, ()) if self.home.get(u) not in (None, area)}
            if "limit" in r.get("roles", ()):
                out[n] = (0, example(r), r.get("form") == "not", -len(away), "limit")
            elif away:
                out[n] = (1, False, False, -len(away), "used in " + ", ".join(sorted(away)[:3])
                          + (f" and {len(away) - 3} more" if len(away) > 3 else ""))
            elif not self.users.get(n):
                out[n] = (2, example(r), False, -r["size"][1], "used by nothing else here")
        return out


    def about(self, construction):
        """Every theorem whose statement names the construction, wherever it lives, its own development's first."""
        a = self.home.get(construction)
        ns = [n for n in self.users.get(construction, ()) if self.rows[n]["kind"] == "theorem" and n in self.home
              and construction in self.rows[n]["refs"]["statement"]]
        return sorted(set(ns), key=lambda n: (self.home[n] != a, self.home[n], self.rows[n]["module"], self.rows[n]["line"] or 0, n))

    def arranged(self, area):
        """(its declarations in reading order, the headline ones, construction -> the statements about it)."""
        if area not in self._arranged:
            order = sorted(self.dev[area], key=lambda n: (self.rows[n]["module"] or "", self.rows[n]["line"] or 0, n))
            groups = {}
            for n in order:
                if self.rows[n]["kind"] == "theorem":
                    groups.setdefault(concerns(self, area, n), []).append(n)
            self._arranged[area] = order, self.headline(area), groups
        return self._arranged[area]


def area_of(module):
    parts = [p for p in (module or "").split(".") if p not in ("CascadeMemory", "Cascade")]
    return parts[0] if parts else "Cascade"


def short(name, area=None):
    """A name without the library root, and without its development when that is given."""
    x = name.removeprefix("Cascade.")
    return x.removeprefix(area + ".") if area else x


def example(r):
    """Whether a declaration works an example: its module or namespace says so (the corpus's `Examples` areas)."""
    return "Examples" in (r["module"] or "").split(".") or "Examples" in r["name"].split(".")


def signature(r):
    """How it reads, without its universe names and without its own name repeated on every constructor."""
    sig = re.sub(r"^(\S+?)\.\{[^}]*\}", r"\1", r.get("sig") or r["name"])
    if r.get("value"):
        sig += " :=\n  " + r["value"].replace("\n", "\n  ")
    for p in r.get("parts") or ():
        p = re.sub(r"^(\S+?)\.\{[^}]*\}", r"\1", p.removeprefix(r["name"] + "."))
        sig += "\n  | " + p.replace("\n", "\n    ")
    return sig


def standing(c, r):
    """What a statement's standing is, in a few words; nothing for an ordinary established result."""
    out = []
    if r["tier"] == "foundation":
        out.append("adopted")
    out += [x for x in r.get("roles", ()) if x in ROLE_WORDS]
    if r["kind"] == "theorem" and r["established"] != "proved":
        out.append("NOT PROVED")
    for w in r.get("assumes", ()):
        out.append(f"assumes {short(w)} ({c.wanted[w]['state']})")
    return ", ".join(out)


def links_line(c, area, k=None):
    def part(d):
        rows = sorted(d.items(), key=lambda x: (-x[1], x[0]))
        text = ", ".join(f"{b} {n}" for b, n in rows[:k])
        return text + (f" (+{len(rows) - k})" if k and len(rows) > k else "")
    out = []
    if c.links[area]:
        out.append("rests on " + part(c.links[area]))
    if c.back[area]:
        out.append("used by " + part(c.back[area]))
    return "; ".join(out)


def counts_line(c, area):
    k = c.counts(area)
    out = [plural(k["definitions"], "definition"), plural(k["theorems"], "theorem")]
    if k["conditional"]:
        out.append(f"{k['conditional']} conditional")
    if k["limits"]:
        out.append(plural(k["limits"], "limit"))
    if k["open"]:
        out.append(f"{k['open']} open")
    if k["adopted"]:
        out.append(f"{k['adopted']} adopted")
    return ", ".join(out)


def aside_line(c):
    return ("Not listed: " + ", ".join(f"{a} ({len(ns)})" for a, ns in sorted(c.aside.items())) + "; these hold controls, "
            "history and tools, not maintained mathematics.\n") if c.aside else ""


def glossary(c, names, n):
    out = []
    for x in sorted(names):
        r = c.rows[x]
        if r["kind"] in TYPES and r.get("doc"):
            out.append(f"{short(x)}: {one_line(r['doc'], n)}")
    return out


def parts(c, area):
    """The names of a development's parts, the second level of the module tree, those with most declarations first."""
    size = {}
    for n in c.dev[area]:
        p = [x for x in c.rows[n]["module"].split(".") if x not in ("CascadeMemory", "Cascade")][1:2]
        if p:
            size[p[0]] = size.get(p[0], 0) + 1
    return [re.sub(r"(?<=[a-z])(?=[A-Z])", " ", p) for p, _ in sorted(size.items(), key=lambda x: (-x[1], x[0]))]


def adopted_only(c, area):
    return all(c.rows[n]["tier"] == "foundation" for n in c.dev[area])


def landscape(c):
    """The compact entries: area -> text."""
    out = {}
    for a in sorted(c.dev):
        k = c.counts(a)["open"]
        out[a] = (f"**{a}**" + (f" ({k} open)" if k else "") + (": " + ", ".join(parts(c, a)) if parts(c, a) else "")
                  + (" (adopted foundation only)" if adopted_only(c, a) else ""))
    return out


COMPACT_HOW = ("Each entry is a development: a first-level area of the module tree, the adopted foundation and the research "
               "corpus together. After it, the names of its parts, largest first. `development(name)` opens one; "
               '`landscape(detail="extended")` adds its main constructions, what it rests on and what uses it; '
               '`search_theorems(match="words")` takes a question in ordinary words.\n')
HOW = ("Each entry is a development: a first-level area of the module tree, the adopted foundation and the research "
       "corpus together. Its constructions are those most of it is stated with. Numbers beside a development are "
       "references between the two. `development(name)` opens one; `inspect_definition(name)` opens a declaration.\n")


def landscape_md(c, entries):
    adopted = [a for a in sorted(entries) if adopted_only(c, a)]
    return ("# Landscape\n\n" + COMPACT_HOW + aside_line(c) + "\n"
            + "\n".join(f"- {t}" for a, t in sorted(entries.items()) if a not in adopted) + "\n"
            + (f"- Adopted foundation only: {', '.join(adopted)}\n" if adopted else ""))


def landscape_extended(c):
    out = ["# Landscape, extended\n", HOW + aside_line(c)]
    for a in sorted(c.dev):
        out.append(f"## {a}\n\n{counts_line(c, a)}. {links_line(c, a)}\n")
        cen = c.central(a, c.cfg["landscape_extended_central"])
        out.append("```lean\n" + "\n".join(c.rows[x].get("sig") or x for x in cen) + "\n```\n")
        gl = glossary(c, c.dev[a], c.cfg["gloss_chars"])
        if gl:
            out.append("\n".join(f"- {g}" for g in gl) + "\n")
    return "\n".join(out)


def concerns(c, area, n):
    """The construction a lemma is about: of those its statement names here, the least used one."""
    here = [x for x in c.rows[n]["refs"]["statement"] if c.home.get(x) == area and c.rows[x]["kind"] in DEFS
            and c.rows[x]["kind"] != "instance"]
    return min(here, key=lambda x: (len(c.users.get(x, ())), x)) if here else None


def iff(r):
    """Whether a theorem says exactly when something holds, outside the examples."""
    return r["kind"] == "theorem" and not r.get("private") and not example(r) and " ↔ " in (r.get("sig") or "")


def development(c, area, budget=None, group=None):
    """One development as text. `budget` in characters: what does not fit is named and counted, never dropped
    silently. `group`: only the statements about one construction, in full."""
    rows = c.rows
    order, head, groups = c.arranged(area)

    def entry(n, why=None):
        r = rows[n]
        note = "; ".join(x for x in (standing(c, r), why if why != "limit" else None) if x)
        doc = one_line(r.get("doc"), 200) if r["kind"] != "theorem" else ""
        w = [short(x, area) for x in r["refs"]["statement"] if x in rows and r["name"] in rows[x].get("witness_for", ())]
        if w:
            note += ("; " if note else "") + "witness " + ", ".join(w[:4])
        comment = " · ".join(x for x in (note, doc) if x)
        return (f"-- {comment}\n" if comment else "") + signature(r)

    if group is not None:
        if c.home.get(group) != area:
            return None
        ns = [group] + groups.get(group, [])
        text = f"# {area}: {short(group, area)}\n\n```lean\n" + "\n\n".join(entry(n) for n in ns) + "\n```\n"
        also = [n for n in c.about(group) if n not in ns]
        return text + (f"\nAlso stated with it ({len(also)}): " + ", ".join(short(n, area) for n in also) + ".\n" if also else "")

    out = [f"# {area}\n\n{counts_line(c, area)}. {links_line(c, area)}\n"]
    used = len(out[0])
    left = {}

    def section(title, items, share):
        """As many whole entries as fit in `share` of what remains; the rest by name."""
        nonlocal used
        if not items:
            return
        room = None if budget is None else (budget - used) * share
        body, rest, size = [], [], 0
        for n, why in items:
            e = entry(n, why)
            if room is not None and size + len(e) + 2 > room:
                rest.append(n)
                continue
            size += len(e) + 2
            body.append(e)
        text = f"## {title}\n\n" + ("```lean\n" + "\n\n".join(body) + "\n```\n" if body else "")
        if rest:
            left[title] = len(rest)
            tail, k = [], 0
            for n in rest:
                k += len(short(n, area)) + 2
                if budget is not None and k > max(400, budget * 0.03):
                    break
                tail.append(short(n, area))
            more = len(rest) - len(tail)
            text += f"\nAlso, by name: {', '.join(tail)}" + (f" and {more} more" if more else "") + ".\n"
        used += len(text)
        out.append(text)

    wanted = [(n, None) for n in order if rows[n]["kind"] == "wanted"]
    if wanted:
        text = "## Statements without a proof here\n\n" + "\n".join(open_entry(c, n) for n, _ in wanted) + "\n"
        out.append(text)
        used += len(text)
    central = {n: i for i, n in enumerate(c.central(area))}
    defs = [(n, None) for n in order if rows[n]["kind"] in DEFS and rows[n]["kind"] != "instance" and not rows[n].get("private")]
    if budget is not None:
        defs.sort(key=lambda x: central[x[0]])
    section("Constructions", defs, 0.45)
    # Each "if and only if" once, beside the least used construction it names here: a final characterization is used by
    # nothing, so no count of uses would ever bring it forward.
    said = lambda n: bool(set(rows[n].get("roles", ())) & {"characterization", "equivalence", "bridge"})
    exact = {g: sorted((n for n in ns if iff(rows[n]) and n not in head or iff(rows[n]) and head[n][0] == 2),
                       key=lambda n: (not said(n), rows[n]["size"][0], n)) for g, ns in groups.items() if g}
    lines, room = [], None if budget is None else budget * 0.14
    for g in sorted((g for g in exact if exact[g]), key=lambda g: (not said(exact[g][0]), central.get(g, len(central)), g)):
        show = exact[g] if budget is None else exact[g][:2]
        line = f"- {short(g, area)}: " + ", ".join(short(n, area) for n in show) + (" …" if len(show) < len(exact[g]) else "")
        if room is not None and len(line) + 1 > room:
            break
        room = None if room is None else room - len(line) - 1
        lines.append(line)
    if lines:
        n = sum(1 for g in exact if exact[g]) - len(lines)
        text = ("## Exactly when\n\nTheorems of the form `… ↔ …`, by the construction they concern.\n\n" + "\n".join(lines)
                + (f"\n- and for {n} more constructions" if n else "") + "\n")
        used += len(text)
        out.append(text)
    ranked = sorted(head, key=lambda n: (head[n][:4], n))
    lim = [(n, None) for n in ranked if head[n][0] == 0]
    section("Limits", lim, 0.35)
    section("Results used elsewhere", [(n, head[n][4]) for n in ranked if head[n][0] == 1], 0.55)
    section("Results nothing here rests on", [(n, None) for n in ranked if head[n][0] == 2], 0.8)
    rest = {g: [n for n in ns if n not in head] for g, ns in groups.items()}
    lines = []
    for g, ns in sorted(rest.items(), key=lambda x: (-len(x[1]), str(x[0]))):
        if ns:
            show = ns if budget is None else ns[:6]
            lines.append(f"- {short(g, area) if g else 'other'} ({len(ns)}): " + ", ".join(short(n, area) for n in show)
                         + (" …" if len(show) < len(ns) else ""))
    if lines:
        out.append("## Other lemmas, by the construction they concern\n\n" + "\n".join(lines) + "\n")
    if budget is not None:
        text = "\n".join(out)
        if len(text) > budget * 1.1:                        # the lemma lists are what may still run over
            out[-1] = ("## Other lemmas\n\n" + ", ".join(f"{short(g, area) if g else 'other'} {len(ns)}" for g, ns in
                       sorted(rest.items(), key=lambda x: (-len(x[1]), str(x[0]))) if ns)[:int(budget * 0.06)] + "\n")
        out.append("`detail=\"full\"` gives everything here; `group=\"<construction>\"` gives the statements about one.\n")
    return "\n".join(out)


def open_entry(c, n):
    w = c.wanted[n]
    text = f"- `{short(n)}` ({w['state']}): {re.sub(chr(10) + ' *', ' ', w['statement'])}"
    for rel, words in (("settled_by", "settled by"), ("assumes", "assumed by"), ("assumes_not", "its negation assumed by"),
                       ("conditional", "holds under further hypotheses"), ("conditional_not", "fails under further hypotheses"),
                       ("equivalent", "equivalent to"), ("equivalent_not", "its negation equivalent to"),
                       ("dischargeable", "the hypothesis may now be discharged in")):
        if w.get(rel):
            text += f"\n  - {words}: " + ", ".join(short(x) for x in w[rel])
    if w["state"] == "refuted" and w["assumes"]:
        text += "\n  - Results that assume it stay valid; this route to their conclusions is closed."
    return text


def open_md(c):
    out = ["# Statements without a proof here\n", f"{len(c.wanted)} constants of type `Cascade.Wanted`. Some are theorems of the literature, as their docstrings say. Only a proof or a refutation in the corpus settles one here.\n"]
    for state in ("open", "undecided", "proved", "refuted"):
        ns = sorted(n for n, w in c.wanted.items() if w["state"] == state)
        if ns:
            out.append(f"## {state.capitalize()}\n\n" + "\n".join(open_entry(c, n) for n in ns) + "\n")
    return "\n".join(out)


# -- the map

def spiral(k, spacing):
    """The k-th place of a sunflower: even density, no direction favoured, the same every time."""
    r, t = spacing * math.sqrt(k + 0.5), k * math.pi * (3 - math.sqrt(5))
    return r * math.cos(t), r * math.sin(t)


def places(sizes, links, rounds=240):
    """A centre for each development's disc: linked ones drawn together, none overlapping. Starts from a spiral in
    size order and takes a fixed number of steps, so the same facts give the same map."""
    names = sorted(sizes, key=lambda a: (-sizes[a], a))
    rad = {a: math.sqrt(sizes[a]) + 1 for a in names}
    step = 1.6 * math.sqrt(sum(r * r for r in rad.values()) / max(1, len(names)))
    pos = {a: list(spiral(i, step)) for i, a in enumerate(names)}
    pull = {}
    for a, bs in links.items():
        for b, k in bs.items():
            pull[tuple(sorted((a, b)))] = pull.get(tuple(sorted((a, b))), 0) + k
    for n in range(rounds):
        heat = 0.06 * (1 - n / rounds)
        for (a, b), k in sorted(pull.items()):
            dx, dy = pos[b][0] - pos[a][0], pos[b][1] - pos[a][1]
            f = heat * min(1.0, math.log1p(k) / 8)
            for x, s in ((a, f), (b, -f)):
                pos[x][0] += s * dx * rad[a if x == b else b] / (rad[a] + rad[b])
                pos[x][1] += s * dy * rad[a if x == b else b] / (rad[a] + rad[b])
        for _ in range(3 if n < rounds - 1 else 60):                      # the last step only separates
            moved = False
            for i, a in enumerate(names):
                for b in names[i + 1:]:
                    dx, dy = pos[b][0] - pos[a][0], pos[b][1] - pos[a][1]
                    d, want = math.hypot(dx, dy) or 1e-6, (rad[a] + rad[b]) * 1.12
                    if d < want:
                        push = (want - d) / 2 / d
                        pos[a][0] -= dx * push; pos[a][1] -= dy * push
                        pos[b][0] += dx * push; pos[b][1] += dy * push
                        moved = True
            if not moved:
                break
    return pos, rad


def atlas(c):
    """Modules as the Atlas page draws them: `cards` (a place each), `arcs` (what rests on what), one neighbourhood per
    development. The page needs no more; the statements are read from the facts when a module is opened."""
    at, per = {}, {}
    for a in sorted(c.dev):
        for n in c.dev[a]:
            at[n] = c.rows[n]["module"]
            per.setdefault((a, at[n]), []).append(n)
    mods = sorted(per)
    ix = {m: i for i, (_, m) in enumerate(mods)}
    refs, touched = {}, set()
    for n, m in at.items():
        for x in c.uses[n]:
            if at.get(x, m) != m:
                refs[m, at[x]] = refs.get((m, at[x]), 0) + 1
                touched |= {m, at[x]}
    size = {a: sum(1 for d, _ in mods if d == a) for a in c.dev}
    pos, rad = places(size, c.links)
    # within a development, the modules most rested on are at its centre
    weight = {m: sum(k for (_, b), k in refs.items() if b == m) for _, m in mods}
    where = {}
    for a in size:
        for k, m in enumerate(sorted((m for d, m in mods if d == a), key=lambda m: (-weight[m], m))):
            dx, dy = spiral(k, 1.0)
            where[m] = pos[a][0] + dx, pos[a][1] + dy
    areas = sorted(size)
    cards, bridges = [], {}
    for a, m in mods:
        rows = [c.rows[n] for n in per[a, m]]
        main = [short(n, a) for n in sorted((r["name"] for r in rows if r["kind"] in DEFS and r["kind"] != "instance"),
                                            key=lambda n: (-len(c.users.get(n, ())), n))[:8]]
        still = [r["name"] for r in rows if r["kind"] == "wanted" and c.wanted[r["name"]]["state"] in ("open", "undecided")]
        cards.append({"id": m, "t": m.split(".", 1)[-1].replace(".", " · "), "k": "adopted" if rows[0]["tier"] == "foundation"
                      else "research", "g": None, "s": "open" if still else None, "v": "", "f": None, "o": None, "c": [f"{a} development", *main],
                      "x": round(where[m][0], 2), "y": round(where[m][1], 2), "n": areas.index(a),
                      "declarations": len(rows)})
    dev = {m: a for a, m in mods}
    for (m, b), k in refs.items():
        x, y = sorted((areas.index(dev[m]), areas.index(dev[b])))
        if x != y:
            bridges[x, y] = bridges.get((x, y), 0) + k
    return {"schema": "cascade.atlas-corpus/1",
            "counts": {"cards": len(mods), "relations": len(refs), "neighbourhoods": len(areas),
                       "isolated": sum(1 for _, m in mods if m not in touched), "declarations": len(at)},
            "cards": cards,
            "arcs": [[ix[m], ix[b], "rests on", {"references": k}] for (m, b), k in sorted(refs.items())],
            "neighbourhoods": [{"label": a, "size": size[a], "x": round(pos[a][0], 2), "y": round(pos[a][1], 2),
                                "r": round(rad[a], 2), "isolated": False} for a in areas],
            "bridges": [[x, y, k] for (x, y), k in sorted(bridges.items())],
            "reading": "Every module of the adopted foundation and the research corpus, in its development. An arc says that "
                       "declarations of the first module name declarations of the second, and how often."}


def render(facts_dir, settings=SETTINGS):
    """name -> text of every view."""
    cfg = json.loads(pathlib.Path(settings).read_text(encoding="utf-8"))
    c = Corpus(facts_dir, cfg)
    entries = landscape(c)
    files = {"landscape.md": landscape_md(c, entries), "landscape-extended.md": landscape_extended(c), "open.md": open_md(c),
             "atlas.json": json.dumps(atlas(c), ensure_ascii=False, separators=(",", ":"), sort_keys=True) + "\n",
             "landscape.json": json.dumps({a: {"text": t, "digest": sha(t)[:16]} for a, t in sorted(entries.items())},
                                          ensure_ascii=False, indent=1, sort_keys=True) + "\n"}
    for a in sorted(c.dev):
        files[f"developments/{a}.md"] = development(c, a, budget=int(cfg["development_tokens"] * cfg["chars_per_token"]))
        files[f"developments/{a}.full.md"] = development(c, a)
        files[f"developments/{a}.groups.json"] = json.dumps(
            {g: development(c, a, group=g) for g in sorted(c.dev[a]) if c.rows[g]["kind"] in DEFS}, ensure_ascii=False,
            indent=0, sort_keys=True) + "\n"
    meta = {"schema": SCHEMA, "facts": {n: sha((pathlib.Path(facts_dir) / n).read_bytes()) for n in ("facts.jsonl", "wanted.json")},
            "settings": sha(pathlib.Path(settings).read_bytes()), "generator": sha(pathlib.Path(__file__).read_bytes()),
            "developments": sorted(c.dev), "characters": {n: len(t) for n, t in sorted(files.items())},
            "files": {n: sha(t) for n, t in sorted(files.items())}}
    files["VIEWS.json"] = json.dumps(meta, indent=1, sort_keys=True) + "\n"
    return files


def build(facts_dir, out, settings=SETTINGS, log=print):
    out = pathlib.Path(out)
    if out.exists():
        shutil.rmtree(out)
    files = render(facts_dir, settings)
    for name, text in files.items():
        (out / name).parent.mkdir(parents=True, exist_ok=True)
        (out / name).write_text(text, encoding="utf-8")
    meta = json.loads(files["VIEWS.json"])
    log(json.dumps({"views": len(files), "developments": len(meta["developments"]),
                    "landscape": meta["characters"]["landscape.md"], "extended": meta["characters"]["landscape-extended.md"]}))
    return meta


def check(directory, facts_dir, settings=SETTINGS):
    """Every way the views in `directory` differ from what the facts give now."""
    d, want = pathlib.Path(directory), render(facts_dir, settings)
    have = {p.relative_to(d).as_posix() for p in d.rglob("*") if p.is_file()}
    bad = [f"{n} is missing" for n in sorted(set(want) - have)]
    bad += [f"{n} is not a generated view" for n in sorted(have - set(want))]
    bad += [f"{n} is not what the facts give" for n in sorted(have & set(want))
            if (d / n).read_bytes() != want[n].encode("utf-8")]
    return bad


def main(argv=None):
    import tree
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b, k, s = sub.add_parser("build"), sub.add_parser("check"), sub.add_parser("show")
    for x in (b, k, s):
        x.add_argument("--facts", default=str(tree.DATA / "facts"))
    b.add_argument("--out", default=str(tree.DATA / "views"))
    k.add_argument("dir")
    s.add_argument("name")
    s.add_argument("--full", action="store_true")
    s.add_argument("--group")
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(a.facts, a.out)
        return 0
    if a.cmd == "check":
        bad = check(a.dir, a.facts)
        print("\n".join(bad[:40]) or "every view is what the facts give")
        return 1 if bad else 0
    cfg = json.loads(SETTINGS.read_text(encoding="utf-8"))
    c = Corpus(a.facts, cfg)
    if a.name not in c.dev:
        print(f"no development {a.name}; there are: {', '.join(sorted(c.dev))}")
        return 1
    print(development(c, a.name, None if a.full else int(cfg["development_tokens"] * cfg["chars_per_token"]), a.group))
    return 0


if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
    sys.exit(main())
