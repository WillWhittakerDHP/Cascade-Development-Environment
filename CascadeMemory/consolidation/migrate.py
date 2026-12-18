#!/usr/bin/env python3
"""Execute the consolidation of copies in the successor tree (CE-36).

    migrate.py plan                      what would be merged, and what is left to judgment, from the current dump
    migrate.py run [-j N] [--label L]    plan, edit the tree, rebuild, repair, take back what does not build or
                                         changes a surviving declaration, and write ledger/<label>.json
    migrate.py verify BEFORE AFTER       compare two dumps: every declaration present in both has the same
                                         canonical digest

`--only FILES` restricts which files may lose a declaration.  `--touching-file LIST` (plan and run) keeps the merges
whose copy or survivor is in a listed file, together with every merge those are stated over; a run with it requires,
rebuilds and rewrites only the files that lose a declaration, the files that import them and what those import, and
leaves the rest of the tree unread.  It is what `consolidate.py` uses for a changed file and its dependents.

What one merge is.  The finder's canonical digest (families.py, variant B) is name-free and transitive: two
declarations have the same digest exactly when they are the same construction over the same constructions, or
the same statement.  For each digest with several members, one survives; every other member that lives in the
successor tree is deleted from its file, the file imports the survivor's module, and each file that used the
deleted name reaches the survivor through `open Survivor.Namespace (name)` or a rewritten qualified name.
Nothing is aliased, re-exported or wrapped.

Which member survives.  An adopted foundation member; otherwise the member whose file comes first in one fixed
order of the tree's files that respects imports (so a new import always points backwards and no cycle can
appear), among files of equal standing the one least like a copy (path markers) and most used from outside.

What is executed here and what is not.  Executed: members whose last name component equals the survivor's
(copies and versions), when the construction is not a coincidence of small shapes: size at least MIN_SIZE, or the
two files share at least MIN_SHARED such families.  Left to judgment and listed in the plan: members under another
name (a rename is a decision), duplicates inside one file, private-only families, small coincidences, and
members in a pinned historical copy (Inherited/, bridges/); a maintained subject's own file survives.  Pinned
material inside the tree (the `pinned` setting of tree.py, by default `Pinned/`) takes no part: a declaration in
it is never deleted and never a survivor, a merge whose caller is in it is left to judgment, and a run that
would nevertheless rewrite a pinned file stops before writing anything.

Safety.  After the edits every file that compiled before must compile; a file that does not is given the aliases
its errors ask for, and if it still fails the merges that touched it are taken back (to a fixpoint).  Then the
tree is dumped again and every surviving declaration must have the canonical digest it had before: a merge may
change which constant a statement names, never what it says.  A file whose declarations changed is taken back
too.  What was taken back is in the ledger with the error that stopped it.
"""
import argparse
import collections
import heapq
import json
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

DATA = tree.DATA
TREE_PREFIX = tree.TREE_PREFIX
PINNED_COPY = "also in pinned material of the tree (kept as it came)"
PINNED_CALLER = "a caller is in pinned material of the tree, which is never edited"
MIN_SIZE = 10
MIN_SHARED = 3
MIN_RENAME_THEOREM = 12
MIN_RENAME_DEF = 20
COPY_MARKS = ("copy", "critic", "probe", "excerpt", "revision", "judge", "recover", "scratch", "test")
IDENT = re.compile(r"(?<![\w.'»])[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")
PRIVATE = re.compile(r"^_private\..*?\.0\.")
STRUCTURAL = re.compile(r"^\s*(import|open|namespace|end|section|noncomputable section|universe|variable|set_option|"
                        r"attribute|local|scoped|export|public|private|protected|mutual|omit|include)\b")
OPEN_LIST = re.compile(r"^(\s*open\s+)(\S+)\s*\(([^()\n]*)\)(\s*(?:in)?\s*)$")
SKIP_LINE = re.compile(r"^\s*(import|namespace|end|section)\b")
UNKNOWN = re.compile(r"[Uu]nknown (?:identifier|constant)\W+([^\W\d][\w'!?.]*)")
UNKNOWN_NS = re.compile(r"[Uu]nknown namespace\W+([^\W\d][\w'!?.]*)")


def shown(name):
    return PRIVATE.sub("", name)


def last(name):
    return shown(name).rsplit(".", 1)[-1]


def rel_of(file):
    return file[len(TREE_PREFIX):] if file.startswith(TREE_PREFIX) else None


SAYS_COPY = re.compile(r"cop(?:y|ied|ies) (?:of|from|here)|verbatim|restate[sd]?\b|re-?declared|same (?:text|definition) as|"
                       r"mirrors?\b|duplicates?\b|transcri", re.I)
NAME_COPY = re.compile(r"(?i)(?:^|[._])\w*(?:copy|copied|verbatim|restated|excerpt|mirror)\w*(?:[._]|$)|Copy")
TICKED = re.compile(r"`([^`\s]+)`")


def says_copied_from(root, rels, names_in):
    """Pairs (file, source file): the file's own prose says a declaration of it is a copy of one in the source
    file (a docstring or the module header names the source's declaration, namespace or path beside a word such
    as `copy of`, `verbatim`, `restates`).  The source is then the original and comes first in the order."""
    relset = set(rels)
    by_stem = collections.defaultdict(set)
    for r in rels:
        by_stem[pathlib.PurePosixPath(r).name].add(r)
    out = collections.Counter()
    for rel in rels:
        if tree.outside(rel):
            continue
        text = (root / rel).read_text(encoding="utf-8")
        for m in re.finditer(r"/-[-!].*?-/", text, re.S):
            block = m.group(0)
            if not SAYS_COPY.search(block):
                continue
            for t in TICKED.findall(block):
                t = t.strip(".,;:()")
                srcs = set()
                if t.endswith(".lean"):
                    srcs = {t} & relset or (by_stem[pathlib.PurePosixPath(t).name] if len(by_stem[pathlib.PurePosixPath(t).name]) == 1 else set())
                else:
                    srcs = names_in.get(t, set())
                    if len(srcs) > 1:
                        srcs = set()
                for src in srcs:
                    if src != rel:
                        out[(rel, src)] += 1
    return out


def file_order(g, weight, copied=None):
    """One order of the tree's files in which every file comes after what it imports, and a file that says it
    copies from another comes after that one when the imports allow; among the ready files the least copy-like
    and most used first."""
    def prio(rel):
        low = rel.lower()
        return (sum(low.count(m) for m in COPY_MARKS) + (1 if rel.startswith("RECOVERIES/") else 0),
                -weight.get(rel, 0), rel)
    g = {r: set(d for d in ds if d in g) for r, ds in g.items()}
    if copied:
        up = closure_of(g)                               # what each file reaches by imports

        def reaches(a, b):                               # a depends on b through g as it now stands
            seen, todo = set(), [a]
            while todo:
                n = todo.pop()
                if n == b:
                    return True
                if n not in seen:
                    seen.add(n); todo.extend(g[n])
            return False
        for (rel, src), _ in sorted(copied.items(), key=lambda kv: (-kv[1], kv[0])):
            if rel in g and src in g and src not in up[rel] and not reaches(src, rel):
                g[rel].add(src)
    indeg = {r: len(g[r]) for r in g}
    rev = collections.defaultdict(list)
    for r in g:
        for d in g[r]:
            rev[d].append(r)
    heap = [(prio(r), r) for r in g if indeg[r] == 0]
    heapq.heapify(heap)
    order = {}
    while heap:
        _, r = heapq.heappop(heap)
        order[r] = len(order)
        for x in rev[r]:
            indeg[x] -= 1
            if indeg[x] == 0:
                heapq.heappush(heap, (prio(x), x))
    for r in g:                       # a cycle would leave files out; none exists, but stay total
        order.setdefault(r, len(order))
    return order


def closure_of(g):
    memo = {}

    def go(r):
        if r in memo:
            return memo[r]
        memo[r] = frozenset()
        acc = set()
        for d in g.get(r, ()):
            if d in g:
                acc.add(d)
                acc |= go(d)
        memo[r] = frozenset(acc)
        return memo[r]
    sys.setrecursionlimit(100000)
    return {r: go(r) for r in g}


class Plan:
    def __init__(self, dump, only=None, touching=None):
        import families
        self.only = only
        self.touching = touching
        self.an = an = families.Analysis(dump)
        self.pop = pop = an.pop
        D = pop.decls
        self.g, _, _ = tree.graph()
        weight = collections.Counter()
        for d in D:
            if pop.tier[d["unit"]] == "research" and an.top(d):
                rel = rel_of(pop.file[d["unit"]])
                weight[rel] += sum(1 for j in an.users[d["i"]] if D[j]["unit"] != d["unit"])
        names_in = collections.defaultdict(set)          # a declaration name or namespace -> the files declaring it
        for d in D:
            if pop.tier[d["unit"]] == "research" and an.top(d):
                rel = rel_of(pop.file[d["unit"]])
                parts = shown(d["name"]).split(".")
                for k in range(2, len(parts) + 1):
                    names_in[".".join(parts[:k])].add(rel)
                if len(parts) > 1:
                    names_in[".".join(parts[:-1])].add(rel)
        self.copied = says_copied_from(tree.ROOT, list(self.g), names_in)
        by_dig = collections.defaultdict(list)           # a name that calls itself a copy yields to its twin
        for d in D:
            if pop.tier[d["unit"]] == "research" and an.top(d) and d.get("range"):
                by_dig[an.B.dig[d["i"]]].append(d)
        for ds in by_dig.values():
            marked = [d for d in ds if NAME_COPY.search(shown(d["name"]))]
            plain = [d for d in ds if not NAME_COPY.search(shown(d["name"]))]
            for a in marked:
                for b in plain:
                    ra, rb = rel_of(pop.file[a["unit"]]), rel_of(pop.file[b["unit"]])
                    if ra != rb:
                        self.copied[(ra, rb)] += 1
        self.order = file_order(self.g, weight, self.copied)
        self.closure = closure_of(self.g)
        kinds = families.DEF_KINDS | {"theorem"}
        groups = collections.defaultdict(list)
        for d in D:
            if d["kind"] in kinds and an.top(d) and d.get("range"):
                groups[an.B.dig[d["i"]]].append(d["i"])
        self.groups = {k: v for k, v in groups.items() if len(v) > 1}
        self.skipped = collections.Counter()
        self.judgment = []
        kept = HERE / "ledger" / "kept.json"             # names a hand ledger keeps as a justified difference
        self.kept = {e["name"] for e in json.loads(kept.read_text())["kept"]} if kept.exists() else set()
        self._choose()

    def tier(self, i):
        return self.pop.tier[self.pop.decls[i]["unit"]]

    def corpus(self, i):
        return self.pop.file[self.pop.decls[i]["unit"]].startswith("CascadeMemory/Corpus/")

    def rel(self, i):
        return rel_of(self.pop.file[self.pop.decls[i]["unit"]])

    def size(self, d):
        return d["type"]["n"] + (d.get("value", {}).get("n", 0) if d["kind"] != "theorem" else 0) + \
            sum(c.get("n", 0) for c in d.get("ctors", []))

    def survivor(self, idxs):
        D = self.pop.decls
        cands = [i for i in idxs if not D[i]["private"]]
        if not cands:
            return None
        rank = {"foundation": 0, "maintained": 1, "research": 2}
        return min(cands, key=lambda i: (bool(self.an.sorry[i]), rank[self.tier(i)],
                                         self.order.get(self.rel(i), -1) if self.tier(i) == "research" else -1,
                                         self.pop.file[D[i]["unit"]], D[i]["range"][0], D[i]["name"]))

    def renamable(self, d):
        """A member under another name is merged when it is plainly the same mathematics: a theorem, or a
        function, predicate or type of some size.  Closed example values that happen to coincide are not."""
        import families
        what = families.what_kind(d)
        if what == "proof":
            return self.size(d) >= MIN_RENAME_THEOREM
        if what == "instance":
            return self.size(d) >= MIN_RENAME_THEOREM
        if what in ("function", "predicate", "type", "structure"):
            return self.size(d) >= MIN_RENAME_DEF and not self.closed_value(d)
        return False

    @staticmethod
    def closed_value(d):
        """A definition over fixed types only: no implicit argument and no universe parameter, so it is about
        one concrete situation (a function on `Fin 3`, a named example).  Two such values can coincide in files
        that have nothing to do with each other; the engine does not merge them under another name."""
        return "i" not in (d.get("binders") or "") and not d.get("levels")

    def _choose(self):
        D = self.pop.decls
        pairs = collections.Counter()
        cand = []
        surv_of = {}

        def note(dig, c, s, why):
            self.skipped[why] += 1
            self.judgment.append({"digest": dig, "why": why, "kind": D[c]["kind"], "size": self.size(D[c]),
                                  "copy": {"name": shown(D[c]["name"]), "file": self.pop.file[D[c]["unit"]]},
                                  "survivor": {"name": shown(D[s]["name"]), "file": self.pop.file[D[s]["unit"]]}})
        for dig, idxs in sorted(self.groups.items()):
            held = [i for i in idxs if self.tier(i) == "research" and tree.pinned(self.rel(i))]
            if held:
                # pinned material inside the tree (settings: pinned) is kept as it came: nothing in it is deleted,
                # and no caller is moved onto it, so it takes no part in a merge
                self.skipped[PINNED_COPY] += 1
                idxs = [i for i in idxs if i not in held]
                if len(idxs) < 2:
                    continue
            if any(self.tier(i) == "maintained" for i in idxs):
                # a maintained subject's own file (Corpus/) is where its mathematics lives, so it survives and
                # research files import it; a pinned copy of a research source (Inherited/, bridges/) is a
                # historical source, and no caller is moved onto it
                pinned = [i for i in idxs if self.tier(i) == "maintained" and not self.corpus(i)]
                if pinned and any(self.tier(i) == "research" for i in idxs):
                    self.skipped["also in a pinned historical copy (kept as history)"] += 1
                idxs = [i for i in idxs if i not in pinned]
                if len(idxs) < 2:
                    continue
            if not any(self.tier(i) == "research" for i in idxs):
                continue
            s = self.survivor(idxs)
            if s is None:
                self.skipped["private in every file"] += 1
                continue
            for c in idxs:
                surv_of[c] = s
                if c == s or self.tier(c) != "research":
                    continue
                if shown(D[c]["name"]) in self.kept:
                    note(dig, c, s, "recorded as a justified difference (ledger/kept.json)")
                    continue
                if any(self.tier(j) == "research" and tree.pinned(self.rel(j)) for j in self.an.users[c]):
                    note(dig, c, s, PINNED_CALLER)
                    continue
                same_file = D[c]["unit"] == D[s]["unit"]
                rename = last(D[c]["name"]) != last(D[s]["name"])
                if same_file and (D[c]["private"] != D[s]["private"] or D[s]["range"][0] > D[c]["range"][0]):
                    note(dig, c, s, "two names in one file, the kept one later or of other visibility")
                    continue
                if not same_file and self.tier(s) == "research" and self.order[self.rel(s)] >= self.order[self.rel(c)]:
                    note(dig, c, s, "survivor not earlier in the file order")
                    continue
                if (rename or same_file) and not self.renamable(D[c]):
                    note(dig, c, s, "another name, small or a closed example value")
                    continue
                if not rename and not same_file:
                    pairs[(D[c]["unit"], D[s]["unit"])] += 1
                cand.append((dig, c, s, rename, same_file))
        keep = []
        for dig, c, s, rename, same_file in cand:
            if not rename and not same_file and self.size(D[c]) < MIN_SIZE and pairs[(D[c]["unit"], D[s]["unit"])] < MIN_SHARED:
                note(dig, c, s, "small shape shared by unrelated files")
                continue
            keep.append((dig, c, s, rename, same_file))
        # a merge needs every copy it is stated over to be merged too, and a file cannot import a survivor's
        # module while it still declares, differently, a name that module's imports declare (diverged versions)
        merged = {c for _, c, _, _, _ in keep}
        by_unit = collections.defaultdict(list)
        for d in D:
            by_unit[d["unit"]].append(d)
        diverged = set()
        while True:
            drop = set()
            for dig, c, s, rename, same_file in keep:
                if c not in merged:
                    continue
                for x in self.an.uses[c]:
                    sx = surv_of.get(x)
                    if sx is not None and sx != x and x not in merged:
                        drop.add(c)
                        break
            targets = collections.defaultdict(set)
            for dig, c, s, rename, same_file in keep:
                if c in merged and c not in drop and not same_file:
                    targets[D[c]["unit"]] |= self.pop.closure[self.pop.unit_ids[D[s]["unit"]]]
            for unit, tg in targets.items():
                clash = False
                for d in by_unit[unit]:
                    if self.an.root[d["i"]] in merged or d["private"]:
                        continue
                    if any(j != d["i"] and D[j]["unit"] in tg for j in self.pop.by_name.get(d["name"], ())):
                        clash = True
                        break
                if clash:
                    diverged.add(unit)
                    drop |= {c for _, c, _, _, sf in keep if c in merged and D[c]["unit"] == unit and not sf}
            if not drop:
                break
            merged -= drop
        self.merges = []
        for dig, c, s, rename, same_file in keep:
            if c in merged:
                self.merges.append((dig, c, s, rename, same_file))
            elif D[c]["unit"] in diverged and not same_file:
                note(dig, c, s, "the two files declare one name differently (diverged versions)")
            else:
                note(dig, c, s, "stated over a copy that is not merged")
        if self.touching is not None:
            # the merges whose copy or survivor is in a file asked for, and every merge those are stated over
            planned = {m[1] for m in self.merges}
            pick = {m[1] for m in self.merges
                    if self.touching(self.rel(m[1])) or (self.tier(m[2]) == "research" and self.touching(self.rel(m[2])))}
            todo = list(pick)
            while todo:
                for x in self.an.uses[todo.pop()]:
                    if x in planned and x not in pick:
                        pick.add(x); todo.append(x)
            if len(pick) < len(self.merges):
                self.skipped["not touching the files asked for"] += len(self.merges) - len(pick)
            self.merges = [m for m in self.merges if m[1] in pick]
        # units: one per file that loses declarations; each deletion carries what its callers need
        if self.only is not None:
            for m in self.merges:
                if not self.only(self.rel(m[1])):
                    self.skipped["outside the files asked for"] += 1
            self.merges = [m for m in self.merges if self.only(self.rel(m[1]))]
        self.units = collections.defaultdict(lambda: {"dels": []})
        self.user_lines = collections.defaultdict(lambda: collections.defaultdict(list))   # file -> old last -> ranges
        self.planned = {c for _, c, _, _, _ in self.merges}
        children = collections.defaultdict(list)
        for d in D:
            r = self.an.root[d["i"]]
            if r != d["i"]:
                children[r].append(d["i"])
        for dig, c, s, rename, same_file in self.merges:
            rel = self.rel(c)
            dc, ds = D[c], D[s]
            old, new = shown(dc["name"]), shown(ds["name"])
            dl = {"digest": dig, "c": c, "s": s, "lines": [dc["range"][0], dc["range"][1]], "old": old,
                  "new": new, "kind": dc["kind"], "size": self.size(dc), "rename": rename,
                  "survivor_file": self.pop.file[ds["unit"]], "survivor_tier": self.tier(s),
                  "bare": {}, "users": {rel}, "import": None}
            for j in children[c]:
                co = shown(D[j]["name"])
                if co.startswith(old + "."):
                    cn = new + co[len(old):]
                    if cn in self.pop.by_name:
                        dl["bare"][co] = cn
            if not same_file:
                dl["import"] = tree.module_of(self.rel(s)) if self.tier(s) == "research" else ds["module"]
            for j in self.an.users[c]:
                if self.tier(j) == "research":
                    dl["users"].add(self.rel(j))
                    if rename and D[j].get("range"):
                        self.user_lines[self.rel(j)][old.rsplit(".", 1)[-1]].append((D[j]["range"][0], D[j]["range"][1]))
            self.units[rel]["dels"].append(dl)

    def close(self, off):
        """Taking a merge back takes back every merge stated over that copy."""
        while True:
            more = {dl["c"] for u in self.units.values() for dl in u["dels"]
                    if dl["c"] not in off and any(x in off for x in self.an.uses[dl["c"]] if x in self.planned)}
            if not more:
                return off
            off |= more

    def summary(self):
        D = self.pop.decls
        by_kind = collections.Counter(D[c]["kind"] for _, c, _, _, _ in self.merges)
        return {"groups_with_several_members": len(self.groups), "merges": len(self.merges),
                "files_losing_declarations": len(self.units), "by_kind": dict(by_kind),
                "survivor_tier": dict(collections.Counter(self.tier(s) for _, _, s, _, _ in self.merges)),
                "under_another_name": sum(1 for m in self.merges if m[3]),
                "inside_one_file": sum(1 for m in self.merges if m[4]),
                "left_to_judgment": dict(self.skipped)}


# -- rendering a file from its original text and the active merges

def strip_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def residual(text):
    return [ln for ln in strip_comments(text).splitlines() if ln.strip() and not STRUCTURAL.match(ln)]


def suffixes(name, least=1):
    parts = name.split(".")
    for k in range(least, len(parts) + 1):
        yield ".".join(parts[-k:])


class Render:
    def __init__(self, plan, originals):
        self.plan, self.orig = plan, originals
        self.extra = collections.defaultdict(dict)       # file -> alias asked for by a compile error
        self.drop_ns = collections.defaultdict(set)      # file -> namespaces that no longer exist

    def live(self, off):
        for urel, u in self.plan.units.items():
            for dl in u["dels"]:
                if dl["c"] not in off:
                    yield urel, dl

    def tables(self, rel, off):
        """(suffix index, full-name map) for one file."""
        suffix, full = collections.defaultdict(set), {}
        deps = self.plan.closure.get(rel, frozenset())
        for urel, dl in self.live(off):
            pairs = [(dl["old"], dl["new"])] + list(dl["bare"].items())
            if rel in dl["users"]:
                for sfx in suffixes(dl["old"]):
                    suffix[sfx].add(dl["new"])
                for old, new in dl["bare"].items():
                    for sfx in suffixes(old, least=2):
                        suffix[sfx].add(new)
            if urel == rel or urel in deps:
                for old, new in pairs:
                    if old != new:
                        full[old] = new
        return suffix, full

    def all_suffixes(self, rel, off):
        suffix = collections.defaultdict(set)
        deps = self.plan.closure.get(rel, frozenset())
        for urel, dl in self.live(off):
            if urel == rel or urel in deps:
                for old, new in [(dl["old"], dl["new"])] + list(dl["bare"].items()):
                    for sfx in suffixes(old):
                        suffix[sfx].add(new)
        return suffix

    def render(self, rel, off):
        """The file's text under the merges not taken back, or None when nothing of it is left."""
        plan = self.plan
        text = self.orig[rel]
        lines = text.split("\n")
        mine = [dl for dl in plan.units[rel]["dels"] if dl["c"] not in off] if rel in plan.units else []
        if mine:
            kill = set()
            for dl in mine:
                a, b = dl["lines"]
                kill.update(range(a, b + 1))
                k = a - 1                                   # `set_option … in` / `open … in` lines above belong to it
                while k >= 1 and re.search(r"\bin\s*$", lines[k - 1]) and not lines[k - 1].lstrip().startswith("--") \
                        and re.match(r"\s*(set_option|open|omit|include|variable)\b", lines[k - 1]):
                    kill.add(k)
                    k -= 1
            numbered = [(n, ln) for n, ln in enumerate(lines, 1) if n not in kill]
        else:
            numbered = list(enumerate(lines, 1))
        suffix, full = self.tables(rel, off)
        ranges = plan.user_lines.get(rel, {})
        here = [0]
        aliases = dict(self.extra.get(rel, {}))
        ambiguous = set()

        def swap(m):
            tok = m.group(0)
            parts = tok.split(".")
            for k in range(len(parts), 0, -1):
                p = ".".join(parts[:k])
                if p in full:
                    return full[p] + tok[len(p):]
                if p in suffix:
                    targets = suffix[p]
                    if len(targets) > 1:
                        ambiguous.add(p)
                        return tok
                    new = next(iter(targets))
                    if new == p:
                        return tok
                    if new.endswith("." + p):
                        aliases[p] = new
                        return tok
                    if k > 1 or any(a <= here[0] <= b for a, b in ranges.get(p, ())):
                        return new + tok[len(p):]
                    return tok
            return tok
        gone = set()                                     # every name this round deletes, with its dotted suffixes
        for _, dl in self.live(off):
            for old in [dl["old"]] + list(dl["bare"]):
                parts = old.split(".")
                gone.update(".".join(parts[k:]) for k in range(len(parts) - 1))
        for _, dl in self.live(off):                     # a survivor of the same full name is still there
            parts = dl["new"].split(".")
            gone.difference_update(".".join(parts[k:]) for k in range(len(parts) - 1))
        lines = []
        for n, ln in numbered:
            here[0] = n
            m = OPEN_LIST.match(ln)
            if m and gone:                               # `open NS (a b c)`: a name NS no longer declares goes
                keep = [x for x in m.group(3).split() if f"{m.group(2)}.{x}" not in gone]
                if len(keep) != len(m.group(3).split()):
                    if not keep:
                        continue
                    ln = f"{m.group(1)}{m.group(2)} ({' '.join(keep)}){m.group(4)}"
            lines.append(ln if not (suffix or full) or SKIP_LINE.match(ln) else IDENT.sub(swap, ln))
        drop = self.drop_ns.get(rel)
        if drop:
            out = []
            for ln in lines:
                m = re.match(r"^(\s*open\s+)([^()\n]*?)(\s+in)?\s*$", ln)
                if m and not ln.lstrip().startswith("--"):
                    names = [n for n in m.group(2).split() if n not in drop]
                    if len(names) != len(m.group(2).split()):
                        if not names:
                            continue
                        ln = m.group(1) + " ".join(names) + (m.group(3) or "")
                out.append(ln)
            lines = out
        head = []
        if mine:
            have = {n for _, _, n in tree.import_spans("\n".join(lines))}
            head += [f"import {m}" for m in sorted({dl["import"] for dl in mine if dl["import"]})
                     if m not in have and m != tree.module_of(rel)]
        opens = collections.defaultdict(list)
        for p, new in sorted(aliases.items()):
            ns = new[:-len(p) - 1]
            if ns:
                opens[ns].append(p)
        tail = [f"open {ns} ({' '.join(ps)})" for ns, ps in sorted(opens.items())]
        if head or tail:
            at = 0
            for n, ln in enumerate(lines):
                if ln.startswith("import "):
                    at = n + 1
            lines[at:at] = head + ([""] if tail and at else []) + tail + ([""] if tail else [])
        out = re.sub(r"\n{4,}", "\n\n\n", "\n".join(lines))
        if mine and not residual(out):
            return None, aliases, ambiguous
        return out, aliases, ambiguous


def write_tree(plan, rnd, off, rels=None):
    """Render the tree under the merges not taken back.  Returns per-file aliases and the files removed."""
    gone, aliases, amb = {}, {}, {}
    todo = rels if rels is not None else sorted(rnd.orig)
    texts = {}
    for rel in todo:
        out, al, am = rnd.render(rel, off)
        texts[rel] = out
        if al:
            aliases[rel] = al
        if am:
            amb[rel] = sorted(am)
    # a file with nothing left: its importers import what it imported
    emptied = {rel for rel, out in texts.items() if out is None}
    if emptied:
        for rel in emptied:
            base = [n for _, _, n in tree.import_spans(rnd.orig[rel])]
            gone[rel] = sorted(set(base) | {dl["import"] for dl in plan.units[rel]["dels"]
                                            if dl["c"] not in off and dl["import"]})
    return texts, aliases, amb, gone


def apply_gone(texts, gone, all_texts):
    """Replace `import <emptied module>` by that module's imports, everywhere."""
    mods = {tree.module_of(rel): rel for rel in gone}
    changed = {}
    for rel, text in all_texts.items():
        if text is None:
            continue
        lines = text.split("\n")
        out, hit = [], False
        present = {ln.split()[1] for ln in lines if ln.startswith("import ") and len(ln.split()) > 1}
        for ln in lines:
            parts = ln.split()
            if ln.startswith("import ") and len(parts) > 1 and parts[1] in mods:
                hit = True
                todo, seen = list(gone[mods[parts[1]]]), set()
                while todo:
                    m = todo.pop()
                    if m in seen:
                        continue
                    seen.add(m)
                    if m in mods:
                        todo += gone[mods[m]]
                    elif m not in present and m != tree.module_of(rel):
                        out.append(f"import {m}")
                        present.add(m)
                continue
            out.append(ln)
        if hit:
            changed[rel] = "\n".join(out)
    return changed


def flush(plan, rnd, off):
    texts, aliases, amb, gone = write_tree(plan, rnd, off)
    live = {rel: t for rel, t in texts.items()}
    if gone:
        live.update(apply_gone(texts, gone, live))
    held = sorted(rel for rel, text in live.items() if tree.pinned(rel) and (
        text is None or not (tree.ROOT / rel).exists() or (tree.ROOT / rel).read_text(encoding="utf-8") != text))
    if held:                                             # the plan leaves pinned files out; nothing is written if not
        raise SystemExit("refusing to edit pinned material of the tree (settings: pinned): " + ", ".join(held[:8]))
    for rel, text in live.items():
        path = tree.ROOT / rel
        if text is None:
            if path.exists():
                path.unlink()
        else:
            if not path.exists() or path.read_text(encoding="utf-8") != text:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
    return aliases, amb, gone


def build(jobs, out, expect_build, edit=None):
    """Rebuild the tree; with `edit` (the files a scoped run can rewrite) only those that still exist and what
    they import."""
    if edit is None:
        return tree.build(out=out, jobs=jobs, quiet=True, expect_build=expect_build)
    here = set(tree.files())
    only = sorted(rel for rel in edit if rel in here) or sorted(here)[:1]   # a build always renews the receipt
    return tree.build(out=out, jobs=jobs, quiet=True, expect_build=expect_build, only=only) if only else {}


def scope_of(plan):
    """What a run of `plan` can rewrite (the files losing a declaration and every file that imports one), and that
    together with what those files import: the part of the tree such a run needs built."""
    importers = collections.defaultdict(set)
    for rel, deps in plan.g.items():
        for d in deps:
            importers[d].add(rel)
    edit, todo = set(plan.units), list(plan.units)
    while todo:
        for rel in importers.get(todo.pop(), ()):
            if rel not in edit:
                edit.add(rel); todo.append(rel)
    return edit, edit | {d for rel in edit for d in plan.closure.get(rel, ())}


def digests(dump):
    import importlib
    import families
    importlib.reload(families)
    an = families.Analysis(dump)
    out = {}
    for d in an.pop.decls:
        if an.pop.tier[d["unit"]] == "research" and an.top(d):
            out[(an.pop.file[d["unit"]], d["name"])] = an.B.dig[d["i"]]
    return out


def run_dump(jobs, expect_build):
    p = subprocess.run([sys.executable, str(HERE / "finder.py"), "dump", "-j", str(jobs), "--expect-build", expect_build],
                       capture_output=True, text=True)
    if p.returncode:
        raise SystemExit("finder.py dump failed:\n" + p.stdout[-3000:] + p.stderr[-3000:])
    return p.stdout.strip().splitlines()[-1:] if p.stdout.strip() else []


def file_filter(names, listing):
    if not names and not listing:
        return None
    names = list(names or [])
    if listing:
        names += [ln.strip() for ln in pathlib.Path(listing).read_text().splitlines() if ln.strip()]
    names = [n[len(TREE_PREFIX):] if n.startswith(TREE_PREFIX) else n for n in names]
    exact = {n for n in names if n.endswith(".lean")}
    prefixes = tuple(n for n in names if not n.endswith(".lean"))
    return lambda rel: rel in exact or (bool(prefixes) and rel.startswith(prefixes))


def only_filter(a):
    return file_filter(a.only, a.only_file)


def touching_filter(a):
    return file_filter(None, a.touching_file)


def cmd_plan(a):
    plan = Plan(DATA / "dump", only_filter(a), touching_filter(a))
    print(json.dumps(plan.summary(), indent=1))
    out = DATA / "migrate"
    out.mkdir(parents=True, exist_ok=True)
    (out / "judgment.json").write_text(json.dumps(plan.judgment, indent=1, sort_keys=True))
    (out / "plan.json").write_text(json.dumps(
        {rel: [{k: (sorted(v) if isinstance(v, set) else v) for k, v in dl.items() if k not in ("c", "s")}
               for dl in u["dels"]] for rel, u in sorted(plan.units.items())}, indent=1, sort_keys=True))
    return 0


def cmd_run(a):
    out = tree.OUT
    _, _, foundation, _ = tree.lean_env(a.expect_build)
    expect_build = foundation["build_id"]
    build0, status0 = tree.checked_build(out=out, foundation=foundation)
    dump_dir = DATA / "dump"
    input_dump = tree.read_json(dump_dir / "INDEX.json")
    if input_dump.get("build") != build0:
        raise SystemExit("migration requires a current, complete tree build and matching finder dump")
    git_status = subprocess.run(["git", "status", "--porcelain", "--", str(tree.ROOT)], capture_output=True, text=True,
                                cwd=tree.REPO)
    if (git_status.returncode or git_status.stdout.strip()) and not a.dirty:
        raise SystemExit("Git cannot confirm a clean successor tree; checkpoint and confirm its working state "
                         "before passing --dirty (Git metadata may be outside the Lab job)")
    before = digests(dump_dir)
    plan = Plan(dump_dir, only_filter(a), touching_filter(a))
    print("plan:", json.dumps(plan.summary()), flush=True)
    # a run restricted with --touching-file rewrites, requires and rebuilds only its own part of the tree
    edit, scope = scope_of(plan) if plan.touching is not None else (None, None)
    need = [rel for rel in tree.files() if scope is None or rel in scope]
    if any(status0.get(rel, {}).get("state") is None for rel in need):
        raise SystemExit("migration requires a current, complete tree build and matching finder dump")
    ok0 = {rel for rel, row in status0.items() if row.get("ok") and (scope is None or rel in scope)}
    originals = {rel: (tree.ROOT / rel).read_text(encoding="utf-8") for rel in tree.files()
                 if edit is None or rel in edit}
    rnd = Render(plan, originals)
    off = set()
    why_off = {}
    log = []
    D = plan.pop.decls
    all_dels = [(urel, dl) for urel, u in plan.units.items() for dl in u["dels"]]

    def touching(rel):
        """Live merges with an edit in this file: its own deletions and the deleted names it used; failing those,
        every live merge among its imports."""
        got = [dl for urel, dl in all_dels if dl["c"] not in off and (urel == rel or rel in dl["users"])]
        if got:
            return got
        deps = plan.closure.get(rel, frozenset())
        return [dl for urel, dl in all_dels if dl["c"] not in off and urel in deps]

    def take_back(rel, errors, why):
        """Prefer the merges an error names; otherwise every merge touching the file."""
        cands = touching(rel)
        words = set()
        for e in errors:
            for tok in IDENT.findall(str(e.get("data", ""))):
                words.add(tok)
                words.add(tok.rsplit(".", 1)[-1])
        named = [dl for dl in cands if dl["old"] in words or dl["new"] in words
                 or dl["old"].rsplit(".", 1)[-1] in words or dl["new"].rsplit(".", 1)[-1] in words]
        for dl in (named or cands):
            off.add(dl["c"])
            why_off.setdefault(dl["c"], why)
        return len(named or cands)

    stuck = collections.Counter()
    for it in range(a.rounds):
        plan.close(off)
        aliases, amb, gone = flush(plan, rnd, off)
        status = build(a.j, out, expect_build, edit)
        bad = sorted(rel for rel in ok0 if rel in status and status[rel].get("state") == "failed")
        live_n = sum(1 for _, dl in all_dels if dl["c"] not in off)
        print(f"round {it}: live merges {live_n}, removed files {len(gone)}, failing {len(bad)}", flush=True)
        if not bad:
            break
        fixed_any = False
        if it < a.repair:
            for rel in bad:
                sfx = rnd.all_suffixes(rel, off)
                for e in status[rel].get("errors", []):
                    for name in UNKNOWN.findall(e.get("data", "")):
                        name = name.rstrip(".")
                        parts = name.split(".")
                        for k in range(len(parts), 0, -1):
                            p = ".".join(parts[:k])
                            if p in sfx and len(sfx[p]) == 1:
                                new = next(iter(sfx[p]))
                                if new.endswith("." + p) and rnd.extra[rel].get(p) != new and aliases.get(rel, {}).get(p) != new:
                                    rnd.extra[rel][p] = new
                                    fixed_any = True
                                break
                    for ns in UNKNOWN_NS.findall(e.get("data", "")):
                        ns = ns.rstrip(".")
                        if ns not in rnd.drop_ns[rel]:
                            rnd.drop_ns[rel].add(ns)
                            fixed_any = True
        if fixed_any:
            log.append({"round": it, "repair": True, "failing": len(bad)})
            continue
        for rel in bad:
            errs = status[rel].get("errors") or [{}]
            err = errs[0]
            why = {"file": rel, "line": (err.get("pos") or {}).get("line"), "error": str(err.get("data", ""))[:500]}
            stuck[rel] += 1
            if stuck[rel] > 3:                       # naming the culprit did not help: everything touching the file
                for dl in touching(rel):
                    off.add(dl["c"]); why_off.setdefault(dl["c"], why)
            elif not take_back(rel, errs, why):
                raise SystemExit(f"{rel} fails and no merge touches it: {why}")
        log.append({"round": it, "repair": False, "failing": len(bad), "live": live_n})
    else:
        raise SystemExit("did not converge; the tree is left as last written")

    # every surviving declaration says what it said
    for it in range(6):
        run_dump(a.j, expect_build)
        after = digests(DATA / "dump")
        changed = sorted({k[0] for k in after if k in before and before[k] != after[k]})
        print(f"verify {it}: declarations after {len(after)}, files with a changed declaration {len(changed)}", flush=True)
        if not changed:
            break
        for file in changed:
            rel = rel_of(file)
            names = [k[1] for k in after if k[0] == file and k in before and before[k] != after[k]]
            why = {"file": rel, "error": "a surviving declaration changed: " + ", ".join(names[:5])}
            for dl in touching(rel):
                off.add(dl["c"]); why_off.setdefault(dl["c"], why)
        plan.close(off)
        aliases, amb, gone = flush(plan, rnd, off)
        status = build(a.j, out, expect_build, edit)
        bad = sorted(rel for rel in ok0 if rel in status and status[rel].get("state") == "failed")
        for rel in bad:
            errs = status[rel].get("errors") or [{}]
            why = {"file": rel, "error": str(errs[0].get("data", ""))[:500]}
            for dl in touching(rel):
                off.add(dl["c"]); why_off.setdefault(dl["c"], why)
    else:
        raise SystemExit("digests did not settle; the tree is left as last written")

    # ledger
    fams = collections.defaultdict(lambda: {"deleted": [], "taken_back": []})
    for urel, dl in sorted(all_dels, key=lambda x: (x[0], x[1]["lines"])):
        f = fams[dl["digest"]]
        f["kind"] = dl["kind"]; f["size"] = dl["size"]
        f["survivor"] = {"name": dl["new"], "file": dl["survivor_file"], "tier": dl["survivor_tier"]}
        row = {"name": dl["old"], "file": TREE_PREFIX + urel, "lines": dl["lines"]}
        if dl["c"] in off:
            f["taken_back"].append(dict(row, why=why_off.get(dl["c"], {"error": "stated over a merge that was taken back"})))
        else:
            f["deleted"].append(dict(row, users=sorted(dl["users"] - {urel})))
    deleted_names = sum(len(f["deleted"]) for f in fams.values())
    lingering = [{"file": urel, "name": dl["old"]} for urel, dl in all_dels
                 if dl["c"] not in off and (TREE_PREFIX + urel, D[dl["c"]]["name"]) in after]
    ok1 = {rel for rel, row in status.items() if row.get("ok")}
    callers = collections.Counter()
    for urel, dl in all_dels:
        if dl["c"] not in off:
            for r in dl["users"]:
                callers[r] += 1
    ledger = {
        "schema": "CASCADE-CONSOLIDATION-LEDGER-2",
        "label": a.label,
        "scope": None if scope is None else {"files_required": len(need), "files_rewritable": len(edit)},
        "evidence": {"build_before": build0, "build_after": tree.read_json(out / "BUILD.json")},
        "what": "copies, versions and renamed copies merged into one declaration; callers reach the survivor by `open … (name)` or a rewritten name",
        "plan": plan.summary(),
        "result": {"declarations_deleted": deleted_names,
                   "families_merged": sum(1 for f in fams.values() if f["deleted"]),
                   "families_taken_back": sum(1 for f in fams.values() if f["taken_back"] and not f["deleted"]),
                   "merges_taken_back": len(off),
                   "files_losing_declarations": len({urel for urel, dl in all_dels if dl["c"] not in off}),
                   "files_with_migrated_callers": len(callers),
                   "files_removed": sorted(gone),
                   "deleted_names_still_declared": lingering,
                   "build_before": {"ok": len(ok0), "of": len(status0) if scope is None else len(need)},
                   "build_after": {"ok": len(ok1), "of": len(status), "removed": len(gone)},
                   "previously_ok_now_not": sorted(rel for rel in ok0 if rel not in ok1 and rel not in gone),
                   "declarations_compared": sum(1 for k in after if k in before),
                   "declarations_changed": 0},
        "aliases": {rel: al for rel, al in sorted(aliases.items())},
        "ambiguous_names": amb,
        "families": [dict(digest=dig, **f) for dig, f in sorted(fams.items())],
        "left_to_judgment": plan.judgment,
        "log": log,
    }
    led = HERE / "ledger"
    led.mkdir(exist_ok=True)
    (led / f"{a.label}.json").write_text(json.dumps(ledger, indent=1, sort_keys=True) + "\n")
    print(json.dumps(ledger["result"], indent=1))
    return 0


def cmd_verify(a):
    b, c = digests(pathlib.Path(a.before)), digests(pathlib.Path(a.after))
    changed = sorted(k for k in c if k in b and b[k] != c[k])
    print(json.dumps({"before": len(b), "after": len(c), "in_both": sum(1 for k in c if k in b),
                      "changed": len(changed), "first": changed[:20]}, indent=1))
    return 1 if changed else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    pp = sub.add_parser("plan")
    rp = sub.add_parser("run")
    for q in (pp, rp):
        q.add_argument("--only", nargs="*", help="only delete from these files or path prefixes of the tree")
        q.add_argument("--only-file", help="a file listing them, one per line")
        q.add_argument("--touching-file", help="a file listing tree files, one per line: keep the merges whose copy or "
                       "survivor is in one of them and the merges those are stated over; a run then reads, rebuilds "
                       "and rewrites only that part of the tree")
    rp.add_argument("-j", type=int, default=4)
    rp.add_argument("--expect-build", help="assert the workspace's exact build ID")
    rp.add_argument("--label", required=True)
    rp.add_argument("--rounds", type=int, default=14)
    rp.add_argument("--repair", type=int, default=4, help="rounds in which compile errors may add aliases")
    rp.add_argument("--dirty", action="store_true")
    vp = sub.add_parser("verify"); vp.add_argument("before"); vp.add_argument("after")
    a = ap.parse_args(argv)
    return {"plan": cmd_plan, "run": cmd_run, "verify": cmd_verify}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
