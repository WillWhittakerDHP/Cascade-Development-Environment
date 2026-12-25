#!/usr/bin/env python3
"""Execute the consolidation of copies in the corpus.

    migrate.py plan                      what would be merged, and what is left to judgment, from the current dump
    migrate.py run [-j N] [--label L]    plan, edit the tree, rebuild, repair, take back what does not build or
                                         changes a surviving declaration; what it did goes to the data
                                         directory, migrate/runs/<label>.json
    migrate.py verify BEFORE AFTER       compare two dumps: every declaration present in both has the same
                                         canonical digest
    migrate.py rename|move ...           rename declarations and namespaces, relocate modules: the same
                                         arguments as `relocate.py` (plan, apply, verify, plan-check, final-names)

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
members in a pinned copy; a maintained file outside the tree survives.

Safety.  After the edits every file that compiled before must compile; a file that does not is given the aliases
its errors ask for, and if it still fails the merges that touched it are taken back (to a fixpoint).  Then the
tree is dumped again and every surviving declaration must have the canonical digest it had before: a merge may
change which constant a statement names, never what it says.  A file whose declarations changed is taken back
too.  What was taken back is in the run's record with the error that stopped it.
"""
import argparse
import collections
import heapq
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

DATA = tree.DATA
RUNS = DATA / "migrate" / "runs"
TREE_PREFIX = tree.TREE_PREFIX
MIN_SIZE = 10
MIN_SHARED = 3
# Proof-dependency leads.  A theorem copy whose proof uses a different set of constants from its
# survivor's may be an independent argument worth keeping.  The sets are compared by canonical identity (a constant
# and its copies count as one; proof-internal auxiliaries are left out), and a merge is listed as a lead when the two
# sets differ in at least LEAD_MIN_DIFFERENT constants and their Jaccard distance |A △ B| / |A ∪ B| is at least
# LEAD_DISTANCE.  A lead does not block the merge: it is reported in the plan (`proof_leads`) for a person to read.
LEAD_MIN_DIFFERENT = 2
LEAD_DISTANCE = 0.5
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
AMBIGUOUS = re.compile(r"Ambiguous term\s+([^\W\d][\w'!?.]*)")
DECL_HEAD = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                       r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+([^\s:({\[]+)")
TRIAL_MESSAGES = 40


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
        self._choose()

    def tier(self, i):
        return self.pop.tier[self.pop.decls[i]["unit"]]

    def find(self, rel, written):
        """The top-level declaration of a tree file that a declaration head `written` names (namespaces as written
        in the file are not known, so the longest name ending in it wins; none when several fit equally)."""
        if rel is None or written is None:
            return None
        rel = rel_of(rel) if rel.startswith(TREE_PREFIX) else rel
        D = self.pop.decls
        fits = [d for d in D if self.pop.tier[d["unit"]] == "research" and rel_of(self.pop.file[d["unit"]]) == rel
                and self.an.top(d) and (shown(d["name"]) == written or shown(d["name"]).endswith("." + written))]
        if len(fits) == 1:
            return fits[0]["i"]
        exact = [d for d in fits if shown(d["name"]) == written]
        return exact[0]["i"] if len(exact) == 1 else None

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

    def attrs_differ(self, c, s):
        """The consumer-relevant attributes (facts v2 `attrs`) in which a copy and its survivor differ: such members
        are not duplicates to merge silently (a proof may work only because the copy is `@[simp]`).
        CASCADE_CONSOLIDATION_INJECT_IGNORE_ATTRS=1 turns the check off, only so that tests can inject that bad plan."""
        if os.environ.get("CASCADE_CONSOLIDATION_INJECT_IGNORE_ATTRS") == "1":
            return []
        a, b = self.pop.decls[c].get("attrs"), self.pop.decls[s].get("attrs")
        if not a or not b:
            return []
        return [k for k in ("simp", "instance", "inst_prio", "reducibility", "ext") if a.get(k) != b.get(k)]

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
            if any(self.tier(i) == "maintained" for i in idxs):
                # a maintained subject's own file (Corpus/) is where its mathematics lives, so it survives and
                # research files import it; no caller is moved onto a maintained file outside the tree
                outside = [i for i in idxs if self.tier(i) == "maintained" and not self.corpus(i)]
                if outside and any(self.tier(i) == "research" for i in idxs):
                    self.skipped["also in a maintained file outside the tree"] += 1
                idxs = [i for i in idxs if i not in outside]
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
                same_file = D[c]["unit"] == D[s]["unit"]
                rename = last(D[c]["name"]) != last(D[s]["name"])
                if same_file and (D[c]["private"] != D[s]["private"] or D[s]["range"][0] > D[c]["range"][0]):
                    note(dig, c, s, "two names in one file, the kept one later or of other visibility")
                    continue
                if not same_file and self.tier(s) == "research" and self.order[self.rel(s)] >= self.order[self.rel(c)]:
                    note(dig, c, s, "survivor not earlier in the file order")
                    continue
                differ = self.attrs_differ(c, s)
                if differ:
                    note(dig, c, s, "the members differ in attributes consumers' proofs use (" + ", ".join(differ) + ")")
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
        # an authored declaration written under a merged declaration's name (`Slot.inst` beside `Slot`) is a fact of
        # its own: merged with it, or the merge is refused, never left behind to shadow the
        # survivor's name or lose its dot-notation home
        under = collections.defaultdict(list)
        for _, c, _, _, _ in keep:
            head = shown(D[c]["name"]) + "."
            under[c] = [d["i"] for d in by_unit[D[c]["unit"]]
                        if d["i"] != c and self.an.top(d) and shown(d["name"]).startswith(head)]
        stranded = {}
        diverged = set()
        while True:
            drop = set()
            for _, c, _, _, _ in keep:
                if c in merged:
                    left = [j for j in under[c] if j not in merged]
                    if left:
                        drop.add(c)
                        stranded.setdefault(c, [shown(D[j]["name"]) for j in left])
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
            elif c in stranded:
                note(dig, c, s, "an authored declaration under its name is not merged, and would be left behind")
                self.judgment[-1]["stranded"] = stranded[c][:8]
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
            lead = self.proof_lead(dc, ds)
            if lead:
                dl["proof_lead"] = lead
            if not same_file:
                dl["import"] = tree.module_of(self.rel(s)) if self.tier(s) == "research" else ds["module"]
            for j in self.an.users[c]:
                if self.tier(j) == "research":
                    dl["users"].add(self.rel(j))
                    if rename and D[j].get("range"):
                        self.user_lines[self.rel(j)][old.rsplit(".", 1)[-1]].append((D[j]["range"][0], D[j]["range"][1]))
            self.units[rel]["dels"].append(dl)

    def proof_lead(self, dc, ds):
        """When a theorem copy's proof rests on significantly different constants from its survivor's (see
        LEAD_MIN_DIFFERENT and LEAD_DISTANCE): what each proof uses that the other does not, and the distance."""
        if dc["kind"] != "theorem" or "value" not in dc or "value" not in ds:
            return None

        def deps(d):
            out = {}
            for x in d["value"].get("c", ()):
                if x == d["name"] or x.startswith(d["name"] + ".") or "._proof_" in x or ".match_" in x:
                    continue
                out.setdefault(self.an.B.const(x, d["unit"]), x)
            return out
        a, b = deps(dc), deps(ds)
        diff, union = set(a) ^ set(b), set(a) | set(b)
        if len(diff) < LEAD_MIN_DIFFERENT or not union or len(diff) / len(union) < LEAD_DISTANCE:
            return None
        return {"distance": round(len(diff) / len(union), 2), "different": len(diff),
                "only_copy": sorted(shown(a[k]) for k in set(a) - set(b))[:12],
                "only_survivor": sorted(shown(b[k]) for k in set(b) - set(a))[:12]}

    def close(self, off, why=None):
        """Taking a merge back takes back every merge stated over that copy; `why` gets each one's predecessor."""
        D = self.pop.decls
        while True:
            more = {}
            for u in self.units.values():
                for dl in u["dels"]:
                    if dl["c"] in off:
                        continue
                    pred = next((x for x in sorted(self.an.uses[dl["c"]]) if x in self.planned and x in off), None)
                    if pred is not None:
                        more[dl["c"]] = pred
            if not more:
                return off
            for c, pred in more.items():
                if why is not None:
                    why.setdefault(c, {"kind": "dependent", "predecessor": shown(D[pred]["name"]),
                                       "error": "stated over a merge that was taken back: " + shown(D[pred]["name"])})
            off |= set(more)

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
        self.qualify = collections.defaultdict(dict)     # file -> bare name written in full (an alias was ambiguous)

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
        full.update(self.qualify.get(rel, {}))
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


def facts(dump, an=None):
    """(file, name) -> the facts a withdrawal rests on, for every research declaration: canonical digest, statement
    and value digests (a changed proof changes the value), attributes, and instance status."""
    import families
    an = an or families.Analysis(dump)
    out = {}
    for d in an.pop.decls:
        if an.pop.tier[d["unit"]] != "research":
            continue
        out[(an.pop.file[d["unit"]], d["name"])] = [an.B.dig[d["i"]], (d.get("type") or {}).get("d"),
                                                     (d.get("value") or {}).get("d"), d.get("attrs"), d["kind"]]
    return out


def basis_digest(fx, names, tools, build_id):
    """One digest of the named declarations' facts (missing ones count as missing), and of the names that could
    shadow them in their files, the tools and the build."""
    import hashlib
    files = {f for f, _ in names}
    lasts = {n.rsplit(".", 1)[-1] for _, n in names}
    shadows = sorted([f, n] for (f, n) in fx if f in files and n.rsplit(".", 1)[-1] in lasts)
    body = json.dumps({"facts": [[f, n, fx.get((f, n))] for f, n in names], "shadows": shadows,
                       "tools": tools, "build": build_id}, sort_keys=True)
    return hashlib.sha256(body.encode()).hexdigest()


BASIS_TOOLS = ("migrate.py", "tree.py", "families.py", "finder.py")


def basis_now(basis, fx, build_id):
    """Whether what a withdrawal rests on is as it was: (True, None), (False, what changed), or (None, why it cannot
    be told)."""
    if not (basis or {}).get("digest"):
        return None, "recorded without the inputs it rested on"
    tools = {n: tree.file_sha(HERE / n) for n in BASIS_TOOLS}
    if basis["digest"] == basis_digest(fx(), [tuple(x) for x in basis.get("names", [])], tools, build_id):
        return True, None
    why = [w for w, same in (("the foundation build", basis.get("build") == build_id),
                             ("the engine", basis.get("tools") == tools)) if not same]
    return False, " and ".join(why) + " changed" if why else "a declaration it rested on changed"


def all_messages(rel, setup, out, timeout=900):
    """Every message Lean gives for one tree file against the current build (None when it could not run)."""
    env, paths, _, project = setup
    env = dict(env, LEAN_PATH=os.pathsep.join([str(out), *map(str, paths)]))
    try:
        p = subprocess.run(["lean", "--json", f"--root={tree.module_root(tree.ROOT, rel)}", str((tree.ROOT / rel).resolve())],
                           cwd=project, env=env, capture_output=True, text=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired):
        return None
    msgs = []
    for line in (p.stdout + p.stderr).splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            if line.strip():
                msgs.append({"severity": "error" if p.returncode else "information", "data": line[:2000], "pos": None})
            continue
        if isinstance(m, dict) and "severity" in m:
            msgs.append({"severity": m["severity"], "data": str(m.get("data", ""))[:2000], "pos": m.get("pos"),
                         "endPos": m.get("endPos"), "kind": m.get("kind")})
    return msgs


def merge_sigma(A, B, run):
    """σ for a round's merges, as one entry: each deleted copy to its family's survivor, and each declaration
    generated under a deleted copy (an instance from `deriving`, a constructor-index lemma; whatever the dump's `own`
    puts under it) to the same name under the survivor when B has one.  Modules come from the facts, not from file
    paths.  Generated children that B does not have stay out of σ: the comparison then reports them."""
    def module(F, name):
        js = F.by_name.get(name) or ()
        return F.decls[js[0]]["module"] if len(js) == 1 else None
    pairs = {}
    for f in run.get("families", ()):
        s = (f.get("survivor") or {}).get("name")
        for d in f.get("deleted", ()):
            if s:
                pairs[d["name"]] = s
    decls = [{"old": o, "new": n, "old_module": module(A, o), "new_module": module(B, n)} for o, n in sorted(pairs.items())]
    top = {}

    def root(d, seen=()):
        p = d.get("parent")
        if d.get("own") == "authored" or not p or p in seen:
            return d["name"]
        js = A.by_name.get(p) or ()
        return root(A.decls[js[0]], seen + (p,)) if len(js) == 1 else p
    for d in A.decls:
        if d["name"] in pairs or d.get("private") or d.get("own") == "authored":
            continue
        r = root(d)
        if r not in pairs:
            continue
        c, s = d["name"], pairs[r]
        ns_r, ns_s = r.rpartition(".")[0], s.rpartition(".")[0]
        if c.startswith(r + "."):
            cand = s + c[len(r):]
        elif ns_r and c.startswith(ns_r + "."):
            cand = (ns_s + "." if ns_s else "") + c[len(ns_r) + 1:]
        else:
            continue
        if module(B, cand) is not None and cand not in top:
            top[c] = cand
            decls.append({"old": c, "new": cand, "old_module": d["module"], "new_module": module(B, cand),
                          "generated_under": r})
    return {"kind": "merge", "id": "round-" + str(run.get("label")), "mapping": {"declarations": decls}}, pairs


def certify(before, after, run, config=None, skip_modules=()):
    """The round's merges as σ (`merge_sigma`), and the comparison engine's verdict on the dumps before and after
    under it (preservation under the intended renaming, for merges).  Certified when every declaration
    before is M0 or M1 under σ, attributes unchanged, no axiom gained (one lost is recorded), nothing is unresolved, and every declaration after
    is σ of one before (two only when it is a survivor its copies were merged into).  A digest match cannot do
    this: a reference that now reaches a different constant of the same structure (a shadowing alias, a substituted
    survivor) is equal by digest and differs under σ.  `run` is what `migrate.py run` wrote, or its path.
    `skip_modules` are modules declared as history (negative_controls.json), meant to stop compiling: their
    declarations are counted as excluded, not compared."""
    import compare
    doc = run if isinstance(run, dict) else json.loads(pathlib.Path(run).read_text(encoding="utf-8"))
    A, B = compare.as_facts(before), compare.as_facts(after)
    entry, pairs = merge_sigma(A, B, doc)
    cfg = {"proposals": "off", "records": "all"}
    cfg.update(config or {})
    res = compare.compare(A, B, [entry], cfg, operation="certify_merges")
    out = {"schema": "CASCADE-MERGE-CERTIFICATE-1", "execution": res["execution"], "certified": False,
           "sigma": {"merges": len(pairs), "generated": len(entry["mapping"]["declarations"]) - len(pairs)},
           "classes": {}, "problems": {}, "tools": res["inputs"].get("tools"), "key": res["inputs"].get("key")}
    if res["execution"]["status"] != "completed":
        out["problems"]["the comparison did not complete"] = [str(res["execution"].get("reason"))]
        out["problem_count"] = 1
        return out
    problems = collections.defaultdict(list)
    classes = collections.Counter()
    fewer = []
    skip = set(skip_modules)
    skipped = {d["name"] for F in (A, B) for d in F.decls if d["module"] in skip}
    out["excluded_as_history"] = len(skipped)
    for rec in res.get("records", []):
        if rec["name"] in skipped:
            continue
        if rec.get("status") == "unresolved":
            problems["unresolved: " + str((rec.get("reason") or {}).get("kind"))].append(rec["name"])
            continue
        cls = rec.get("class")
        classes[cls] += 1
        if cls not in ("M0", "M1"):
            problems[f"{cls} ({rec.get('accounting') or 'changed'})"].append(rec["name"])
            continue
        for key, what in (("attributes", "attributes differ under σ"), ("computability", "computability changed"),
                          ("proposed", "mapping not in σ")):
            if rec.get(key):
                problems[what].append(rec["name"])
        # a copy merged into a survivor whose proof needs fewer axioms, and the copy's users with it, lose axioms:
        # that is recorded, not refused.  An axiom gained is refused.
        ax = rec.get("axioms") or {}
        if ax.get("added"):
            problems["axioms added under σ"].append(rec["name"])
        elif ax.get("removed"):
            fewer.append(rec["name"])
        if rec.get("local") not in (None, "same"):
            problems["structure differs under σ"].append(rec["name"])
    survivors = set(pairs.values())
    sources = res["_internal"]["sources"]
    regenerated = []

    def accounted(j, depth=0):
        """An equation lemma or splitter Lean generates on demand where a consumer first unfolds a matcher is
        accounted with its parent, through its parent's parents: one of the survivors, or another declaration σ
        reaches."""
        if sources[j]:
            return True
        pj = B.by_name.get(B.decls[j].get("parent")) or ()
        return depth < 8 and compare.is_artifact(B.decls[j]) and len(pj) == 1 and accounted(pj[0], depth + 1)
    for j, src in enumerate(sources):
        name = B.decls[j]["name"]
        if name in skipped:
            continue
        if not src:
            if accounted(j):
                regenerated.append(name)
                continue
            problems["added by the round (σ of nothing before)"].append(name)
        elif len(src) > 1 and name not in survivors and not any(
                (A.decls[i].get("own") != "authored") for i in src):
            problems["two declarations before map to one that is no survivor"].append(name)
    out["classes"] = dict(classes)
    out["regenerated_on_demand"] = len(regenerated)
    out["fewer_axioms"] = sorted(fewer)[:20]
    out["problems"] = {k: sorted(v)[:20] for k, v in sorted(problems.items())}
    out["problem_count"] = sum(len(v) for v in problems.values())
    out["certified"] = not problems
    return out


def failing_decl(text, line):
    """The declaration of the rendered text that holds `line`: its name as written, and its text."""
    lines = text.split("\n")
    for k in range(min(line, len(lines)) - 1, -1, -1):
        m = DECL_HEAD.match(lines[k])
        if m:
            end = k + 1
            while end < len(lines) and not DECL_HEAD.match(lines[end]):
                end += 1
            return m.group(1), "\n".join(lines[k:end])
    return None, ""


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
    before_facts = facts(dump_dir)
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
        """Withdraw the live merges the failing declarations depend on.  An error's position
        is mapped to the declaration in the rendered text that holds it; that declaration's recorded dependencies, and
        nothing else, are intersected with the live merges.  Names printed in the message (hypotheses of a goal
        display, the arguments of an ambiguous term) and bound names in its text establish nothing.  When no error can be
        placed, every merge touching the file is withdrawn as precautionary."""
        cands = touching(rel)
        by_c = {dl["c"]: dl for dl in cands}
        text = (tree.ROOT / rel).read_text(encoding="utf-8") if (tree.ROOT / rel).is_file() else ""
        hit, placed = {}, []
        for e in errors:
            if e.get("severity", "error") != "error":
                continue
            line = (e.get("pos") or {}).get("line")
            name, _ = failing_decl(text, line) if line else (None, "")
            i = plan.find(rel, name) if name else None
            if i is None:
                continue
            placed.append(shown(D[i]["name"]))
            deps = set(plan.an.uses[i]) | {i}            # the constants it actually used, never the words it wrote
            for c in by_c:
                if c in deps:
                    hit.setdefault(c, (shown(D[i]["name"]), e))
        if hit:
            for c, (decl, e) in hit.items():
                off.add(c)
                why_off.setdefault(c, dict(why, kind="suspected", declaration=decl, suspects=len(hit),
                                           line=(e.get("pos") or {}).get("line"), error=str(e.get("data", ""))[:500]))
            return len(hit)
        for dl in cands:
            off.add(dl["c"])
            why_off.setdefault(dl["c"], dict(why, kind="precautionary",
                                             note="no error could be placed in a declaration of the rendered text"))
        return len(cands)

    trials = DATA / "consolidate" / "trials" / a.label
    shutil.rmtree(trials, ignore_errors=True)

    lean_setup = tree.lean_env(expect_build)
    trial_msgs = {}

    def keep_trial(it, rel, row):
        """The rendered trial and every message Lean gave for it, kept privately with the round's evidence.  The
        build keeps only a failure's first errors, so the failing file is elaborated once more on its own for all
        of them, warnings included (an unused simp argument says which constant a simp call actually received)."""
        d = trials / f"it{it}"
        (d / rel).parent.mkdir(parents=True, exist_ok=True)
        src = tree.ROOT / rel
        if src.is_file():
            (d / rel).write_text(src.read_text(encoding="utf-8"), encoding="utf-8")
        msgs = all_messages(rel, lean_setup, out) if src.is_file() else None
        row = dict(row, messages=msgs[:TRIAL_MESSAGES] if msgs is not None else None,
                   messages_truncated=msgs is not None and len(msgs) > TRIAL_MESSAGES)
        msgs = row.get("messages")
        trial_msgs[(it, rel)] = msgs
        tree.write_json(d / (rel + ".diagnostics.json"),
                        {"messages": msgs if msgs is not None else row.get("errors", []),
                         "complete": msgs is not None and not row.get("messages_truncated"),
                         "error_count": row.get("error_count"), "warnings": row.get("warnings")})
        return str((d / rel).relative_to(DATA))

    tried = json.loads(pathlib.Path(a.tried).read_text(encoding="utf-8")) if getattr(a, "tried", None) else []
    tools_now = {n: tree.file_sha(HERE / n) for n in ("migrate.py", "tree.py", "families.py", "finder.py")}
    unchanged = {}
    for t in tried:
        b = t.get("basis") or {}
        if b.get("digest") and b["digest"] == basis_digest(before_facts, [tuple(x) for x in b.get("names", [])],
                                                           tools_now, expect_build):
            unchanged[(t["file"], t["name"], t.get("survivor"))] = t
    for urel, dl in all_dels:
        t = unchanged.get((TREE_PREFIX + urel, dl["old"], dl["new"]))
        if t is not None:                    # no second attempt when everything it rested on is as it was
            off.add(dl["c"])
            why_off[dl["c"]] = dict(t.get("why") or {}, kind="unchanged since tried",
                                    tried=t.get("label"), earlier=(t.get("why") or {}).get("kind"))
    stuck = collections.Counter()
    trial_of = {}
    for it in range(a.rounds):
        plan.close(off, why_off)
        aliases, amb, gone = flush(plan, rnd, off)
        status = build(a.j, out, expect_build, edit)
        bad = sorted(rel for rel in ok0 if rel in status and status[rel].get("state") == "failed")
        live_n = sum(1 for _, dl in all_dels if dl["c"] not in off)
        print(f"round {it}: live merges {live_n}, removed files {len(gone)}, failing {len(bad)}", flush=True)
        for rel in bad:
            trial_of[(it, rel)] = keep_trial(it, rel, status[rel])
        if not bad:
            break
        fixed_any = False
        if it < a.repair:
            for rel in bad:
                sfx = rnd.all_suffixes(rel, off)
                for e in status[rel].get("errors", []):
                    for name in AMBIGUOUS.findall(e.get("data", "")):
                        # an opened alias does not shadow a root or other visible name the removed local
                        # declaration used to shadow (a corpus `Maximal` against Mathlib's): write it in full
                        name = name.rstrip(".")
                        if name in sfx and len(sfx[name]) == 1 and name not in rnd.qualify[rel]:
                            rnd.qualify[rel][name] = next(iter(sfx[name]))
                            fixed_any = True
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
            log.append({"round": it, "repair": True, "failing": len(bad), "trials": [trial_of[(it, r)] for r in bad]})
            continue
        for rel in bad:
            errs = trial_msgs.get((it, rel)) or status[rel].get("errors") or [{}]
            errs = [e for e in errs if e.get("severity", "error") == "error"] or [{}]
            err = errs[0]
            why = {"file": rel, "line": (err.get("pos") or {}).get("line"), "error": str(err.get("data", ""))[:500],
                   "trial": trial_of[(it, rel)], "attempt": it}
            stuck[rel] += 1
            if stuck[rel] > 3:                       # naming the culprit did not help: everything touching the file
                for dl in touching(rel):
                    off.add(dl["c"]); why_off.setdefault(dl["c"], dict(why, kind="precautionary"))
            elif not take_back(rel, errs, why):
                raise SystemExit(f"{rel} fails and no merge touches it: {why}")
        log.append({"round": it, "repair": False, "failing": len(bad), "live": live_n,
                    "trials": [trial_of[(it, r)] for r in bad]})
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
            why = {"file": rel, "error": "a surviving declaration changed: " + ", ".join(names[:5]), "kind": "precautionary"}
            for dl in touching(rel):
                off.add(dl["c"]); why_off.setdefault(dl["c"], why)
        plan.close(off, why_off)
        aliases, amb, gone = flush(plan, rnd, off)
        status = build(a.j, out, expect_build, edit)
        bad = sorted(rel for rel in ok0 if rel in status and status[rel].get("state") == "failed")
        for rel in bad:
            errs = status[rel].get("errors") or [{}]
            why = {"file": rel, "error": str(errs[0].get("data", ""))[:500], "kind": "precautionary",
                   "trial": keep_trial(f"verify{it}", rel, status[rel])}
            for dl in touching(rel):
                off.add(dl["c"]); why_off.setdefault(dl["c"], why)
    else:
        raise SystemExit("digests did not settle; the tree is left as last written")

    # what the run did
    tools = {n: tree.file_sha(HERE / n) for n in ("migrate.py", "tree.py", "families.py", "finder.py")}

    def basis_of(dl, w):
        """The relevant inputs of a withdrawal (what it rests on): the copy, its survivor, the
        failing declaration and what it depends on, each with its facts, the names in the failing file that could
        shadow one of them, the engine and the build.  An unchanged basis means the same attempt would fail the
        same way; a change in any of them reopens the merge.  Unrelated edits in the same file do not."""
        names = {(TREE_PREFIX + rel_of_i(dl["c"]), D[dl["c"]]["name"]), (dl["survivor_file"], D[dl["s"]]["name"])}
        decl = w.get("declaration")
        if decl:
            i = plan.find(w.get("file"), decl)
            if i is not None:
                for j in set(plan.an.uses[i]) | {i}:
                    names.add((plan.pop.file[D[j]["unit"]], D[j]["name"]))
        pred = w.get("predecessor")
        return {"names": sorted([f, n] for f, n in names), "declaration": decl, "predecessor": pred,
                "digest": basis_digest(before_facts, sorted(names), tools, expect_build), "tools": tools,
                "build": expect_build}

    def rel_of_i(i):
        return rel_of(plan.pop.file[D[i]["unit"]])

    fams = collections.defaultdict(lambda: {"deleted": [], "taken_back": []})
    for urel, dl in sorted(all_dels, key=lambda x: (x[0], x[1]["lines"])):
        f = fams[dl["digest"]]
        f["kind"] = dl["kind"]; f["size"] = dl["size"]
        f["survivor"] = {"name": dl["new"], "file": dl["survivor_file"], "tier": dl["survivor_tier"]}
        row = {"name": dl["old"], "file": TREE_PREFIX + urel, "lines": dl["lines"]}
        if dl["c"] in off:
            w = why_off.get(dl["c"], {"error": "stated over a merge that was taken back", "kind": "dependent"})
            f["taken_back"].append(dict(row, survivor=dl["new"], why=w, basis=basis_of(dl, w)))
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
    done = {
        "schema": "CASCADE-CONSOLIDATION-RUN-1",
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
    RUNS.mkdir(parents=True, exist_ok=True)
    (RUNS / f"{a.label}.json").write_text(json.dumps(done, indent=1, sort_keys=True) + "\n")
    print(json.dumps(done["result"], indent=1))
    return 0


def cmd_verify(a):
    b, c = digests(pathlib.Path(a.before)), digests(pathlib.Path(a.after))
    changed = sorted(k for k in c if k in b and b[k] != c[k])
    print(json.dumps({"before": len(b), "after": len(c), "in_both": sum(1 for k in c if k in b),
                      "changed": len(changed), "first": changed[:20]}, indent=1))
    return 1 if changed else 0


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    if argv[:1] in (["rename"], ["move"]):          # one planning and execution path: relocate.py
        import relocate
        return relocate.main(argv[1:], kind=argv[0])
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
    rp.add_argument("--tried", help="a JSON list of earlier withdrawals (a run's taken_back rows with their basis): a "
                    "merge whose basis is unchanged is not attempted again")
    vp = sub.add_parser("verify"); vp.add_argument("before"); vp.add_argument("after")
    a = ap.parse_args(argv)
    return {"plan": cmd_plan, "run": cmd_run, "verify": cmd_verify}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
