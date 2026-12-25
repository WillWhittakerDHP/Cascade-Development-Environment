#!/usr/bin/env python3
"""The cross-population analysis of the finder (CE-36): canonical digests, families, usage, clusters.

Read through `finder.py families | show`.  Input is the dump (`finder.py dump`); nothing else.

Canonical digest.  A declaration's skeleton names its constants only by position, beside the ordered list of
those constants.  The canonical digest replaces each listed constant by *its* canonical digest when the constant
is declared in the population (so a copy of a copy is a copy), and by its name when it is Mathlib, Lean core or
Std.  Two variants: `A` keeps adopted foundation declarations as names, `B` (the one families are built on)
canonicalizes them by structure too, so a research copy of an adopted definition and duplicates inside the
foundation are found.  A theorem's digest is its statement's (proof irrelevance: two proofs of one statement are
one fact); the proof's digest is kept beside it.  An inductive type's digest covers its parameters, indices and
constructor types with the block's own types as positions.  Axioms and opaque constants are their names.

One place reads names.  An inductive type's digest also carries its constructors' and fields' own labels (the last
component of each name): without them every three-constructor enumeration is one "construction" (79 of them,
from `Prep.Descent` to a traffic light), and everything stated over them collapses with it.  The label-free
variant `U` is still computed, and types equal under `U` and not under `B` are reported as a lower-ranked class,
`relabelled_type`: the same shape under other constructor or field names.

A second digest, `W`, is `B` read after Cascade's abbreviations are written out (Dump.lean `Abbrevs` says which, and
puts the skeletons in a row's `unfolded`).  It proposes the leads `same_after_unfolding` and nothing else: no other
digest, class, comparison or index equality reads it, and it equals `B` wherever nothing below a declaration names an
abbreviation.
"""
import hashlib
import json
import pathlib
import sys

import finder

TIER_RANK = {"foundation": 0, "maintained": 1, "research": 2}
DEF_KINDS = {"definition", "abbrev", "instance", "structure", "inductive"}
# the classes that say of their members that they are the same (a direction, a converse or a special case does not)
SAME = {"definitional_copy", "definitional_copy_loose", "duplicate_statement", "duplicate_statement_loose",
        "duplicate_statement_reordered", "duplicate_statement_swapped", "relabelled_type", "equivalence_proof",
        "alias_definition"}


def h(*parts):
    return hashlib.blake2b("\x1f".join(parts).encode("utf-8"), digest_size=16).hexdigest()


class Population:
    """Every dumped declaration, with name resolution by import closure."""

    def __init__(self, dump=None):
        self.dump = pathlib.Path(dump or finder.DUMP)
        index = json.loads((self.dump / "INDEX.json").read_text())
        self.index = index
        self.adopted_foundation = index.get("foundation_kind") == "server-ordinary"
        self.units = index["units"]
        self.unit_ids = sorted(u for u, r in self.units.items() if r["state"] == "ok")
        self.unit_no = {u: i for i, u in enumerate(self.unit_ids)}
        self.decls = []            # dicts as dumped, plus "unit" (number), "i"
        self.by_name = {}          # name -> [decl index]
        intern = sys.intern
        for u in self.unit_ids:
            no = self.unit_no[u]
            with open(self.dump / self.units[u]["dump"], encoding="utf-8") as f:
                for line in f:
                    d = json.loads(line)
                    d["unit"] = no
                    d["i"] = len(self.decls)
                    d["name"] = intern(d["name"])
                    for part in ("type", "value"):
                        if part in d:
                            d[part]["c"] = [intern(c) for c in d[part]["c"]]
                            for key in ("nl", "sl", "ns"):
                                if key in d[part]:
                                    d[part][key] = [intern(c) for c in d[part][key]]
                    self.decls.append(d)
                    self.by_name.setdefault(d["name"], []).append(d["i"])
        self.closure = {}
        sys.setrecursionlimit(100000)
        for u in self.unit_ids:
            self._close(u)
        self._cache = [dict() for _ in self.unit_ids]
        self.tier = [self.units[u]["tier"] for u in self.unit_ids]
        self.file = [self.units[u]["file"] for u in self.unit_ids]

    def _close(self, u):
        if u in self.closure:
            return self.closure[u]
        self.closure[u] = frozenset()
        acc = {self.unit_no[u]}
        for d in self.units[u].get("imports", ()):
            if d in self.unit_no:
                acc |= self._close(d)
        self.closure[u] = frozenset(acc)
        return self.closure[u]

    def resolve(self, name, unit):
        """The population declaration `name` denotes from inside `unit`, or None (Mathlib, core, Std)."""
        cache = self._cache[unit]
        if name in cache:
            return cache[name]
        got = None
        cands = self.by_name.get(name)
        if cands:
            cl = self.closure[self.unit_ids[unit]]
            for i in cands:
                if self.decls[i]["unit"] in cl:
                    got = i
                    break
        cache[name] = got
        return got

    def where(self, d):
        r = d.get("range")
        return {"name": d["name"], "unit": self.unit_ids[d["unit"]], "tier": self.tier[d["unit"]],
                "file": self.file[d["unit"]], "lines": [r[0], r[1]] if r else None, "kind": d["kind"]}


def content_consts(d):
    """The constant lists a declaration's canonical digest depends on."""
    lists = [d["type"]["c"], d["type"].get("nl", ()), d["type"].get("sl", ())]
    k = d["kind"]
    if k in ("definition", "abbrev", "instance") and "value" in d:
        lists += [d["value"]["c"], d["value"].get("nl", ()), d["value"].get("sl", ())]
    elif k in ("structure", "inductive"):
        own = set(d.get("all", [d["name"]]))
        for c in d.get("ctors", []):
            lists.append([x for x in c.get("c", []) + c.get("nl", []) + c.get("sl", []) if x not in own])
    elif k == "constructor":
        lists.append([d["induct"]])
    return lists


def sccs(n, edges):
    """Tarjan, iterative; components in dependency order (a component after everything it refers to)."""
    index = [0] * n
    low = [0] * n
    on = [False] * n
    seen = [False] * n
    stack, out, counter = [], [], 1
    for root in range(n):
        if seen[root]:
            continue
        work = [(root, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                seen[v] = True
                index[v] = low[v] = counter; counter += 1
                stack.append(v); on[v] = True
            es = edges[v]
            advanced = False
            while pi < len(es):
                w = es[pi]; pi += 1
                if not seen[w]:
                    work[-1] = (v, pi)
                    work.append((w, 0))
                    advanced = True
                    break
                if on[w] and index[w] < low[v]:
                    low[v] = index[w]
            if advanced:
                continue
            work.pop()
            if work:
                p = work[-1][0]
                if low[v] < low[p]:
                    low[p] = low[v]
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop(); on[w] = False
                    comp.append(w)
                    if w == v:
                        break
                out.append(comp)
    return out


class Canon:
    """Canonical digests of one variant.  `structural(tier)` says which tiers are canonicalized by structure."""

    def __init__(self, pop, structural, order, edges, labels=True):
        self.pop = pop
        self.structural = structural
        self.labels = labels
        self.dig = [None] * len(pop.decls)
        for comp in order:
            if len(comp) == 1 and comp[0] not in edges[comp[0]]:
                self.dig[comp[0]] = self._one(pop.decls[comp[0]], {})
            else:
                members = sorted(comp, key=lambda i: (pop.decls[i]["kind"], pop.decls[i]["type"]["d"],
                                                      pop.decls[i].get("value", {}).get("d", ""), pop.decls[i]["name"],
                                                      pop.unit_ids[pop.decls[i]["unit"]]))
                place = {i: f"scc:{k}" for k, i in enumerate(members)}
                whole = h("X", *[self._one(pop.decls[i], place) for i in members])
                for k, i in enumerate(members):
                    self.dig[i] = h("XM", whole, str(k))

    def const(self, name, unit, place=None):
        i = self.pop.resolve(name, unit)
        if i is None:
            return "n:" + name
        if place and i in place:
            return place[i]
        if not self.structural(self.pop.tier[self.pop.decls[i]["unit"]]):
            return "n:" + name
        return self.dig[i] or ("n:" + name)

    def consts(self, names, unit, place=None):
        return ",".join(self.const(c, unit, place) for c in names)

    def refs(self, sk, unit, place=None):
        """A skeleton's references: its constants, the name literals that name constants (Dump.lean `nl`) and the
        strings that print a constant's full name (`sl`), each by what it is; and the name literals that name a
        namespace (`ns`), by their number only, since a namespace has no content to name it by (the skeleton keeps
        their positions; the comparison engine maps them under σ).  Without literals this is `consts` alone."""
        out = self.consts(sk["c"], unit, place)
        if sk.get("nl"):
            out += "|nl:" + self.consts(sk["nl"], unit, place)
        if sk.get("sl"):
            out += "|sl:" + self.consts(sk["sl"], unit, place)
        if sk.get("ns"):
            out += f"|ns:{len(sk['ns'])}"
        return out

    def _one(self, d, place):
        pop, unit, k = self.pop, d["unit"], d["kind"]
        if not self.structural(pop.tier[unit]):
            return "n:" + d["name"]
        t = d["type"]
        if k == "theorem":
            return h("T", t["d"], self.refs(t, unit, place))
        if k in ("definition", "abbrev", "instance") and "value" in d:
            v = d["value"]
            return h("D", t["d"], self.refs(t, unit, place), v["d"], self.refs(v, unit, place))
        if k in ("structure", "inductive"):
            own = {n: f"self:{j}" for j, n in enumerate(d.get("all", [d["name"]]))}
            parts = ["I", str(d.get("params")), str(d.get("indices")), t["d"], self.refs(t, unit, place)]
            for c in d.get("ctors", []):
                parts.append(c.get("d", "?"))
                parts.append(",".join(own[x] if x in own else self.const(x, unit, place) for x in c.get("c", [])))
                for key in ("nl", "sl"):
                    if c.get(key):
                        parts.append(key + ":" + ",".join(own[x] if x in own else self.const(x, unit, place)
                                                         for x in c[key]))
                if c.get("ns"):
                    parts.append(f"ns:{len(c['ns'])}")
                if self.labels:
                    parts.append("label:" + c.get("label", ""))
            if self.labels and d.get("struct_fields"):
                parts.append("fields:" + ",".join(d["struct_fields"]))
            return h(*parts)
        if k == "constructor":
            return h("C", self.const(d["induct"], unit, place), str(d.get("cidx")))
        if k == "recursor":
            return h("R", t["d"], self.refs(t, unit, place))
        return h("N", d["name"])            # axiom, opaque, quot: a name

    # digests of parts, comparable with declaration digests of the same variant
    def statement(self, sk, unit):
        """A closed statement (a theorem's type, or one derived from it) as a theorem digest."""
        return h("T", sk["d"], self.refs(sk, unit))

    def statement0(self, sk, unit):
        return h("T0", sk["d0"], self.refs(sk, unit))

    def loose(self, d):
        """A definition or type with binder info and universe levels erased (its constants stay exact)."""
        unit, t = d["unit"], d["type"]
        if d["kind"] in ("structure", "inductive"):
            own = {n: f"self:{j}" for j, n in enumerate(d.get("all", [d["name"]]))}
            parts = ["I0", str(d.get("params")), str(d.get("indices")), t["d0"], self.refs(t, unit)]
            for c in d.get("ctors", []):
                parts += [c.get("d0", "?"), ",".join(own[x] if x in own else self.const(x, unit) for x in c.get("c", [])),
                          "label:" + c.get("label", "")]
            return h(*parts, "fields:" + ",".join(d.get("struct_fields") or []))
        v = d.get("value", {"d0": "", "c": []})
        return h("D0", t["d0"], self.refs(t, unit), v["d0"], self.refs(v, unit))

    def proof(self, d):
        return h("P", d["value"]["d"], self.refs(d["value"], d["unit"])) if "value" in d else None

    def expr(self, sk, unit):
        """An open expression (a side, a definition's body): variables by first occurrence."""
        return h("E", sk["d"], self.refs(sk, unit))


class Unfolded(Canon):
    """`Canon` over the skeletons with Cascade's abbreviations written out.  What an unfolded skeleton names lies below
    the abbreviation it was named through, so the dependency order of the ordinary digest serves."""

    def _one(self, d, place):
        u = d.get("unfolded")
        if u:
            d = dict(d, **{part: u[part] for part in ("type", "value") if part in u})
            if "ctors" in d:
                d["ctors"] = [dict(c, d=u[c["name"]]["d"], **{k: u[c["name"]].get(k, []) for k in ("c", "nl", "sl", "ns")})
                              if c.get("name") in u else c for c in d["ctors"]]
        return super()._one(d, place)


class Analysis:
    def __init__(self, dump=None):
        pop = self.pop = Population(dump)
        D = pop.decls
        n = len(D)
        # dependency edges of the canonical digest
        edges = []
        for d in D:
            es = set()
            for lst in content_consts(d):
                for c in lst:
                    i = pop.resolve(c, d["unit"])
                    if i is not None:
                        es.add(i)
            if d["kind"] in ("structure", "inductive"):
                es.discard(d["i"])
            edges.append(sorted(es))
        self.edges = edges
        order = sccs(n, edges)
        self.B = Canon(pop, lambda tier: True, order, edges)                       # families are built on this
        self.A = Canon(pop, lambda tier: tier != "foundation", order, edges)       # adopted declarations as names
        self.U = Canon(pop, lambda tier: True, order, edges, labels=False)         # constructor and field names erased
        self.order = order
        self._written_out = None
        self.depth = [0] * n
        for comp in order:
            m = 0
            for i in comp:
                for j in edges[i]:
                    if j not in comp and self.depth[j] > m:
                        m = self.depth[j]
            for i in comp:
                self.depth[i] = m + 1
        self._roots()
        self._users()
        self._sorry(order)

    @property
    def W(self):
        """The digests with Cascade's abbreviations written out: for leads only (the module's docstring)."""
        if self._written_out is None:
            self._written_out = Unfolded(self.pop, lambda tier: True, self.order, self.edges)
        return self._written_out

    # -- which declaration an auxiliary belongs to

    @staticmethod
    def generated(d):
        """Lean generated it for another declaration (facts v2 `own.kind`; the legacy `auxiliary` for an older dump).
        A name never decides this: see Dump.lean `ownOf`."""
        own = d.get("own")
        if own:
            return own["kind"] == "generated"
        return bool(d.get("auxiliary")) and not d.get("legacy_authored")

    @staticmethod
    def owner(d):
        """The declaration a generated row belongs to, or the candidate owner of an `ambiguous` one (no range of
        its own and no record in Lean: it has no source to keep apart from that owner's).  An `authored` row
        has none, whatever its name."""
        own = d.get("own")
        if own is None:
            return d.get("parent")
        return own.get("parent") if own["kind"] != "authored" else None

    @staticmethod
    def outside(d, p):
        """d has a source range of its own that does not lie inside p's range."""
        r, q = d.get("range"), p.get("range")
        if not r:
            return False
        if not q:
            return True
        return not ((q[0], q[3]) <= (r[0], r[3]) and (r[1], r[4]) <= (q[1], q[4]))

    def _roots(self):
        pop, D = self.pop, self.pop.decls
        parent = [None] * len(D)
        for d in D:
            p = self.owner(d)
            if p:
                i = pop.resolve(p, d["unit"])
                if i is not None and i != d["i"] and D[i]["unit"] == d["unit"]:
                    if d.get("own") is None and self.outside(d, D[i]):
                        # an older dump named the parent by suffix; a row with its own source range outside the
                        # parent's was written by someone (CE-36's `Slot.inst`): it is authored, not generated
                        d["legacy_authored"] = True
                        continue
                    parent[d["i"]] = i
        # a declaration written inside another's source range was generated by it (deriving, where, let rec)
        by_unit = {}
        for d in D:
            if d.get("range") and parent[d["i"]] is None:
                by_unit.setdefault(d["unit"], []).append(d)
        for unit, ds in by_unit.items():
            ds.sort(key=lambda d: (d["range"][0], d["range"][3], -d["range"][1], -d["range"][4], d["name"]))
            stack = []
            for d in ds:
                r = d["range"]
                start, end = (r[0], r[3]), (r[1], r[4])
                while stack and stack[-1][1] < end and not (stack[-1][0] <= start and end <= stack[-1][1]):
                    stack.pop()
                while stack and not (stack[-1][0] <= start and end <= stack[-1][1]):
                    stack.pop()
                if stack and (stack[-1][0], stack[-1][1]) != (start, end) and not self.generated(stack[-1][2]):
                    parent[d["i"]] = stack[-1][2]["i"]
                    d["generated_in"] = stack[-1][2]["name"]
                else:
                    stack.append((start, end, d))
        self.parent = parent
        root = list(range(len(D)))
        for i in range(len(D)):
            j, hops = i, 0
            while parent[j] is not None and hops < 50:
                j = parent[j]; hops += 1
            root[i] = j
        self.root = root

    def top(self, d):
        """A declaration someone wrote and could delete: no auxiliary, no constructor, projection or recursor."""
        return self.root[d["i"]] == d["i"] and not self.generated(d) and d["kind"] not in ("constructor", "recursor", "quot")

    # -- who uses what (auxiliaries folded into the declaration they belong to, on both sides)

    def _users(self):
        pop, D, root = self.pop, self.pop.decls, self.root
        users = [set() for _ in D]
        uses = [set() for _ in D]
        for d in D:
            me = root[d["i"]]
            names = set(d["type"]["c"]) | set(d["type"].get("nl", ())) | set(d["type"].get("sl", ()))
            if "value" in d:
                names.update(d["value"]["c"])
                names.update(d["value"].get("nl", ()))
                names.update(d["value"].get("sl", ()))
            for c in d.get("ctors", []):
                names.update(c.get("c", []))
            for c in names:
                i = pop.resolve(c, d["unit"])
                if i is not None:
                    r = root[i]
                    if r != me:
                        users[r].add(me)
                        uses[me].add(r)
        self.users = users
        self.uses = uses

    def _sorry(self, order):
        D = self.pop.decls
        direct = [bool(d.get("sorry")) for d in D]
        refs = [set(e) for e in self.edges]
        for d in D:                      # proofs too
            if d["kind"] == "theorem" and "value" in d:
                for c in d["value"]["c"]:
                    i = self.pop.resolve(c, d["unit"])
                    if i is not None:
                        refs[d["i"]].add(i)
        trans = list(direct)
        # theorem proofs are not in `order`'s edges; iterate to a fixpoint (two rounds suffice in practice)
        changed = True
        rounds = 0
        while changed and rounds < 20:
            changed = False; rounds += 1
            for comp in order:
                for i in comp:
                    if not trans[i] and any(trans[j] for j in refs[i]):
                        trans[i] = True; changed = True
        self.sorry = trans
        # an auxiliary's sorry is its owner's
        for i, d in enumerate(D):
            if trans[i]:
                trans[self.root[i]] = True

    # -- members, survivors, families

    def member(self, i, extra=None):
        pop, d = self.pop, self.pop.decls[i]
        m = pop.where(d)
        us = sorted(self.users[i], key=lambda j: (pop.file[pop.decls[j]["unit"]], pop.decls[j]["name"]))
        callers = {}
        for j in us:
            callers.setdefault(pop.file[pop.decls[j]["unit"]], []).append(pop.decls[j]["name"])
        m.update({"private": d["private"], "doc": d["doc"], "sorry": self.sorry[i],
                  "users": len(us), "user_files": len(callers), "callers": callers})
        if d.get("generated_in"):
            m["generated_in"] = d["generated_in"]
        if extra:
            m.update(extra)
        return m

    def survivor(self, members):
        """The proposal: an adopted member, else a maintained-subject member, else the most used, else the
        earliest file by path."""
        best = min(members, key=lambda m: (TIER_RANK[m["tier"]], -m["users"], m["file"], m["lines"] or [0, 0], m["name"]))
        foundation_rule = "adopted foundation member" if self.pop.adopted_foundation else "selected foundation member"
        rule = (foundation_rule if best["tier"] == "foundation" else
                "maintained-subject member" if best["tier"] == "maintained" else
                "most users" if any(m["users"] != best["users"] for m in members) else "earliest file by path")
        return {"name": best["name"], "unit": best["unit"], "file": best["file"], "rule": rule, "status": "proposal"}

    def family(self, cls, digest, idxs, evidence, extra_members=None, **more):
        members = [self.member(i, (extra_members or {}).get(i)) for i in idxs]
        members.sort(key=lambda m: (TIER_RANK[m["tier"]], m["file"], m["lines"] or [0, 0], m["name"]))
        surv = self.survivor(members)
        touch = set()
        for m in members:
            if (m["name"], m["unit"]) != (surv["name"], surv["unit"]):
                touch.add(m["file"])
                touch.update(m["callers"])
        delete = sorted({m["file"] for m in members if (m["name"], m["unit"]) != (surv["name"], surv["unit"])})
        tiers = sorted({m["tier"] for m in members}, key=TIER_RANK.get)
        fam = {"id": f"{cls[0]}-{digest[:16]}", "class": cls[1], "digest": digest, "tiers": "+".join(tiers),
               "experimental_copy_of_adopted": self.pop.adopted_foundation and "foundation" in tiers and len(tiers) > 1,
               "members": members, "member_count": len(members),
               "users": sum(m["users"] for m in members),
               "names": sorted({m["name"] for m in members}),
               "evidence": evidence, "survivor": surv, "touch_files": sorted(touch), "delete_files": delete,
               "depth": min(self.depth[i] for i in idxs)}
        fam.update(more)
        return fam

    def definitional_copies(self):
        D = self.pop.decls
        groups = {}
        for d in D:
            if d["kind"] in DEF_KINDS and self.top(d):
                groups.setdefault(self.B.dig[d["i"]], []).append(d["i"])
        out = []
        for dig, idxs in groups.items():
            if len(idxs) < 2:
                continue
            ds = [D[i] for i in idxs]
            size = ds[0]["type"]["n"] + ds[0].get("value", {}).get("n", 0) + sum(c.get("n", 0) for c in ds[0].get("ctors", []))
            a_digs = {self.A.dig[i] for i in idxs if self.pop.tier[D[i]["unit"]] != "foundation"}
            ev = {"kind": "same canonical digest of type and value", "size": size,
                  "kinds": sorted({d["kind"] for d in ds}),
                  "same_name": len({d["name"] for d in ds}) == 1,
                  "result": ds[0].get("result"),
                  "equal_with_foundation_as_names": len(a_digs) <= 1}
            out.append(self.family(("D", "definitional_copy"), dig, idxs, ev, size=size,
                                   what=what_kind(ds[0])))
        return out

    def duplicate_statements(self):
        D = self.pop.decls
        groups = {}
        for d in D:
            if d["kind"] == "theorem" and self.top(d):
                groups.setdefault(self.B.dig[d["i"]], []).append(d["i"])
        out = []
        for dig, idxs in groups.items():
            if len(idxs) < 2:
                continue
            proofs = {}
            for i in idxs:
                proofs.setdefault(self.B.proof(D[i]), []).append(i)
            label = {p: k for k, p in enumerate(sorted(proofs, key=lambda p: (-len(proofs[p]), p)))}
            extra = {i: {"proof_group": label[p]} for p, g in proofs.items() for i in g}
            ev = {"kind": "same canonical digest of the statement", "size": D[idxs[0]]["type"]["n"],
                  "proofs": "coincide" if len(proofs) == 1 else f"{len(proofs)} different proofs",
                  "proof_groups": len(proofs), "same_name": len({D[i]["name"] for i in idxs}) == 1,
                  "conclusion": D[idxs[0]].get("concl", {}).get("kind")}
            out.append(self.family(("S", "duplicate_statement"), dig, idxs, ev, extra, size=D[idxs[0]]["type"]["n"],
                                   what="statement"))
        return out


    def loose_copies(self):
        """Definitions and types equal once binder info and universe levels are erased, and not before."""
        D = self.pop.decls
        groups = {}
        for d in D:
            if d["kind"] in DEF_KINDS and self.top(d):
                groups.setdefault(self.B.loose(d), []).append(d["i"])
        out = []
        for dig, idxs in groups.items():
            exact = sorted({self.B.dig[i] for i in idxs})
            if len(exact) < 2:
                continue
            d0 = D[idxs[0]]
            ev = {"kind": "same construction once binder info (implicit against explicit) and universe levels are erased",
                  "exact_constructions": len(exact), "kinds": sorted({D[i]["kind"] for i in idxs}),
                  "size": d0["type"]["n"] + d0.get("value", {}).get("n", 0)}
            out.append(self.family(("M", "definitional_copy_loose"), dig, idxs, ev,
                                   {i: {"construction": exact.index(self.B.dig[i])} for i in idxs},
                                   what=what_kind(d0), rank="lead"))
        return out

    def relabelled_types(self):
        """Inductive types and structures equal once constructor and field names are erased, and not before."""
        D = self.pop.decls
        groups = {}
        for d in D:
            if d["kind"] in ("structure", "inductive") and self.top(d):
                groups.setdefault(self.U.dig[d["i"]], []).append(d["i"])
        out = []
        for dig, idxs in groups.items():
            labelled = {}
            for i in idxs:
                labelled.setdefault(self.B.dig[i], []).append(i)
            if len(labelled) < 2:
                continue
            label = {p: k for k, p in enumerate(sorted(labelled, key=lambda p: (-len(labelled[p]), p)))}
            extra = {i: {"label_group": label[p], "labels": [c.get("label") for c in D[i].get("ctors", [])]
                         + list(D[i].get("struct_fields") or [])}
                     for p, g in labelled.items() for i in g}
            d0 = D[idxs[0]]
            enum = d0.get("params") == 0 and d0.get("indices") == 0 and all(c.get("fields") == 0 for c in d0.get("ctors", []))
            ev = {"kind": "same canonical digest once constructor and field names are erased",
                  "label_groups": len(labelled), "enumeration": enum, "constructors": len(d0.get("ctors", [])),
                  "size": d0["type"]["n"] + sum(c.get("n", 0) for c in d0.get("ctors", []))}
            out.append(self.family(("U", "relabelled_type"), dig, idxs, ev, extra, what=what_kind(d0), rank="lead"))
        return out

    def same_after_unfolding(self, fams):
        """Constructions and statements equal once Cascade's abbreviations are written out, and not before.  Left out
        when the families already found (`fams`) join all of them: by the same construction, statement or type, or by
        an equivalence proved without hypotheses."""
        D = self.pop.decls
        groups = {}
        for d in D:
            if (d["kind"] in DEF_KINDS or d["kind"] == "theorem") and self.top(d):
                groups.setdefault(self.W.dig[d["i"]], []).append(d["i"])
        groups = {dig: idxs for dig, idxs in groups.items() if len({self.B.dig[i] for i in idxs}) > 1}
        at = {(D[i]["name"], self.pop.unit_ids[D[i]["unit"]]): i for idxs in groups.values() for i in idxs}
        joined = {}
        for k, f in enumerate(fams):
            if f["class"] in SAME and f.get("scope") != "conditional":
                for m in f["members"]:
                    i = at.get((m["name"], m["unit"]))
                    if i is not None:
                        joined.setdefault(i, set()).add(k)
        out = []
        for dig, idxs in groups.items():
            reached, todo = {idxs[0]}, [idxs[0]]
            while todo:
                i = todo.pop()
                for j in idxs:
                    if j not in reached and joined.get(i, set()) & joined.get(j, set()):
                        reached.add(j)
                        todo.append(j)
            if len(reached) == len(idxs):
                continue
            exact = sorted({self.B.dig[i] for i in idxs})
            d0 = D[idxs[0]]
            ev = {"kind": ("the same statement" if d0["kind"] == "theorem" else "the same construction")
                  + " once Cascade's abbreviations are written out",
                  "exact_constructions": len(exact), "kinds": sorted({D[i]["kind"] for i in idxs}),
                  "abbreviations": sorted({n for i in idxs for n in D[i].get("unfolded", {}).get("by", ())})}
            out.append(self.family(("W", "same_after_unfolding"), h("UNFOLDED", dig), idxs, ev,
                                   {i: {"construction": exact.index(self.B.dig[i])} for i in idxs},
                                   what="statement" if d0["kind"] == "theorem" else what_kind(d0), rank="lead"))
        return out


def what_kind(d):
    """What a declaration is, read off its type: a predicate, a type, a structure, a function, a proof."""
    k = d["kind"]
    if k == "structure":
        return "structure"
    if k == "inductive":
        return "predicate" if d.get("result") == "Prop" else "type"
    if k == "theorem" or d.get("type_is_prop"):
        return "proof"
    if k == "instance":
        return "instance"
    r = d.get("result")
    if r == "Prop":
        return "predicate"
    if r == "Sort":
        return "type"
    return "function" if d.get("binders") or d.get("body", {}).get("params") else "value"


def clusters(fams, files_of=None, prefix="K"):
    """Families that share a file, as connected components; inside one, definitions before the statements that
    mention them (by dependency depth).  By default the files are all those a migration would touch (members
    that go, and their callers): components are then disjoint work.  With `delete_files` the components share
    only the files declarations are deleted from; two of them may still meet in a caller's file."""
    files_of = files_of or (lambda f: f["touch_files"] or [m["file"] for m in f["members"]])
    parent = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for f in fams:
        files = files_of(f) or [m["file"] for m in f["members"]]
        first = ("file", files[0])
        parent.setdefault(("fam", f["id"]), ("fam", f["id"]))
        for x in [("fam", f["id"])] + [("file", p) for p in files]:
            a, b = find(x), find(first)
            if a != b:
                parent[max(a, b)] = min(a, b)
    comps = {}
    for f in fams:
        comps.setdefault(find(("fam", f["id"])), []).append(f)
    out = []
    for key, fs in comps.items():
        fs.sort(key=lambda f: (f["depth"], f["class"], f["id"]))
        files = sorted({p for f in fs for p in (files_of(f) or [m["file"] for m in f["members"]])})
        cid = prefix + "-" + h(*[f["id"] for f in fs])[:12]
        out.append({"id": cid, "families": [f["id"] for f in fs], "family_count": len(fs), "files": files,
                    "file_count": len(files), "by_class": count_by(fs, lambda f: f["class"])})
    out.sort(key=lambda c: (-c["family_count"], c["id"]))
    return out


def count_by(items, key):
    out = {}
    for x in items:
        k = key(x)
        out[k] = out.get(k, 0) + 1
    return dict(sorted(out.items()))


def build(dump=None):
    an = Analysis(dump)
    fams = an.definitional_copies() + an.duplicate_statements() + an.loose_copies() + an.relabelled_types()
    import equivalences
    fams += equivalences.find(an)
    fams += an.same_after_unfolding(fams)
    fams.sort(key=lambda f: (f["class"], f["id"]))
    ids = {}
    for f in fams:                       # an id is digest-derived; a clash would be a bug worth seeing
        if f["id"] in ids:
            raise SystemExit(f"two families with id {f['id']}")
        ids[f["id"]] = f
    work = [f for f in fams if f.get("rank") != "lead"]              # leads are not migration work yet
    cl = clusters(work)
    dcl = clusters(work, lambda f: f["delete_files"], "L")
    where = {fid: c["id"] for c in cl for fid in c["families"]}
    dwhere = {fid: c["id"] for c in dcl for fid in c["families"]}
    for f in fams:
        f["cluster"] = where.get(f["id"])
        f["delete_cluster"] = dwhere.get(f["id"])
    an.delete_clusters = dcl
    return an, fams, cl


def summary(an, fams, cl):
    pop = an.pop
    lines = ["# Equivalence families across Cascade's Lean (CE-36 finder)", ""]
    lines.append(f"Read: {len(pop.unit_ids)} compiled units, {len(pop.decls)} declarations "
                 f"({sum(1 for d in pop.decls if an.top(d))} written by someone, the rest generated). "
                 f"Lean: {pop.index['lean']}. Foundation: {pop.index['foundation']} "
                 f"({pop.index.get('foundation_kind', 'unrecorded provenance')}).")
    lines += ["", "## Families by class and tiers", "", "| class | tiers | families | members | users |", "|---|---|---:|---:|---:|"]
    agg = {}
    for f in fams:
        a = agg.setdefault((f["class"], f["tiers"]), [0, 0, 0])
        a[0] += 1; a[1] += f["member_count"]; a[2] += f["users"]
    for (c, t), a in sorted(agg.items()):
        lines.append(f"| {c} | {t} | {a[0]} | {a[1]} | {a[2]} |")
    lines += ["", "## By class", ""]
    for c, k in count_by(fams, lambda f: f["class"]).items():
        lines.append(f"- {c}: {k}")
    lines.append(f"- with an adopted foundation member beside others (experimental copy of adopted): "
                 f"{sum(1 for f in fams if f['experimental_copy_of_adopted'])}, of which "
                 f"{sum(1 for f in fams if f['experimental_copy_of_adopted'] and f.get('rank') != 'lead')} are not leads")
    lines.append("- leads (to be read before any migration): definitional_copy_loose, relabelled_type, same_after_unfolding, converse_implications, half_of_iff, "
                 "duplicate_statement_swapped, duplicate_statement_loose, duplicate_statement_reordered, special_case")
    sc = count_by([f for f in fams if "scope" in f], lambda f: f["class"] + " / " + f["scope"])
    if sc:
        lines += ["", "## Equivalences by scope", ""]
        lines += [f"- {k}: {v}" for k, v in sc.items()]
    wk = count_by([f for f in fams if f.get("what")], lambda f: f["class"] + " / " + str(f["what"]))
    lines += ["", "## What is equated", ""]
    lines += [f"- {k}: {v}" for k, v in wk.items()]
    lines += ["", "## Clusters (families sharing a file a migration would touch)", "",
              f"{len(cl)} clusters over {len({p for c in cl for p in c['files']})} files; the largest:", "",
              "| cluster | families | files |", "|---|---:|---:|"]
    for c in cl[:15]:
        lines.append(f"| {c['id']} | {c['family_count']} | {c['file_count']} |")
    dcl = an.delete_clusters
    lines += ["", f"The largest component is held together by callers' files. Components over only the files declarations "
              f"would be deleted from (`delete_clusters`; two of them can still meet in a caller's file): {len(dcl)} over "
              f"{len({p for c in dcl for p in c['files']})} files; the largest:", "",
              "| cluster | families | files |", "|---|---:|---:|"]
    for c in dcl[:10]:
        lines.append(f"| {c['id']} | {c['family_count']} | {c['file_count']} |")
    lines += ["", "## The 40 largest families (members × users, then members)", "",
              "| family | class | tiers | members | users | proposed survivor | names |", "|---|---|---|---:|---:|---|---|"]
    top = sorted([f for f in fams if f.get("rank") != "lead"],
                 key=lambda f: (-(f["member_count"] * max(f["users"], 1)), -f["member_count"], f["id"]))[:40]
    for f in top:
        names = ", ".join(f["names"][:3]) + (" …" if len(f["names"]) > 3 else "")
        lines.append(f"| {f['id']} | {f['class']} | {f['tiers']} | {f['member_count']} | {f['users']} | "
                     f"`{f['survivor']['name']}` in {f['survivor']['file']} ({f['survivor']['rule']}) | `{names}` |")
    return "\n".join(lines) + "\n"


def cmd_families(a):
    an, fams, cl = build()
    finder.FAMILIES.mkdir(parents=True, exist_ok=True)
    doc = {"schema": "CASCADE-CONSOLIDATION-FAMILIES-1",
           "input": {"lean": an.pop.index["lean"], "foundation": an.pop.index["foundation"], "tool": an.pop.index["tool"],
                     "foundation_kind": an.pop.index.get("foundation_kind"), "build": an.pop.index.get("build"),
                     "maintained_sources": an.pop.index.get("maintained_sources"),
                     "units": len(an.pop.unit_ids), "declarations": len(an.pop.decls),
                     "dump_digest": h(*[an.pop.units[u]["key"] for u in an.pop.unit_ids])},
           "counts": {"by_class": count_by(fams, lambda f: f["class"]),
                      "by_class_and_tiers": count_by(fams, lambda f: f["class"] + " / " + f["tiers"]),
                      "experimental_copy_of_adopted": sum(1 for f in fams if f["experimental_copy_of_adopted"]),
                      "work_families": sum(1 for f in fams if f.get("rank") != "lead"),
                      "lead_families": sum(1 for f in fams if f.get("rank") == "lead"),
                      "clusters": len(cl), "delete_clusters": len(an.delete_clusters)},
           "families": fams, "clusters": cl, "delete_clusters": an.delete_clusters}
    (finder.FAMILIES / "families.json").write_text(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False) + "\n",
                                                   encoding="utf-8")
    (finder.FAMILIES / "SUMMARY.md").write_text(summary(an, fams, cl), encoding="utf-8")
    brief = {"by_class": doc["counts"]["by_class"], "clusters": len(cl),
             "experimental_copy_of_adopted": doc["counts"]["experimental_copy_of_adopted"]}
    print(json.dumps(brief))


def cmd_show(a):
    doc = json.loads((finder.FAMILIES / "families.json").read_text())
    for f in doc["families"]:
        if f["id"] == a.family or f["id"].startswith(a.family):
            print(json.dumps(f, indent=1, ensure_ascii=False))
            return 0
    print("no such family", file=sys.stderr)
    return 1


def main(a):
    if a.cmd == "families":
        return cmd_families(a)
    if a.cmd == "show":
        return cmd_show(a)
