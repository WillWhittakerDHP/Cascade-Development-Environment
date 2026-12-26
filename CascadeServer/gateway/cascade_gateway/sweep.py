"""Deterministic structural sweep over a corpus of declarations (CASCADE-SWEEP-1).

Input: declaration records as the served reference index and the experimental cache hold them (name, kind, module,
type, doc, type_refs, value_refs, and the structural fields `stree`/`unused` of CASCADE-STREE-1), each with a
`corpus` label: "adopted:<build_id>", "research", "maintained" or "experimental:<commit>:<path>", and, where the
corpus facts are served, `written` (whether somebody wrote it: from Lean's own records, not its name), `props` (which
leading binders are propositions, one "0"/"1" each), `body` (the size of its body or proof), `body_keys` (digests of what
a definition says: equal ones say the same) and `denies` (the statement a
limit denies, as a tree). Output: ranked candidates, each with a fingerprint that does not change while the statements involved do not change, so a candidate already examined or
rejected is recognized in later runs.

Kinds (all read off the trees and reference lists; none is a mathematical judgement):
  duplicate            two declarations with the same statement up to binder names and instances; for definitions, the
                       same signature and the same body
  equivalent           each statement follows from the other by instantiation (same up to renaming/reordering)
  generalization       S follows from G by instantiation; `extra` lists S's binders G does without
  unused_assumption    a theorem's proof never uses an explicit hypothesis (a proposition; never an instance argument
                       or a binder its author marked unused with `_`)
  shared_proof         two theorems in different modules whose proofs cite the same set of results (≥ 4)
  repeated_construction  two definitions in different modules whose bodies cite the same set of constants (≥ 5) and are not small, not one value of a type,
                       where the signatures agree or two of those constants are Cascade's own
  already_adopted      a research statement that is an instance of (or equal to) an adopted one
  limit_on_hypothesis  a proved limit denies a statement S follows from once S's extra hypotheses are dropped: the
                       limit may show that S needs them
  answers_question     a theorem that is an instance of an open statement (`Cascade.Wanted`), or the statement under
                       further hypotheses: a possible partial resolution
  mathlib_shaped       an adopted theorem whose statement mentions no Cascade constant (to check against Mathlib)

Kinds the served edition brings, read from proofs and tried in Lean's kernel (CascadeMemory/consolidation/reasoning.py;
candidates.py adds them): proved_inside, common_part, same_goal, fewer_premises, fields_unused.

A candidate already settled by the code is dropped: G generalizes S but S's proof already cites G (already reused).
Pure functions; the sweep job and the tests use this file unchanged.
"""
from __future__ import annotations

import hashlib
import json
import re
import time
from collections import defaultdict

from . import structure as ST

SCHEMA = "CASCADE-SWEEP-1"
GENERATED = re.compile(r"\.(sizeOf_spec|inj|injEq|eq_def|eq_\d+|ofNat_ctorIdx|congr_simp|below|casesOn|recOn|"
                       r"noConfusion|noConfusionType|ctorIdx|ext_iff|ext|_sunfold|_unfold|proof_\d+|match_\d+|"
                       r"mk\.injEq|sizeOf|rec|brecOn|binductionOn|induct|mutual_induct|fun_cases|eq_1|"
                       r"go|elim|fixpoint_induct|partial_correctness)$|^inst|\.inst[A-Z]|_private\.")
KIND_WEIGHT = {"duplicate": 10, "equivalent": 9, "already_adopted": 9, "answers_question": 8, "limit_on_hypothesis": 8,
               "generalization": 7, "unused_assumption": 6, "shared_proof": 4, "repeated_construction": 3,
               "mathlib_shaped": 2}
PROOF_WEIGHT = {"proved_inside": 6, "common_part": 5, "fewer_premises": 5, "same_goal": 4, "fields_unused": 3}
MIN_NODES = 8          # statements smaller than this are too generic to report (x = x, True, ...)
RELATION_ERASED = {"Setoid.r", "HasEquiv.Equiv"}     # which relation is meant is an instance argument, and those are erased
MIN_BODY = 40          # a definition's body smaller than this is not a construction worth reporting as repeated


def size(t):
    if isinstance(t, (list, tuple)):
        return 1 + sum(size(x) for x in t)
    return 1


def fingerprint(kind, items):
    """items: [(name, statement key)] — stable while the statements do not change."""
    return hashlib.sha256(json.dumps([kind, sorted(items)], ensure_ascii=False).encode()).hexdigest()[:20]


AUX_COMPONENT = re.compile(r"^(_|match_\d|proof_\d|eq_\d)")


def is_aux(name):
    """A generated auxiliary, by the rule the reference index uses (ref_index.is_aux)."""
    m = re.match(r"^_private\.(.+?)\.0\.(.+)$", name)
    parts = (m.group(2) if m else name).split(".")
    return any(AUX_COMPONENT.match(p) or p.isdigit() for p in parts[1:])


def own(name):
    return not GENERATED.search(name) and not is_aux(name)


def grouped(names, by_name):
    """Definitions with one signature, grouped by what they say: by `body_keys` where the facts give them, and by the
    constants their bodies cite otherwise."""
    root = {n: n for n in names}

    def find(x):
        while root[x] != x:
            x = root[x]
        return x
    first = {}
    for n in names:
        d = by_name[n]
        for k in d.get("body_keys") or [tuple(sorted(set(d.get("value_refs") or []) - {n[1]}))]:
            a, b = find(n), find(first.setdefault(k, n))
            root[max(a, b)] = min(a, b)
    out = defaultdict(list)
    for n in names:
        out[find(n)].append(n)
    return list(out.values())


def top(module):
    return (module or "").split(".")[0]


def run(decls, own_roots, limit_per_kind=2000, log=print, questions=()):
    """decls: list of records (dicts) with `corpus`. own_roots: top-level module names of the adopted build
    (Cascade, Organization, ...). questions: the open statements of the corpus as {"id" (the constant), "title" (its
    statement), "tree", "known" (theorems already known to bear on it)}. Returns {"schema", "counts", "secs",
    "candidates": [...]}, ranked."""
    t0 = time.time()
    by_name = {}
    for d in decls:
        if d.get("stree") is None or d.get("aux") or d.get("kind") not in ("theorem", "def", "opaque", "axiom"):
            continue
        if not d["written"] if d.get("written") is not None else not own(d["name"]):
            continue
        by_name[(d["corpus"], d["name"])] = d
    recs = [((c, n), d["stree"], d) for (c, n), d in by_name.items()]
    idx = ST.StructIndex(recs)
    log(f"sweep: {len(idx.stmts)} statements indexed in {time.time() - t0:.1f}s")
    cands = []

    def add(kind, members, detail, bonus=0.0):
        items = [(f"{c}|{n}", idx.stmts[(c, n)].key) if (c, n) in idx.stmts else (f"{c}|{n}", "") for c, n in members]
        if "question" in detail:
            items.append(("question|" + detail["question"], ""))
        sz = max((size(by_name[m]["stree"]) for m in members if m in by_name), default=0)
        mods = {by_name[m]["module"] for m in members if m in by_name}
        score = KIND_WEIGHT[kind] + min(sz, 200) / 50 + (1.5 if len(mods) > 1 else 0) + \
            (1.0 if len({top(m) for m in mods}) > 1 else 0) + bonus
        cands.append({"kind": kind, "fingerprint": fingerprint(kind, items), "score": round(score, 2),
                      "members": [{"name": n, "corpus": c, "module": by_name[(c, n)]["module"],
                                   "type": by_name[(c, n)].get("type")} for c, n in members],
                      "detail": detail})

    def example_data(k):
        """A definition of a closed type that names nothing of Cascade's: a value some example works with."""
        st = idx.stmts[k]
        return by_name[k]["kind"] == "def" and not any(top(c) in own_roots for c in st.consts) and \
            not any(d[:1] == ("T",) for _, d in st.binders)

    big = {k for k, st in idx.stmts.items() if size(by_name[k]["stree"]) >= MIN_NODES
           and st.head not in RELATION_ERASED and not example_data(k)}
    thm = {k for k in big if by_name[k]["kind"] == "theorem"}

    # duplicates: same statement key. An experimental statement identical to an adopted one is already in the
    # foundation; versions of one experimental declaration (same name, several commits) are not duplicates; two
    # definitions with the same signature are reported only when their bodies use the same constants.
    for key, names in idx.by_key.items():
        names = sorted(n for n in names if n in big)
        adopted = [n for n in names if n[0].startswith("adopted")]
        exp = [n for n in names if not n[0].startswith("adopted")]
        if adopted and exp:
            if all(by_name[n]["kind"] == "def" for n in names):   # definitions: a signature is not a body
                for ns in grouped(names, by_name):
                    if len({n[0].startswith("adopted") for n in ns}) > 1:
                        add("already_adopted", ns, {"statement_key": key, "exact": True, "same_body": True}, bonus=1.0)
                continue
            add("already_adopted", adopted + exp, {"statement_key": key, "exact": True}, bonus=1.0)
            continue
        if len({n for _, n in names}) < 2:   # one declaration (possibly in several experimental commits)
            continue
        if all(by_name[n]["kind"] == "def" for n in names):
            for ns in grouped(names, by_name):
                if len({x for _, x in ns}) > 1:
                    add("duplicate", ns, {"statement_key": key, "same_body": True})
            continue
        add("duplicate", names, {"statement_key": key})
    log(f"sweep: duplicates done {time.time() - t0:.1f}s")

    # generalizations / equivalences among theorems
    seen_pairs = set()
    gen = defaultdict(list)
    for gk in sorted(thm):
        g = idx.stmts[gk]
        cset = idx.candidates(g.consts)
        for sk in sorted(cset):
            if sk == gk or sk not in thm or sk[1] == gk[1]:
                continue
            s = idx.stmts[sk]
            if g.head is not None and s.head != g.head:
                continue
            if g.key == s.key:
                continue
            r = ST.instance_of(g, s)
            if r is not None:
                gen[gk].append((sk, r))
    log(f"sweep: instance_of pass {time.time() - t0:.1f}s")
    for gk, lst in gen.items():
        for sk, r in lst:
            if (sk, gk) in seen_pairs:
                continue
            back = any(x == gk for x, _ in gen.get(sk, []))
            sd, gd = by_name[sk], by_name[gk]
            if back:
                seen_pairs.add((gk, sk))
                kind = "equivalent"
            else:
                kind = "generalization"
            # already reused: the specific one's proof cites the general one (or vice versa for equivalents)
            if gk[1] in (sd.get("value_refs") or []) or (back and sk[1] in (gd.get("value_refs") or [])):
                continue
            exp_g, exp_s = (not k[0].startswith("adopted") for k in (gk, sk))
            if exp_s and not exp_g:
                kind = "already_adopted"
            elif exp_g and not exp_s:
                pass  # an experimental generalization of an adopted result: keep as generalization
            add(kind, [gk, sk], {"general": gk[1], "specific": sk[1], "binding": r["binding"],
                                 "extra_binders_of_specific": r["extra"]},
                bonus=0.5 * len(r["extra"]))
    log(f"sweep: generalizations done {time.time() - t0:.1f}s")

    # unused assumptions: only what is a hypothesis for certain (without the facts, whether a binder is a
    # proposition is not known, and nothing is reported)
    for k in sorted(thm):
        props = by_name[k].get("props") or ""
        un = [b for b in by_name[k].get("unused") or []
              if b[2] == "d" and props[b[0]:b[0] + 1] == "1" and not b[1].startswith("_") and "._@" not in b[1]]
        if un:
            add("unused_assumption", [k], {"binders": un}, bonus=0.3 * len(un))

    # shared proofs and repeated constructions (same reference sets, different modules)
    by_refs = defaultdict(list)
    for k in sorted(big):
        d = by_name[k]
        vr = tuple(sorted(set(d.get("value_refs") or []) - {k[1]}))
        if d["kind"] == "theorem" and len(vr) >= 4:
            by_refs[("shared_proof", vr)].append(k)
        elif d["kind"] == "def" and idx.stmts[k].nb and len(vr) >= 5 and (d.get("body") is None or d["body"] >= MIN_BODY):
            by_refs[("repeated_construction", vr)].append(k)
    for (kind, vr), ks in by_refs.items():
        if len({by_name[k]["module"] for k in ks}) > 1 and len(ks) <= 12:
            if kind == "repeated_construction" and sum(top(c) in own_roots for c in vr) < 2 and \
                    len({idx.stmts[k].key for k in ks}) == len(ks):
                continue
            keys = [set(by_name[k].get("body_keys") or ()) for k in ks]
            if kind == "repeated_construction" and keys[0] and all(x & keys[0] for x in keys):
                continue                                    # the same definition: reported as a duplicate
            add(kind, sorted(ks), {"common_refs": list(vr)})

    def instances(tree, known, me=None):
        """Theorems that are instances of a statement, with the hypotheses they carry beyond it."""
        try:
            g = ST.Stmt("", tree)
        except RecursionError:
            return
        if not g.consts:
            return
        for sk in sorted(idx.candidates(g.consts)):
            s = idx.stmts[sk]
            if sk not in thm or sk == me or sk[1] in known or (g.head is not None and s.head != g.head):
                continue
            r = ST.instance_of(g, s)
            if r is not None:
                yield sk, r

    # theorems that may settle part of an open statement
    for q in questions:
        for sk, r in instances(q["tree"], set(q.get("known") or ())):
            add("answers_question", [sk], {"question": q["id"], "title": (q.get("title") or "")[:300],
                                           "extra_binders_of_theorem": r["extra"]}, bonus=1.0 - 0.2 * len(r["extra"]))
    # hypotheses a proved limit may show to be needed: the limit denies G, and S is G with more hypotheses
    for k in sorted(k for k in by_name if by_name[k].get("denies") is not None):
        for sk, r in instances(by_name[k]["denies"], set(), k):
            props = by_name[sk].get("props") or ""
            extra = [j for j in r["extra"] if props[j:j + 1] == "1"]
            if extra:
                add("limit_on_hypothesis", [k, sk], {"limit": k[1], "theorem": sk[1], "hypotheses_of_theorem": extra},
                    bonus=1.0 if len(extra) == 1 else 0.0)

    # Mathlib-shaped: adopted theorems whose statements mention no constant of the build's own roots
    for k in sorted(thm):
        if not k[0].startswith("adopted"):
            continue
        cs = idx.stmts[k].consts
        if cs and idx.stmts[k].nb > 0 and not any(top(c) in own_roots for c in cs):
            add("mathlib_shaped", [k], {"constants": sorted(cs)})

    # rank, cap per kind
    cands.sort(key=lambda c: (-c["score"], c["kind"], c["fingerprint"]))
    out, per = [], defaultdict(int)
    for c in cands:
        if per[c["kind"]] < limit_per_kind:
            out.append(c)
            per[c["kind"]] += 1
    counts = defaultdict(int)
    for c in cands:
        counts[c["kind"]] += 1
    return {"schema": SCHEMA, "secs": round(time.time() - t0, 1), "statements": len(idx.stmts),
            "counts": dict(counts), "candidates": out}
