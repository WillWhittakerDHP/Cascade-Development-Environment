"""Deterministic structural sweep over a corpus of declarations (CASCADE-SWEEP-1).

Input: declaration records as the served reference index and the experimental cache hold them (name, kind, module,
type, doc, type_refs, value_refs, and the structural fields `stree`/`unused` of CASCADE-STREE-1), each with a
`corpus` label: "adopted:<build_id>" or "experimental:<commit>:<path>". Output: ranked candidates, each with a
fingerprint that does not change while the statements involved do not change, so a candidate already examined or
rejected is recognized in later runs.

Kinds (all read off the trees and reference lists; none is a mathematical judgement):
  duplicate            two declarations with the same statement up to binder names and instances
  equivalent           each statement follows from the other by instantiation (same up to renaming/reordering)
  generalization       S follows from G by instantiation; `extra` lists S's binders G does without
  unused_assumption    a theorem's proof never uses a binder its statement does not otherwise need
  shared_proof         two theorems in different modules whose proofs cite the same set of results (≥ 4)
  repeated_construction  two definitions in different modules whose bodies cite the same set of constants (≥ 5)
  experimental_in_adopted  an experimental statement that is an instance of (or equal to) an adopted one
  mathlib_shaped       an adopted theorem whose statement mentions no Cascade constant (to check against Mathlib)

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
KIND_WEIGHT = {"duplicate": 10, "equivalent": 9, "experimental_in_adopted": 9, "answers_question": 8,
               "generalization": 7, "unused_assumption": 6, "shared_proof": 4, "repeated_construction": 3,
               "mathlib_shaped": 2}
MIN_NODES = 8          # statements smaller than this are too generic to report (x = x, True, ...)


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


def top(module):
    return (module or "").split(".")[0]


def run(decls, own_roots, limit_per_kind=2000, log=print, questions=()):
    """decls: list of records (dicts) with `corpus`. own_roots: top-level module names of the adopted build
    (Cascade, Organization, ...). questions: open research questions as {"id", "title", "names" (identifiers the
    question writes in backticks), "cites" (declarations it already cites)}. Returns {"schema", "counts", "secs",
    "candidates": [...]}, ranked."""
    t0 = time.time()
    by_name = {}
    for d in decls:
        if d.get("stree") is None or d.get("aux") or d.get("kind") not in ("theorem", "def", "opaque", "axiom"):
            continue
        if not own(d["name"]):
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

    big = {k for k, st in idx.stmts.items() if size(by_name[k]["stree"]) >= MIN_NODES}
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
                body = lambda n: tuple(sorted(set(by_name[n].get("value_refs") or []) - {n[1]}))
                same = {body(a) for a in adopted} & {body(e) for e in exp}
                if not same:
                    continue
                ns = [n for n in adopted + exp if body(n) in same]
                add("experimental_in_adopted", ns, {"statement_key": key, "exact": True, "same_body_constants": True},
                    bonus=1.0)
                continue
            add("experimental_in_adopted", adopted + exp, {"statement_key": key, "exact": True}, bonus=1.0)
            continue
        if len({n for _, n in names}) < 2:   # one declaration (possibly in several experimental commits)
            continue
        if all(by_name[n]["kind"] == "def" for n in names):
            groups = defaultdict(list)
            for n in names:
                groups[tuple(sorted(set(by_name[n].get("value_refs") or []) - {n[1]}))].append(n)
            for vr, ns in groups.items():
                if len({x for _, x in ns}) > 1:
                    add("duplicate", ns, {"statement_key": key, "same_body_constants": True})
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
            exp_g, exp_s = gk[0].startswith("experimental"), sk[0].startswith("experimental")
            if exp_s and not exp_g:
                kind = "experimental_in_adopted"
            elif exp_g and not exp_s:
                pass  # an experimental generalization of an adopted result: keep as generalization
            add(kind, [gk, sk], {"general": gk[1], "specific": sk[1], "binding": r["binding"],
                                 "extra_binders_of_specific": r["extra"]},
                bonus=0.5 * len(r["extra"]))
    log(f"sweep: generalizations done {time.time() - t0:.1f}s")

    # unused assumptions
    for k in sorted(thm):
        un = by_name[k].get("unused") or []
        if un:
            # an unused instance argument is a lint, an unused hypothesis is mathematics: rank the first lower
            props = [b for b in un if b[2] != "c"]
            add("unused_assumption", [k], {"binders": un}, bonus=0.3 * len(props) - (0 if props else 2.0))

    # shared proofs and repeated constructions (same reference sets, different modules)
    by_refs = defaultdict(list)
    for k in sorted(big):
        d = by_name[k]
        vr = tuple(sorted(set(d.get("value_refs") or []) - {k[1]}))
        if d["kind"] == "theorem" and len(vr) >= 4:
            by_refs[("shared_proof", vr)].append(k)
        elif d["kind"] == "def" and len(vr) >= 5:
            by_refs[("repeated_construction", vr)].append(k)
    for (kind, vr), ks in by_refs.items():
        if len({by_name[k]["module"] for k in ks}) > 1 and len(ks) <= 12:
            add(kind, sorted(ks), {"common_refs": list(vr)})

    # results that may bear on open questions: theorems whose statements mention every constant (at least two) a
    # question names, when there are few of them and the question does not already cite them
    consts = sorted(idx.by_const)
    for q in questions:
        need = set()
        for tok in dict.fromkeys(q.get("names") or []):
            tok = tok.strip().strip("`")
            if tok in idx.by_const:
                need.add(tok)
            else:
                hits = [c for c in consts if c.endswith("." + tok)] if tok and "." not in tok[:1] else []
                if len(hits) == 1:
                    need.add(hits[0])
        if len(need) < 2:
            continue
        cited = set(q.get("cites") or [])
        found = sorted(k for k in idx.candidates(need) if k in thm and k[1] not in cited)
        if 1 <= len(found) <= 5:
            add("answers_question", found, {"question": q["id"], "title": (q.get("title") or "")[:200],
                                            "constants": sorted(need)}, bonus=(5 - len(found)) * 0.3)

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
