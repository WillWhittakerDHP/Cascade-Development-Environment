#!/usr/bin/env python3
"""The one current population for structural search (gateway/cascade_gateway/population.py, CASCADE-POPULATION-1)
and its use by search_theorems pattern/related (inspect.search_structure). Offline: a hand-built population directory
stands in for what CascadeMemory/consolidation/population.py writes. Run: python3 CascadeServer/tests/population_test.py
"""
import hashlib
import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "gateway"))
from cascade_gateway import inspect as I, population as PO, structure as ST  # noqa: E402

fails = 0


def check(cond, label):
    global fails
    print(("PASS " if cond else "FAIL ") + label)
    fails += 0 if cond else 1


BID = "9.9.9+lean4.36.0-test"
REV = "abcdef0123456789abcdef0123456789abcdef01"
# research R.A: ∀ (a b : M.T), M.R a b      research R.B: ∀ (x : M.T), M.Q → M.R x x (R.A instantiated, one extra hyp)
ROWS = [
    {"name": "R.A", "kind": "theorem", "module": "Res.A", "file": "CascadeMemory/Successor/Res/A.lean", "line": 3,
     "type": "∀ (a b : M.T), M.R a b", "tier": "research", "unit": "research:Res/A", "value_refs": [],
     "stree": ["A", "d", "M.T", ["A", "d", "M.T", ["@", "M.R", 1, 0]]], "unused": []},
    {"name": "R.B", "kind": "theorem", "module": "Res.B", "file": "CascadeMemory/Successor/Res/B.lean", "line": 7,
     "type": "∀ (x : M.T), M.Q → M.R x x", "tier": "research", "unit": "research:Res/B", "value_refs": ["R.A"],
     "stree": ["A", "d", "M.T", ["A", "d", "M.Q", ["@", "M.R", 1, 1]]], "unused": [[1, "h", "d"]]},
    {"name": "R.A.match_1", "kind": "def", "module": "Res.A", "file": "x", "tier": "research", "unit": "u",
     "stree": "M.T", "type": ""},                                            # generated: never indexed
    {"name": "R.Ind", "kind": "inductive", "module": "Res.A", "file": "x", "tier": "research", "unit": "u",
     "stree": "Type", "type": ""},                                           # not a theorem or definition
]
LEFT = [{"unit": "research:Res/Bad", "file": "CascadeMemory/Successor/Res/Bad.lean", "state": "failed",
         "why": "failed", "first_error": "unknown identifier"},
        {"unit": "research:Res/Inv", "file": "CascadeMemory/Successor/Res/Inv.lean", "state": "failed",
         "why": "negative control or declared history"}]


def write_population(d: Path, foundation=BID, rows=ROWS, schema=PO.SCHEMA, tamper=False):
    d.mkdir(parents=True, exist_ok=True)
    raw = "".join(json.dumps(r) + "\n" for r in rows)
    (d / "structure.jsonl").write_text(raw)
    sha = hashlib.sha256(raw.encode()).hexdigest()
    meta = {"schema": schema, "population": "current", "describes": "test population", "tree_root": "T",
            "revision": REV, "foundation": foundation, "generated_at": "2026-12-19T00:00:00Z",
            "dump": {"index_sha256": "d" * 64},
            "structure": {"file": "structure.jsonl", "sha256": ("0" * 64) if tamper else sha, "records": len(rows),
                          "by_tier": {"research": len(rows)}},
            "coverage": {"units": 2, "by_tier": {"research": 2}, "left_out": LEFT, "left_out_count": len(LEFT)}}
    (d / "POPULATION.json").write_text(json.dumps(meta))
    return d


with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    pdir = write_population(tmp / "pop")

    # --- loading, states and labels
    pop, why = PO.load(pdir)
    check(pop is not None and why is None, "a population is read")
    check(sorted(k[1] for k, _, _ in pop.recs) == ["R.A", "R.B"],
          "generated declarations and non-theorem kinds are not indexed (as the adopted index does)")
    check({k[0] for k, _, _ in pop.recs} == {"research:" + REV[:12]}, "corpus is <tier>:<revision>")
    check(not pop.has_foundation(), "a population traced without its foundation tier says so")
    lab = pop.label()
    check(lab["name"] == "current" and lab["revision"] == REV and lab["foundation"] == BID and
          lab["generated_at"] and lab["dump"] == "d" * 64, "the label names population, revision, build, time, dump")
    check(lab["coverage"]["left_out_count"] == 2 and lab["coverage"]["left_out"][0]["first_error"] and
          lab["coverage"]["left_out"][1]["why"].startswith("negative control"),
          "coverage limits: each unit left out with its first error or reason")
    p2, lab2 = PO.state(pdir, "another-build")
    check(p2 is None and lab2["state"] == "stale" and "another-build" in lab2["why"],
          "a population of another foundation build is not served: stale, with the reason")
    p3, lab3 = PO.state(tmp / "none", BID)
    check(p3 is None and lab3["state"] == "absent", "no population: absent, with the reason")
    p4, why4 = PO.load(write_population(tmp / "tampered", tamper=True))
    check(p4 is None and "does not match" in why4, "a structure file that does not match its digest is refused")
    p5, why5 = PO.load(write_population(tmp / "schema", schema="OTHER-1"))
    check(p5 is None and "OTHER-1" in why5, "another schema is refused")
    for bad in ("workspace:../foo", "workspace:", "rev:abc", "revision:HEAD", ""):
        try:
            PO.check_name(bad)
            check(False, f"population {bad!r} refused")
        except ValueError:
            check(True, f"population {bad!r} refused")
    check(PO.check_name("workspace:foo") and PO.check_name("revision:" + "a" * 40), "a workspace or a revision may be named")
    check(PO.check_name(None) is None and PO.check_name("current") == "current", "None and current accepted")

    # --- queries
    si = pop.index()
    check(PO.constants_only("M.R") == ["M.R"] and PO.constants_only("M.R, M.Q") == ["M.R", "M.Q"] and
          PO.constants_only("M.R ?x") is None and PO.constants_only("?a = ?b") is None,
          "constant-only queries are recognized (Loogle's comma form)")
    shown, hits = PO.pattern(si, "M.R ?x ?x", 10)
    check([k[1] for k, _ in hits] == ["R.B"] and hits[0][1] == "conclusion", "structural pattern (non-linear)")
    shown, hits = PO.pattern(si, "M.R", 10)
    check(sorted(k[1] for k, _ in hits) == ["R.A", "R.B"] and {w for _, w in hits} == {"mentions"},
          "a bare constant finds every statement mentioning it, applied (before: only unapplied occurrences)")
    shown, hits = PO.pattern(si, "Q, R", 10)
    check([k[1] for k, _ in hits] == ["R.B"] and shown == "M.Q, M.R", "a list of constants by unique suffix: all")
    try:
        PO.pattern(si, "Nope", 10)
        check(False, "unknown constant refused")
    except ValueError as e:
        check("not a constant" in str(e), "unknown constant refused")
    r = PO.related(si, PO.find(si, "R.B"))
    check([k[1] for k, _ in r["generalizations"]] == ["R.A"] and not r["specializations"],
          "related: R.A generalizes R.B")

    # --- search_theorems over the population (inspect), with a stand-in adopted index holding the foundation
    F = ("adopted:" + BID, "F.C")
    f_tree = ["A", "d", "M.T", ["@", "M.R", 0, 0]]                 # foundation F.C: ∀ x, M.R x x

    class FakeIdx:
        decls = {"F.C": {"name": "F.C", "kind": "theorem", "module": "Fnd", "type": "∀ x, M.R x x"}}
        _struct_recs = [(F, f_tree, {"unused": []})]
        struct = ST.StructIndex(_struct_recs)

    ident = {"build_id": BID, "release": "9.9.9"}
    I.resolve_build = lambda build=None, release=None: ("9.9.9+lean4.36.0", ident)
    I.ref_index = lambda ident: (FakeIdx(), {"state": "served"})
    os.environ["CASCADE_POPULATION_DIR"] = str(pdir)
    res = I.search_theorems("M.R ?x ?x", match="pattern")
    check(res["population"]["name"] == "current" and res["population"]["state"] == "served" and
          res["population"]["revision"] == REV, "pattern answers from the current population and names it")
    names = {x["name"]: x for x in res["results"]}
    check(set(names) == {"R.B", "F.C"} and names["R.B"]["file"].endswith("Res/B.lean") and
          names["R.B"]["corpus"].startswith("research:") and names["F.C"]["module"] == "Fnd",
          "the foundation (from the adopted index) and the research tree are searched together, rows labelled")
    rel = I.search_theorems("R.B", match="related")
    gen = {x["name"]: x for x in rel["generalizations"]}
    check(set(gen) == {"R.A", "F.C"} and gen["R.A"]["cites"] and not gen["F.C"]["cites"] and
          rel["unused_binders"] == [[1, "h", "d"]] and rel["population"]["name"] == "current",
          "related over the population: generalizations from both tiers, cites, unused hypothesis")
    rel2 = I.search_theorems("F.C", match="related")
    check([x["name"] for x in rel2["generalizations"]] == ["R.A"] and
          [x["name"] for x in rel2["specializations"]] == ["R.B"],
          "related crosses tiers: a foundation theorem's generalization and specialization in the research tree")
    try:
        I.search_theorems("Nope.X", match="related")
        check(False, "related: unknown declaration refused")
    except I.C.GatewayError as e:
        check("current population" in str(e), "related: an unknown declaration is refused, naming the population")
    # --- the textual modes read the same population
    lookup = I.C.directory_lookup
    I.C.directory_lookup = lambda q, b, n: {"results": [
        {"name": "F.C", "kind": "theorem", "module": "Fnd"}, {"name": "Mathlib.R.Ax", "kind": "theorem", "module": "M"}]}
    nm = I.search_theorems("R.A", match="name")
    check([x["name"] for x in nm["results"]][0] == "R.A" and nm["results"][0]["file"].endswith("Res/A.lean")
          and "Mathlib.R.Ax" in [x["name"] for x in nm["results"]] and nm["population"]["name"] == "current",
          "name: the corpus's exact match first, with its file, Mathlib's names after it")
    check("R.Ind" in [x["name"] for x in I.search_theorems("Ind", match="name")["results"]], "name: structures and inductive types too")
    ad = I.search_theorems("R.A", match="name", population="adopted")
    check("R.A" not in [x["name"] for x in ad["results"]] and ad["population"]["name"] == "adopted", "name: population=adopted leaves the corpus out")
    I.C.directory_lookup = lookup
    FakeIdx.shapes = {"of": {"F.C": I.SH.shape("∀ x, M.R x x")}, "by": {I.SH.shape("∀ x, M.R x x")[0]: ["F.C"]}, "secs": 0}
    stm = I.search_theorems("M.R M.Q", match="statement")
    check([x["name"] for x in stm["results"]] == ["R.B"] and stm["results"][0]["corpus"].startswith("research:"), "statement: the corpus's statements")
    sh = I.search_theorems("∀ (u v : K.S), K.P u v", match="shape")
    check([x["name"] for x in sh["results"]] == ["R.A"], "shape: a statement written with other names finds the corpus's")
    check(I.search_theorems("R.A", match="shape")["query_kind"] == "declaration", "shape: a corpus declaration as the query")
    os.environ["CASCADE_POPULATION_DIR"] = str(tmp / "none")
    fb = I.search_theorems("M.R", match="statement")
    check([x["name"] for x in fb["results"]] == ["F.C"] and fb["population"]["name"] == "adopted"
          and "no current population" in fb["population"]["current_population"]["why"], "without one: the adopted build, saying why")
    os.environ["CASCADE_POPULATION_DIR"] = str(pdir)

    for bad, label in (({"population": "workspace:x"}, "an unserved population name"),
                       ({"population": "workspace:x", "match": "name"}, "the same in a textual mode")):
        try:
            I.search_theorems("M.R", **{"match": "pattern", **bad})
            check(False, f"refused: {label}")
        except I.C.GatewayError:
            check(True, f"refused: {label}")
    os.environ["CASCADE_POPULATION_DIR"] = str(tmp / "none")
    try:
        I.search_theorems("M.R ?x ?x", match="pattern", population="current")
        check(False, "population=current without a served population is refused")
    except I.C.GatewayError as e:
        check("no current population" in str(e), "population=current without a served population is refused")
    os.environ["CASCADE_POPULATION_DIR"] = str(write_population(tmp / "stale", foundation="old-build"))
    try:
        I.search_theorems("M.R", match="pattern", population="current")
        check(False, "population=current with a stale population is refused")
    except I.C.GatewayError as e:
        check("not the active" in str(e), "population=current with a stale population is refused, saying why")

print(f"{fails} failure(s)")
sys.exit(1 if fails else 0)
