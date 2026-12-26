"""Served reference index (decision sheet D1): assembly (deploy/ref_index.py) and the gateway's reading of it.

Offline: a small DeclTrace-shaped trace stands in for a build. The real index is exercised by e2e step `deps`, which
compares index answers with the probe's.
"""
import asyncio
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "gateway"))
from cascade_gateway import inspect as I  # noqa: E402

fails = 0


def check(cond, label):
    global fails
    print(("PASS " if cond else "FAIL ") + label)
    fails += 0 if cond else 1


BID = "9.9.9+lean4.36.0-test"
PRIV = "_private.M.0.M.helper"
TRACE = [
    {"record": "module", "module": "M", "imports": ["Init"]},
    {"record": "module", "module": "N", "imports": ["M"]},
    # A's proof uses B directly, D only inside its matcher, and a private helper
    {"record": "decl", "name": "M.A", "kind": "theorem", "module": "M", "type": "P", "doc": "the A theorem",
     "type_refs": ["M.P"], "value_refs": ["M.B", "M.A.match_1", "private:M.helper", "Nat.succ"]},
    {"record": "decl", "name": "M.A.match_1", "kind": "def", "module": "M", "type": "", "doc": "",
     "type_refs": [], "value_refs": ["M.D", "Nat.casesOn"]},
    {"record": "decl", "name": "M.B", "kind": "theorem", "module": "M", "type": "Icc count", "doc": "",
     "type_refs": [], "value_refs": [],
     # ∀ (a b : M.T), M.R a b   (structural fields, CASCADE-STREE-1)
     "stree": ["A", "d", "M.T", ["A", "d", "M.T", ["@", "M.R", 1, 0]]], "unused": []},
    {"record": "decl", "name": "M.D", "kind": "def", "module": "M", "type": "", "doc": "", "type_refs": [],
     "value_refs": []},
    {"record": "decl", "name": "M.P", "kind": "def", "module": "M", "type": "Prop", "doc": "", "type_refs": [],
     "value_refs": []},
    {"record": "decl", "name": PRIV, "kind": "theorem", "module": "M", "private": True, "type": "", "doc": "",
     "type_refs": [], "value_refs": ["M.B"]},
    # E uses A in its statement; F uses E inside its proof
    {"record": "decl", "name": "N.E", "kind": "theorem", "module": "N", "type": "about A", "doc": "",
     "type_refs": ["M.A"], "value_refs": []},
    {"record": "decl", "name": "N.F", "kind": "theorem", "module": "N", "type": "", "doc": "uses the count of Icc",
     "type_refs": [], "value_refs": ["N.E"],
     # ∀ (x : M.T), M.Q → M.R x x, whose proof never uses the hypothesis
     "stree": ["A", "d", "M.T", ["A", "d", "M.Q", ["@", "M.R", 1, 1]]], "unused": [[1, "h", "d"]]},
]

with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    # --- assembly
    (tmp / "trace.jsonl").write_text("\n".join(json.dumps(r) for r in TRACE) + "\n")
    proj = tmp / "project"
    (proj / "META").mkdir(parents=True)
    (proj / "META" / "modules.toml").write_text('["M"]\nlayer = "theory"\nrole = "m"\nbook = "I"\n')
    (tmp / "body.lean").write_text("-- DeclTrace body stand-in\n")
    ident = {"build_id": BID, "release": "9.9.9", "lean_version": "4.36.0", "source": {"id": "9.9.9"},
             "lean_files": {"tree_sha256": "t1"}}
    (tmp / "identity.json").write_text(json.dumps(ident))
    out = tmp / "directory" / BID / "refs"
    out.mkdir(parents=True)
    r = subprocess.run([sys.executable, "-I", str(HERE / "deploy" / "ref_index.py"), str(tmp / "trace.jsonl"),
                        str(tmp / "identity.json"), str(proj), str(tmp / "body.lean"), str(out)],
                       capture_output=True, text=True)
    check(r.returncode == 0, "ref_index.py assembles the index" + (f": {r.stderr[-300:]}" if r.returncode else ""))
    meta = json.loads((out / "META.json").read_text())
    check(meta["schema"] == I.REF_SCHEMA and meta["build_id"] == BID and meta["declarations"] == 8 and
          meta["auxiliaries"] == 1 and meta["lean_tree_sha256"] == "t1", "META: schema, build, counts, tree")
    recs = {json.loads(l)["name"]: json.loads(l) for l in (out / "references.jsonl").read_text().splitlines()}
    check(recs["M.A.match_1"]["aux"] and recs[PRIV]["aux"] is False and recs["M.A"]["book"] == "I" and
          recs["N.E"]["layer"] is None, "aux flag (matcher yes, private user lemma no) and module classification")
    check(not any("stree" in r or "unused" in r for r in recs.values()), "structural fields leave references.jsonl")
    srec = {json.loads(l)["name"]: json.loads(l) for l in (out / "structure.jsonl").read_text().splitlines()}
    check(set(srec) == {"M.B", "N.F"} and srec["N.F"]["unused"] == [[1, "h", "d"]] and
          meta["structure"]["records"] == 2 and meta["structure"]["sha256"] ==
          hashlib.sha256((out / "structure.jsonl").read_bytes()).hexdigest(), "structure.jsonl and its META entry")
    for n, want in (("M.A.match_1", True), ("M.A._f", True), ("M.A.eq_1", True), ("M.A.eq_def", False),
                    ("Cascade.Answer.Field.eq_iff_forall", False), ("_private.M.0.M.x.match_2", True)):
        check(I.is_aux(n) is want, f"is_aux({n}) = {want} (Lean's isInternalDetail)")

    # --- prepare
    lib = tmp / "proj2" / ".lake" / "build" / "lib" / "lean"
    for m in ("Cascade/A", "Cascade/B/C", "Main", "Docs", "Audit"):
        (lib / m).parent.mkdir(parents=True, exist_ok=True)
        (lib / (m + ".olean")).write_text("")
    w = tmp / "w"
    w.mkdir()
    (w / "DeclTrace.body.lean").write_text("-- body\n")
    subprocess.run([sys.executable, "-I", str(HERE / "deploy" / "ref_index.py"), "--prepare", str(tmp / "proj2"),
                    str(w)], check=True)
    trace = (w / "Trace.lean").read_text()
    check("import Cascade.B.C\n" in trace and "import Main" not in trace and "import Docs" not in trace and
          trace.rstrip().endswith("-- body") and "#cascade_private_trace" not in trace,
          "--prepare: library modules imported, executables excluded, then DeclTrace's body (which records private "
          "declarations itself since CascadeLab 1.12.0; the server's supplement is gone)")
    check((w / "roots.txt").read_text() == "Audit,Cascade", "--prepare: roots")

    # --- the gateway reads it
    I.C.DIRECTORY = tmp / "directory"
    gident = {"build_id": BID, "release": "9.9.9", "lean_files": {"tree_sha256": "t1"}}
    idx, st = I.ref_index(gident)
    check(idx is not None and st["state"] == "served" and st["extractor"]["sha256"], "served, with provenance")
    check(idx.refs("M.A")[1].count(PRIV) == 1, "private reference normalized to the constant's own name")
    check(idx.expanded("M.A") == {"M.B", "M.D", PRIV, "Nat.succ", "Nat.casesOn", "M.P"},
          "direct references expand through a matcher the index keeps")
    ub = {h["name"]: h for h in idx.used_by("M.D", False)}
    check(set(ub) == {"M.A"} and ub["M.A"]["in_value"], "used_by through a matcher")
    ubt = {h["name"]: h for h in idx.used_by("M.B", True)}
    check(ubt["M.A"]["distance"] == 1 and ubt["N.E"]["distance"] == 2 and ubt["N.E"]["in_type"] and
          ubt["N.F"]["distance"] == 3 and ubt["N.F"]["through"] == "N.E" and PRIV in ubt,
          "transitive used_by: distances, flags, path, private user")
    reached, ext = idx.reach("N.F")
    rd = {x["name"]: x for x in reached}
    check(rd["N.E"]["distance"] == 1 and rd["M.A"]["distance"] == 2 and rd["M.D"]["distance"] == 3 and
          "Nat.succ" in ext and "M.A.match_1" not in rd, "forward closure, auxiliaries looked through")

    # honest states
    check(I.ref_index({**gident, "build_id": "other"})[1]["state"] == "unavailable", "missing index: unavailable")
    bad = {**gident, "lean_files": {"tree_sha256": "t2"}}
    s2 = I.ref_index(bad)[1]
    check(s2["state"] == "stale" and "source tree" in s2["why"], "changed source tree: stale")
    m2 = dict(meta, references_sha256="0" * 64)
    (out / "META.json").write_text(json.dumps(m2))
    (out / "references.jsonl").write_text((out / "references.jsonl").read_text() + "\n")   # new file identity
    s3 = I.ref_index(gident)[1]
    check(s3["state"] == "stale" and "digest" in s3["why"], "altered file: stale, never served")
    (out / "references.jsonl").write_text((out / "references.jsonl").read_text().rstrip("\n") + "\n")
    meta["references_sha256"] = hashlib.sha256((out / "references.jsonl").read_bytes()).hexdigest()
    (out / "META.json").write_text(json.dumps(meta))

    # trace_dependencies / search_theorems choose the index for whole-library questions and say so
    I.resolve_build = lambda build=None, release=None: ("9.9.9+lean4.36.0", gident)
    I.index_row = lambda name, build_id: {"name": name, "kind": "theorem", "module": "M"}
    I.index_rows = lambda names, build_id: {}
    I._own_modules = lambda ident: ["M", "N"]
    probes = []

    async def fake_probe(ident, code, timeout=900):
        probes.append(code)
        return {"used_by": [], "own_constants": 0}, 0.1, {}

    I._probe = fake_probe
    run = asyncio.run
    r1 = run(I.trace_dependencies("M.B", "used_by", transitive=True))
    check(r1["answered_from"] == "index" and r1["index"]["state"] == "served" and not probes and
          {h["name"] for h in r1["used_by"]} == {"M.A", "N.E", "N.F", PRIV}, "used_by answered from the index")
    check(next(h for h in r1["used_by"] if h["name"] == PRIV).get("private") is True, "private user flagged")
    r2 = run(I.trace_dependencies("M.B", "used_by", method="probe"))
    check(r2["answered_from"] == "probe" and len(probes) == 1, "method=probe forces the probe")
    r3 = run(I.trace_dependencies("N.F", transitive=True))
    check(r3["answered_from"] == "index" and {x["name"] for x in r3["reached"]} >= {"N.E", "M.A", "M.B"},
          "uses transitive from the index")
    I.C.DIRECTORY = tmp / "nowhere"
    r4 = run(I.trace_dependencies("M.B", "used_by"))
    check(r4["answered_from"] == "probe" and r4["index"]["state"] == "unavailable",
          "no index: the probe answers and the reply says why")
    try:
        run(I.trace_dependencies("M.B", "used_by", method="index"))
        check(False, "method=index without an index is refused")
    except I.C.GatewayError as e:
        check("unavailable" in str(e), "method=index without an index is refused, naming the state")
    I.C.DIRECTORY = tmp / "directory"
    s = I.search_theorems("count icc", match="statement")
    check([x["name"] for x in s["results"]] == ["M.B"] and s["index"]["state"] == "served", "statement search")
    d = I.search_theorems("Icc count", match="docstring")
    check([x["name"] for x in d["results"]] == ["N.F"], "docstring search (all words, any order)")
    rel = I.search_theorems("M.B", match="related")
    check([x["name"] for x in rel["specializations"]] == ["N.F"] and rel["specializations"][0]["extra"] == [1] and
          not rel["generalizations"], "related: N.F is a specialization of M.B, carrying one extra hypothesis")
    rel2 = I.search_theorems("N.F", match="related")
    check([x["name"] for x in rel2["generalizations"]] == ["M.B"] and rel2["unused_binders"] == [[1, "h", "d"]],
          "related: M.B generalizes N.F; N.F's unused hypothesis reported")
    pat = I.search_theorems("R ?x ?x", match="pattern")
    check([x["name"] for x in pat["results"]] == ["N.F"] and pat["results"][0]["where"] == "conclusion",
          "pattern: a non-linear pattern (constant by unique suffix) finds N.F only")
    for bad_q, why in (("Nope ?x", "not a constant"), ("(M.R ?x", "parentheses")):
        try:
            I.search_theorems(bad_q, match="pattern")
            check(False, f"bad pattern refused ({why})")
        except I.C.GatewayError as e:
            check(why in str(e), f"bad pattern refused ({why})")

    # --- the sweep store: deterministic runs, the same candidates for everybody
    CA = __import__("cascade_gateway.candidates", fromlist=["x"])
    CA.ROOT = tmp / "sweep"; CA.RUNS = CA.ROOT / "runs"; CA.LATEST = CA.ROOT / "latest.json"

    recs = {k[1]: t for k, t, _ in I.ref_index(I.resolve_build(None, None)[1])[0]._struct_recs}
    CA.open_questions = lambda: [{"id": "M.asked", "title": "M.B, asked", "tree": recs["M.B"], "known": ["M.B"]}]
    CA.SW.MIN_NODES = 1
    s1 = run(CA.run_sweep())
    s2 = run(CA.run_sweep())
    check(s1["candidates"] > 0 and s2.get("unchanged") and s2["run"] == s1["run"],
          "sweep: a run is identified by its inputs; unchanged inputs do not run again")
    kinds = {c["kind"] for c in CA.latest_run()["candidates"]}
    check({"generalization", "answers_question"} <= kinds and "unused_assumption" not in kinds,
          f"sweep: generalizations and leads on an open statement; without the facts no unused assumption ({sorted(kinds)})")
    lone = [c for c in CA.latest_run()["candidates"]
            if c["kind"] == "duplicate" and len({m["name"] for m in c["members"]}) < 2]
    check(not lone, f"sweep: no duplicate has a single declaration ({lone[:2]})")
    l1 = CA.list_candidates(limit=100)
    first = l1["results"][0]
    names = [x["name"] for x in first["members"]]
    leads = CA.for_names(names, limit=100)
    # what somebody thought of a candidate, left in the store as earlier versions kept it
    (CA.ROOT / "ledger.json").write_text(json.dumps({c["fingerprint"]: {"state": "rejected", "marks": [{"state": "rejected", "by": "PLANTED-MARK"}]}
                                                     for c in l1["results"]}))
    again = CA.list_candidates(limit=100)
    check(l1["total"] == s1["candidates"] and again == l1 and CA.for_names(names, limit=100) == leads
          and first["fingerprint"] in {x["fingerprint"] for x in leads}, "sweep: what one reader was shown or thought takes no candidate from the next")
    check("PLANTED-MARK" not in json.dumps([again, leads]) and not {"state", "ledger", "marks"} & {k for x in [*again["results"], *leads] for k in x},
          "sweep: and no candidate carries anybody's judgment")
    page = CA.list_candidates(limit=1, offset=1)
    check(page["results"] == l1["results"][1:2] and page["total"] == l1["total"], "sweep: offset reads on")
    check(any("Exp.G" in " ".join(x["members"]) for x in CA.for_names(["Exp.G"])) or
          not any("Exp.G" in json.dumps(c) for c in CA.latest_run()["candidates"]), "surfacing by declaration name")
    # --- what an edition found in proofs joins the run, with what Lean made of it
    ed = tmp / "proof-edition"
    (ed / "reasoning").mkdir(parents=True)
    lead = lambda i, kind, names, **k: {"id": i, "kind": kind, "score": 90, "names": names, "concl": "c", "prem": [], **k}  # noqa: E731
    (ed / "reasoning/leads.json").write_text(json.dumps({
        "meta": {"read": {"modules": 2, "theorems": 9}, "found": {"proved_inside": 3, "fields_unused": 1}, "kept": {}, "trials": {},
                 "left_out": [{"file": "x.lean", "why": "failed"}], "theorems_left_out": []},
        "modules": {"P.big": "P", "Q.small": "Q"},
        "leads": [lead("k1", "proved_inside", ["P.big", "Q.small"], trial={"result": "kernel", "size": [90, 20]}),
                  lead("r1", "proved_inside", ["P.big", "Q.near"], trial={"result": "refused", "why": "no premises"}),
                  lead("z1", "proved_inside", ["P.big", "P.after"], trial={"result": "circular"}),
                  lead("f1", "fields_unused", ["Q.small"], structures=[])]}))
    served, stages = CA.ED.served, {"reasoning": {"output": "one"}}
    CA.ED.served = lambda: (ed, {"stages": stages})
    try:
        s3 = run(CA.run_sweep())
        got = {c["fingerprint"]: c for c in CA.latest_run()["candidates"] if c["kind"] in CA.SW.PROOF_WEIGHT}
        check(s3["run"] != s1["run"] and set(got) == {"k1", "r1", "f1"} and s3["inputs"]["proofs"]["left_out"] == 1,
              "proofs: an edition's leads are candidates, a circular reuse is not, and what was left out is counted")
        check(got["r1"]["score"] < got["f1"]["score"] < got["k1"]["score"] and got["r1"]["detail"]["trial"]["why"] == "no premises",
              "proofs: a refused reuse comes last, with the reason")
        check(CA.list_candidates(kind="proved_inside")["total"] == 2, "proofs: listed by kind")
        stages["reasoning"] = {"failed": "Lean stopped"}
        (ed / "reasoning/leads.json").unlink()
        check(run(CA.run_sweep())["inputs"]["proofs"] == {"absent": "Lean stopped"}, "proofs: an edition made without them says why")
    finally:
        CA.ED.served = served
    try:
        I.search_theorems("x", match="vibes")
        check(False, "unknown match refused")
    except I.C.GatewayError:
        check(True, "unknown match refused")

print(f"{fails} failure(s)")
sys.exit(1 if fails else 0)
