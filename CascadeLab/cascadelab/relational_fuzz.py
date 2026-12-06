"""`relational-fuzz`: differential test of N's relational setting against the independent enumeration.

For seeds SEED0..SEED0+COUNT-1, `finite.relational_gen.gen` draws a spec. Every spec is asked through N's
`Cascade.askWith` in one Lean file (`lean.relational.lean_batch_source`), and each reply is compared with
`finite.relational` (`well_typed`, `field`):

- N refused `invalid` ⇔ the spec is ill-typed (`well_typed` false). Otherwise it is a validation disagreement.
- N answered: its (outcome, possible) must equal the enumeration's. An answer on an ill-typed spec is a
  disagreement too.
- Any other refusal (a route declined, for example) is counted by kind. On a typed spec it is not compared; on an
  ill-typed spec it is a validation disagreement (N should have refused `invalid`).

`plant=I` is the adverse control: the enumeration's expectation for seed I is replaced by an impossible verdict,
so a working comparison must report seed I as bad.

Agreement is evidence on the sampled bounded specs only. Both sides share the spec encoding, and the comparison
covers outcome and possible-set, not witnesses or routes (index `trust`). Promoted from the CL-01 critic's
`fuzz_rel.py` (CascadeLab 1.9.0, issue #216).
"""
import hashlib
import json

from .finite import relational as fr
from .finite.relational_gen import gen

SCHEMA = "CASCADELAB-RELATIONAL-FUZZ-1"
PLANTED = ("planted-impossible", [])


def python_side(specs):
    """The enumeration's view of each spec: refused by validate_spec, or (well_typed, field)."""
    out = []
    for sp in specs:
        try:
            fr.validate_spec(sp)
        except fr.SpecError as e:
            out.append({"spec_error": str(e)})
            continue
        wt = fr.well_typed(sp)
        try:
            f = fr.field(sp)
            out.append({"well_typed": wt, "field": [f["outcome"], sorted(f["possible"])]})
        except OverflowError as e:
            out.append({"well_typed": wt, "resource": str(e)})
    return out


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def compare(py, reply, planted=False):
    """(key, bad-or-None) for one spec: N's reply against the enumeration."""
    if planted:                       # adverse control: an expectation no correct N reply can meet
        py = dict(py, field=list(PLANTED)) if py["well_typed"] else dict(py, well_typed=True, field=list(PLANTED))
    if reply is None:
        return "missing", None                      # execution evidence, not a comparison: exit 2
    if "refusal" in reply:
        k = reply["refusal"].get("refused")
        key = f"refusal/{k}/well_typed={py['well_typed']}"
        if (k == "invalid") == py["well_typed"]:
            return key, {"why": "validation disagreement", "n": reply}
        return key, None
    a = reply.get("answer") or {}
    o = a.get("outcome")
    nf = [o, [a["answer"]] if o == "determined" else sorted(a.get("possible", []))]
    if "resource" in py:
        return "not_compared/python_resource", None
    key = ("agree" if nf == py["field"] else "DISAGREE") + "/" + str(reply.get("route"))
    if nf != py["field"] or not py["well_typed"]:
        return key, {"why": "answer disagreement" if nf != py["field"] else "answer on an ill-typed spec",
                     "n": nf, "python": py["field"], "well_typed": py["well_typed"]}
    return key, None


def run(seed0, count, plant=None, no_lean=False, timeout=3000):
    seeds = list(range(seed0, seed0 + count))
    specs = [gen(s) for s in seeds]
    py = python_side(specs)
    out = {"schema": SCHEMA, "seeds": [seed0, seed0 + count], "generator": "cascadelab.finite.relational_gen.gen",
           "specs_sha256": digest(specs), "python_sha256": digest(py),
           "python": {"spec_errors": sum(1 for p in py if "spec_error" in p),
                      "ill_typed": sum(1 for p in py if p.get("well_typed") is False),
                      "resource": sum(1 for p in py if "resource" in p)}}
    if plant is not None and not (seed0 <= plant < seed0 + count):
        raise ValueError("--plant must name a seed in the range")
    if no_lean:
        out["status"] = "python_only"
        return out, 0
    from .lean import client, relational as lr
    ok_idx = [i for i, p in enumerate(py) if "spec_error" not in p]
    run_dir = client.new_run_dir("relational-fuzz")
    f = run_dir / "Fuzz.lean"
    f.write_text(lr.lean_batch_source([specs[i] for i in ok_idx]))
    res = client.run_lean(f, timeout=timeout, run_dir=run_dir, tag="fuzz")
    out["n"] = {"exec_class": res["exec_class"], "errors": (res.get("errors") or [])[:3], "run_dir": str(run_dir),
                "why": res.get("why")}
    if res["exec_class"] != "ok":
        out["status"] = "execution_failed"
        return out, 2
    got = {x["i"]: (x.get("reply") or {}).get("out") for x in res.get("lab", []) if "i" in x}
    stats, bad = {}, []
    for j, i in enumerate(ok_idx):
        key, b = compare(py[i], got.get(j), planted=(plant == seeds[i]))
        stats[key] = stats.get(key, 0) + 1
        if b:
            bad.append({"seed": seeds[i], **b})
    for p in py:
        if "spec_error" in p:
            stats["python_refused/spec_error"] = stats.get("python_refused/spec_error", 0) + 1
    missing = stats.get("missing", 0)
    out.update({"stats": dict(sorted(stats.items())), "bad": bad, "planted": plant,
                "status": "disagree" if bad else "incomplete" if missing else "agree"})
    return out, (1 if bad else 2 if missing else 0)
