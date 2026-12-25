"""trace_dependencies / declaration probe: offline checks (no server, no Lean).

The probes themselves are exercised against the real build by tests/e2e.sh (case `deps`). Here: the generated Lean
reads values without `ConstantInfo.value?` (whose default omits theorem proofs and opaque values), every placeholder
is filled, and the gateway reports incompleteness instead of an apparently authoritative empty answer.
"""
import asyncio
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "gateway"))
from cascade_gateway import inspect as I  # noqa: E402

fails = 0


def check(cond, label):
    global fails
    print(("PASS " if cond else "FAIL ") + label)
    fails += 0 if cond else 1


# 1. Generated Lean: no `.value?` read, constructor-matched values, auxiliaries expanded, placeholders filled.
q = I.quote_name
probe = I.probe_code(q("Cascade.DescriptionCount")[1:], q("Cascade.DescriptionCount.choice_count_interval"))
own = "[" + ", ".join(q(m) for m in ["Cascade.DescriptionCount", "Audit"]) + "]"
used_by = I._fill(I.USED_BY, imports="import Audit", qname=q("Audit.hidden"), own=own, transitive="true")
uses_tr = I._fill(I.USES_TRANSITIVE, module=q("Audit")[1:], qname=q("Audit.opaqueAgree"), own=own)
for label, code in (("probe", probe), ("used_by", used_by), ("uses transitive", uses_tr)):
    check("@@" not in code, f"{label}: every placeholder filled")
    check(".value?" not in code, f"{label}: never reads ConstantInfo.value? (omits theorem proofs by default)")
    check("| .thmInfo t => some (\"proof term\", t.value)" in code and "| .opaqueInfo o =>" in code,
          f"{label}: theorem proofs and opaque values read from the constructor")
    check("isInternalDetail" in code, f"{label}: references expanded through generated auxiliaries")
check("import «Cascade».«DescriptionCount»" in probe, "probe imports the declaration's module")
try:
    I._fill("x @@MISSING@@")
    check(False, "an unfilled placeholder is refused")
except I.C.GatewayError:
    check(True, "an unfilled placeholder is refused")

# 2. Coverage: a value that could not be read is reported as incomplete, never as zero dependencies.
row = {"name": "T", "kind": "theorem"}
ok = I._check_coverage({"found": True, "kind": "theorem", "value": "proof term", "references_complete": True}, row)
check(ok["complete"] and "incomplete" not in ok, "a theorem with its proof term is complete")
missing = I._check_coverage({"found": True, "kind": "theorem", "value": None, "references_complete": True}, row)
check(not missing["complete"] and "proof-level references are unknown" in missing["incomplete"][0],
      "a theorem without a readable proof is incomplete")
hidden = I._check_coverage({"found": True, "kind": "axiom", "value": None, "references_complete": True}, row)
check(not hidden["complete"] and any("hidden" in p for p in hidden["incomplete"]),
      "a theorem presented as an axiom (value hidden from importers) is incomplete")
fuel = I._check_coverage({"found": True, "kind": "def", "value": "definition body", "references_complete": False},
                         {"kind": "def"})
check(not fuel["complete"], "an unfinished expansion is incomplete")
ind = I._check_coverage({"found": True, "kind": "inductive", "value": None, "references_complete": True},
                        {"kind": "inductive"})
check(ind["complete"], "an inductive has no value and is complete")

# 3. Private names are shown with their user name and module.
d = I._display("_private.Cascade.FinHigraph.0.Cascade.FinHigraph.foldr_max_witness")
check(d == {"private": True, "user_name": "Cascade.FinHigraph.foldr_max_witness", "private_to": "Cascade.FinHigraph"},
      "private name decoded")
check(I._display("Cascade.FinHigraph.walkLen_of_rankF") == {}, "public name untouched")

# one auxiliary rule for the probe and the served index (the 6 Dec e2e found the probe treating a private matcher's
# splitter as a declaration, which the index looks through)
check(I.is_aux("_private.Cascade.Semantics.0.Cascade.fsem.match_3.splitter"), "a matcher's splitter is an auxiliary")
check(not I.is_aux("Cascade.fsem.eq_def") and I.is_aux("Cascade.fsem.eq_1") and not I.is_aux("Cascade.foo.match_x"),
      "eq_def and match_x are declarations; eq_1 is generated")
check("components.drop 1).any auxComponent" in I.LEAN_HELPERS and "u.isInternalDetail" not in I.LEAN_HELPERS,
      "the probe tests every component, as the index does")

# 4. trace_dependencies over a stubbed probe: proof-level references, `via`, transitive fields.
IDENT = {"build_id": "B", "release": "1.0.1"}
I.resolve_build = lambda build=None, release=None: ("1.0.1+lean4.36.0", IDENT)
INDEX = {"Cascade.DescriptionCount.choice_count_interval": {"kind": "theorem", "module": "Cascade.DescriptionCount",
                                                           "package": "cascade-1.0.1"},
         "Cascade.DescriptionCount.cntR_mono": {"kind": "theorem", "module": "Cascade.DescriptionCount",
                                               "package": "cascade-1.0.1"},
         "Nat.le_refl": {"kind": "theorem", "module": "Init.Prelude", "package": "lean"}}
I.index_row = lambda name, build_id: ({"name": name, **INDEX[name]} if name in INDEX else None)
I.index_rows = lambda names, build_id: {n: {"name": n, **INDEX[n]} for n in names if n in INDEX}
I._own_modules = lambda ident: ["Cascade.DescriptionCount"]
calls = []


async def fake_probe(ident, code, timeout=900):
    calls.append(code)
    if "let transitive : Bool := false" in code:
        return {"used_by": [{"name": "Cascade.DescriptionCount.choice_count_interval",
                             "module": "Cascade.DescriptionCount", "in_type": False, "in_value": True,
                             "distance": 1, "through": None}], "own_constants": 195}, 0.1, {}
    if "let transitive : Bool := true" in code:
        return {"used_by": [{"name": "Cascade.DescriptionCount.choice_count_interval",
                             "module": "Cascade.DescriptionCount", "in_type": False, "in_value": True,
                             "distance": 2, "through": "Cascade.DescriptionCount.cntR_mono"}],
                "own_constants": 195}, 0.1, {}
    if "external_count" in code:
        return {"reached": [{"name": "Cascade.DescriptionCount.cntR_mono", "module": "Cascade.DescriptionCount",
                             "kind": "theorem", "distance": 1, "through": None}],
                "external": ["Nat.le_refl"], "external_count": 1, "complete": True}, 0.1, {}
    return {"found": True, "kind": "theorem", "value": "proof term", "references_complete": True,
            "references": [{"name": "Nat.le_refl", "in_type": False, "in_value": True, "via": []},
                           {"name": "Cascade.DescriptionCount.cntR_mono", "in_type": False, "in_value": True,
                            "via": ["Cascade.DescriptionCount.choice_count_interval._f"]}]}, 0.1, {}

I._probe = fake_probe
run = asyncio.run
r = run(I.trace_dependencies("Cascade.DescriptionCount.choice_count_interval"))
refs = r["direct_references"]
check(r["complete"] and r["value"] == "proof term", "uses: complete, value kind reported")
check(refs[0]["name"] == "Cascade.DescriptionCount.cntR_mono" and refs[0]["in_value"] and
      refs[0]["via"] == ["Cascade.DescriptionCount.choice_count_interval._f"],
      "uses: a lemma used only inside the generated `_f` is reported, own library first, with via")
check("via" not in refs[1], "uses: no empty via on a direct reference")
u = run(I.trace_dependencies("Cascade.DescriptionCount.cntR_mono", "used_by"))
check(u["count"] == 1 and "through" not in u["used_by"][0], "used_by (direct): no `through` field")
ut = run(I.trace_dependencies("Cascade.DescriptionCount.cntR_mono", "used_by", transitive=True))
check(ut["used_by"][0]["distance"] == 2 and ut["used_by"][0]["through"] == "Cascade.DescriptionCount.cntR_mono",
      "used_by (transitive): distance and through")
tr = run(I.trace_dependencies("Cascade.DescriptionCount.choice_count_interval", transitive=True))
check(tr["complete"] and tr["reached"][0]["name"] == "Cascade.DescriptionCount.cntR_mono" and
      tr["external_count"] == 1, "uses (transitive): own declarations reached, external leaves counted")
try:
    run(I.trace_dependencies("Cascade.DescriptionCount.choice_count_interval", "sideways"))
    check(False, "an unknown direction is refused")
except I.C.GatewayError:
    check(True, "an unknown direction is refused")

print(f"{fails} failure(s)")
sys.exit(1 if fails else 0)
