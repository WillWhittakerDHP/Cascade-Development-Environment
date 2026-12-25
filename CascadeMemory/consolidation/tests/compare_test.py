#!/usr/bin/env python3
"""The comparison engine (compare.py): its classes, composition and recovery, the external boundary, and
Release rule 1.  Test names say what each establishes.

The classification and composition tests use hand-written fact rows in the shape `Dump.lean` (facts, version 2)
writes, so they run in a second without Lean.  `RecoveryLeanTest` and `DumpedPairLeanTest` compile tiny files and
read them with the real tools; they skip cleanly where Lean is absent (CI has none).

    python3 CascadeMemory/consolidation/tests/compare_test.py
"""
import copy
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import compare as C  # noqa: E402

ATTRS = {"simp": False, "instance": False, "inst_prio": None, "reducibility": "regular", "ext": False}


def row(name, kind="theorem", t=None, v=None, module="M", own=None, **kw):
    """A dumped row.  `t`/`v` are (digest, [constants])."""
    t = t or ("t:" + name, [])
    r = {"name": name, "module": module, "kind": kind, "type": {"d": t[0], "c": list(t[1])},
         "attrs": dict(ATTRS), "axioms": [], "levels": 0, "unsafe": False, "partial": False,
         "comp": "na" if kind == "theorem" else "computable",
         "own": own or {"kind": "authored", "parent": None, "by": [], "range_independent": True}}
    if v is not None:
        r["value"] = {"d": v[0], "c": list(v[1])}
    r.update(kw)
    return r


def ext(name, root="Init", kind="definition", d=None, c=(), value_d=None):
    return {"name": name, "root": root, "module": root, "kind": kind, "type": {"d": d or "T:" + name, "c": list(c)},
            "value_d": value_d}


NAT = [ext("Nat"), ext("Eq", kind="inductive"), ext("rfl", kind="definition")]


def facts(rows, externals=NAT, **kw):
    return C.Facts(copy.deepcopy(rows), externals=copy.deepcopy(externals) if externals is not None else None, **kw)


def base_rows():
    """f : Nat → Nat; g uses f; thm states something about g; h independent."""
    return [
        row("f", "definition", ("D1", ["Nat"]), ("V1", ["Nat"])),
        row("g", "definition", ("D1", ["Nat"]), ("V2", ["f"])),
        row("thm", "theorem", ("S1", ["Eq", "Nat", "g"]), ("P1", ["rfl"])),
        row("h", "definition", ("D1", ["Nat"]), ("V3", ["Nat"])),
    ]


def rename(rows, mapping):
    out = copy.deepcopy(rows)
    for r in out:
        r["name"] = mapping.get(r["name"], r["name"])
        for part in ("type", "value"):
            if part in r:
                r[part]["c"] = [mapping.get(c, c) for c in r[part]["c"]]
    return out


def rec(result, name):
    got = [r for r in result["records"] if r["name"] == name]
    assert len(got) == 1, (name, got)
    return got[0]


def cls(result, name):
    r = rec(result, name)
    return r.get("class") or ("unresolved:" + r["reason"]["kind"])


def witness(old_row, new_row, direction="one_way", kind="theorem", transformation=("application",), constraints=(),
            old_name=None, new_name=None):
    """A recovery witness as `compare.recover` writes it, for endpoint rows (hand-made: the Lean check itself is
    exercised in RecoveryLeanTest)."""
    w = {"schema": C.WITNESS_SCHEMA, "kind": kind, "checked": True, "direction": direction,
         "transformation": list(transformation), "constraints": list(constraints),
         "old": {"name": old_name or old_row["name"], "type": dict(old_row["type"]), "binders": [],
                 "value_d": None},
         "new": {"name": new_name or new_row["name"], "type": dict(new_row["type"]), "binders": [], "value_d": None},
         "pinned": {"revision": {"a": "fixture", "b": "fixture"}}, "tools": {"recover": "fixture"}}
    w["id"] = C.digest_obj(w)[:16]
    return w


class ComparisonTest(unittest.TestCase):
    # ------------------------------------------------------------------ composition table

    def test_composition_double_rename(self):
        a = facts(base_rows())
        b = facts(rename(base_rows(), {"f": "f2"}))
        ev = [{"kind": "rename", "mapping": {"declarations": {"f": "f1"}}},
              {"kind": "rename", "mapping": {"declarations": {"f1": "f2"}}}]
        res = C.compare(a, b, ev)
        self.assertEqual(res["execution"]["status"], "completed")
        self.assertEqual(rec(res, "f")["target"]["name"], "f2")
        self.assertEqual(cls(res, "f"), "M1")
        self.assertEqual(cls(res, "g"), "M1")               # its body names f2 now: equal under σ only
        self.assertTrue(rec(res, "g").get("references_renamed"))
        self.assertEqual(cls(res, "thm"), "M0")             # literally the same statement and context under σ
        self.assertTrue(res["finding"]["complete"])
        self.assertEqual(res["finding"]["version"], {"status": "proposed", "level": "minor",
                                                     "because": ["2 verified migrations (M1)"]})

    def test_composition_merge_M1_where_equal_M2_where_recovered(self):
        rows = base_rows() + [row("f_copy", "definition", ("D1", ["Nat"]), ("V1", ["Nat"])),
                              row("thm2", "theorem", ("S2", ["Eq", "Nat", "g"]), ("P2", ["rfl"])),
                              row("thm3", "theorem", ("S3", ["Eq", "Nat", "g"]), ("P3", ["rfl"]))]
        a = facts(rows)
        b = facts([r for r in copy.deepcopy(rows) if r["name"] not in ("f_copy", "thm3")])
        w = witness(rows[6], rows[5])                       # thm3 recovered from thm2 at thm3's scope
        ev = {"kind": "merge", "mapping": {"declarations": {"f_copy": "f", "thm3": "thm2"}}, "witnesses": [w]}
        res = C.compare(a, b, ev)
        self.assertEqual(cls(res, "f_copy"), "M1")          # equal digests, many-to-one
        self.assertEqual(cls(res, "thm3"), "M2")
        self.assertEqual(rec(res, "thm3")["direction"], "one_way")
        self.assertEqual(set(res["finding"]["merged_into"]["names"]), {"f", "thm2"})
        # the same merge without the witness: a demonstrated difference, no preservation evidence
        res = C.compare(a, b, dict(ev, witnesses=[]))
        self.assertEqual(cls(res, "thm3"), "M3")

    def test_composition_rename_then_restatement(self):
        rows = base_rows()
        b_rows = rename(rows, {"thm": "thm'"})
        b_rows[2]["type"] = {"d": "S1-restated", "c": ["Eq", "Nat", "g"]}
        a, b = facts(rows), facts(b_rows)
        ev = [{"kind": "rename", "mapping": {"declarations": {"thm": "thm'"}}}, {"kind": "restate"}]
        res = C.compare(a, b, ev)
        self.assertEqual(rec(res, "thm")["target"]["name"], "thm'")      # σ, yes
        self.assertEqual(cls(res, "thm"), "M3")                           # the endpoints decide
        res = C.compare(a, b, ev + [{"kind": "restate", "witnesses": [witness(rows[2], b_rows[2], new_name="thm'")]}])
        self.assertEqual(cls(res, "thm"), "M2")

    def test_composition_equivalence_chain(self):
        rows = base_rows()
        mid = dict(copy.deepcopy(rows[2]), name="thm_mid", type={"d": "S-mid", "c": ["Eq", "Nat", "g"]})
        end = dict(copy.deepcopy(rows[2]), name="thm_end", type={"d": "S-end", "c": ["Eq", "Nat", "g"]})
        a = facts(rows)
        b = facts([r for r in rows if r["name"] != "thm"] + [end])
        w1, w2 = witness(rows[2], mid), witness(mid, end)
        ev = [{"kind": "restate", "mapping": {"declarations": {"thm": "thm_mid"}}, "witnesses": [w1]},
              {"kind": "restate", "mapping": {"declarations": {"thm_mid": "thm_end"}}, "witnesses": [w2]}]
        res = C.compare(a, b, ev)
        self.assertEqual(cls(res, "thm"), "M2")
        self.assertTrue(rec(res, "thm")["witness"].startswith("chain:"))
        # a broken join: the second witness starts from another statement than the first ends at
        bad = dict(mid, type={"d": "S-other", "c": ["Eq", "Nat", "g"]})
        w2b = witness(bad, end, old_name="thm_mid")
        res = C.compare(a, b, [dict(ev[0]), dict(ev[1], witnesses=[w2b])])
        self.assertEqual(cls(res, "thm"), "unresolved:recovery_chain_broken")
        # composed only in the recovery direction: a witness of the old from the new does not count backwards
        rev = witness(end, rows[2], old_name="thm_end", new_name="thm")
        res = C.compare(a, b, [{"kind": "restate", "mapping": {"declarations": {"thm": "thm_end"}},
                                "witnesses": [rev]}])
        self.assertEqual(cls(res, "thm"), "M3")

    def test_the_unfolded_reading_decides_nothing(self):
        """Control: a row's `unfolded` is for leads.  Two definitions equal only after unfolding are as
        different as before, and no verdict moves when the field is there, absent or wrong."""
        u = lambda d: {"by": ["Abbr"], "type": {"d": d, "c": []}, "value": {"d": d, "c": []}}  # noqa: E731
        old, new = base_rows(), base_rows()
        new[0] = row("f", "definition", ("D1-abbr", ["Nat"]), ("V1", ["Nat"]))       # `f` rewritten with an abbreviation
        plain = C.compare(facts(old), facts(new))
        self.assertNotIn(cls(plain, "f"), ("M0", "M1"))
        self.assertIn("f", [r["name"] for r in plain["records"]])
        for a, b in ((u("same"), u("same")), (u("same"), u("other")), (None, u("same"))):
            marked = [copy.deepcopy(old), copy.deepcopy(new)]
            for rows, x in zip(marked, (a, b)):
                if x:
                    rows[0]["unfolded"] = x
            res = C.compare(*map(facts, marked))
            for r in (plain, res):
                r["execution"].pop("seconds", None)
            self.assertEqual(res, plain)

    def test_composition_module_split(self):
        rows = [dict(r, module="Old") for r in base_rows()]
        b_rows = copy.deepcopy(rows)
        for r in b_rows:
            r["module"] = "New.A" if r["name"] in ("f", "g") else "New.B"
        a, b = facts(rows), facts(b_rows)
        ev = {"kind": "split", "mapping": {"modules": {"Old": ["New.A", "New.B"]}}}
        res = C.compare(a, b, ev)
        self.assertEqual(C.Sigma([ev]).map_module("Old"), ["New.A", "New.B"])   # an import maps to the set
        self.assertEqual({cls(res, n) for n in ("f", "g", "thm", "h")}, {"M1"})
        self.assertTrue(res["finding"]["complete"])
        self.assertFalse(any(r.get("module_unlisted") for r in res["records"]))
        # without the split recorded, the moves are found but are not σ's
        res = C.compare(a, b, None)
        self.assertTrue(rec(res, "f").get("module_unlisted"))

    def test_composition_reuse(self):
        rows = base_rows()
        b_rows = [r for r in copy.deepcopy(rows) if r["name"] != "h"] + \
            [row("h", "definition", ("D9", ["Nat"]), ("V9", ["Nat"]))]
        a, b = facts(rows), facts(b_rows)
        ev = [{"kind": "remove", "removals": [{"name": "h", "reason": "superseded"}]},
              {"kind": "reintroduce", "reintroduced": ["h"]}]
        res = C.compare(a, b, ev)
        self.assertEqual(cls(res, "h"), "M3")
        self.assertEqual(rec(res, "h")["accounting"], "intended_removal")
        self.assertTrue(rec(res, "h")["reused"])
        self.assertEqual([r["name"] for r in res["finding"]["reused"]], ["h"])
        self.assertEqual(res["finding"]["reused"][0]["recorded_by"], "entry-1")
        self.assertIn("h", res["finding"]["additions"]["names"])
        # renaming away and back is not reuse
        self.assertEqual(C.Sigma([{"declarations": {"h": "k"}}, {"declarations": {"k": "h"}}]).reused, {})

    def test_composition_workspace_spanning_changes(self):
        pin = facts(base_rows())
        target = facts(rename(base_rows(), {"f": "f2"}) + [row("new_main", "definition", ("D1", ["Nat"]), ("V7", ["Nat"]))])
        ws_rows = base_rows() + [row("mine", "theorem", ("S5", ["Eq", "Nat", "f"]), ("P5", ["rfl"])),
                                 row("new_main", "definition", ("D1", ["Nat"]), ("V8", ["Nat"]))]
        ws = facts(ws_rows)
        ev = [{"kind": "rename", "mapping": {"declarations": {"f": "f1"}}},
              {"kind": "rename", "mapping": {"declarations": {"f1": "f2"}}}]
        plan = C.synchronization_plan(pin, ws, target, ev)
        self.assertEqual(plan["rewrites"]["f"]["to"], "f2")                 # σ composed from the pin
        self.assertIn("mine", plan["rewrites"]["f"]["in"])
        self.assertEqual([c["name"] for c in plan["name_conflicts"]], ["new_main"])   # names introduced since
        self.assertFalse(plan["clean"])
        self.assertFalse(plan["grants_authority"])
        with self.assertRaises(C.Refusal):
            C.check_sync_bound(plan, pin, facts(ws_rows[:-1]), target)

    # ------------------------------------------------------------------ endpoints, leads, classes

    def test_edition_A_to_B_to_A_is_M0(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[0]["value"]["d"] = "V1-changed"
        ev = [{"kind": "restate", "mapping": {"declarations": {"f": "f_tmp"}}},
              {"kind": "restate", "mapping": {"declarations": {"f_tmp": "f"}}}]
        res = C.compare(facts(rows), facts(copy.deepcopy(rows)), ev)       # B changed f in between and restored it
        self.assertEqual(res["finding"]["classes"], {"M0": 4, "M1": 0, "M2": 0, "M3": 0})
        self.assertEqual(res["finding"]["version"]["level"], "patch")
        self.assertEqual(res["finding"]["version"]["status"], "proposed")
        self.assertEqual(res["finding"]["reused"], [])

    def test_structural_match_proposed_then_verified(self):
        rows = base_rows()
        res = C.compare(facts(rows), facts(rename(rows, {"h": "h_new"})), None)
        self.assertEqual(cls(res, "h"), "M1")
        self.assertTrue(rec(res, "h")["proposed"])
        self.assertEqual(res["finding"]["proposed_mappings"][0]["new"]["name"], "h_new")
        self.assertTrue(res["finding"]["proposed_mappings"][0]["counts"])
        # with proposals reported only, it stays unresolved until verified as a rename
        res = C.compare(facts(rows), facts(rename(rows, {"h": "h_new"})), None, {"proposals": "report"})
        self.assertEqual(cls(res, "h"), "unresolved:migration_evidence_missing")
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")
        # and so does what is stated with it
        res = C.compare(facts(rows), facts(rename(rows, {"g": "g_new"})), None, {"proposals": "report"})
        self.assertEqual((cls(res, "g"), cls(res, "thm")), ("unresolved:migration_evidence_missing",) * 2)
        self.assertEqual((cls(res, "f"), cls(res, "h")), ("M0", "M0"))

    def test_ambiguous_structural_match_left_unresolved(self):
        rows = base_rows()
        b_rows = rename(rows, {"h": "h1"}) + [dict(copy.deepcopy(rows[3]), name="h2")]
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(cls(res, "h"), "unresolved:migration_evidence_missing")
        self.assertEqual(len(rec(res, "h")["reason"]["detail"]["candidates"]), 2)
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")

    def test_lost_computability_is_M3(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[3]["comp"] = "noncomputable"
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(cls(res, "h"), "M3")
        self.assertEqual(rec(res, "h")["structural_class"], "M0")
        self.assertEqual(res["finding"]["computability_lost"]["names"], ["h"])
        self.assertEqual(res["finding"]["version"]["level"], "major")
        self.assertEqual(cls(res, "thm"), "M0")                              # not propagated to dependents

    def test_added_classical_choice_is_reported(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[2]["axioms"] = ["Classical.choice"]
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(cls(res, "thm"), "M0")
        self.assertEqual(rec(res, "thm")["axioms"], {"added": ["Classical.choice"], "removed": []})
        self.assertEqual(res["finding"]["new_axioms"]["names"], ["thm"])
        self.assertEqual(res["finding"]["nonstandard_axioms"], [])
        self.assertEqual(res["finding"]["version"]["level"], "minor")

    def test_attribute_change_is_reported(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[2]["attrs"]["simp"] = True
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(cls(res, "thm"), "M1")
        self.assertEqual(rec(res, "thm")["attributes"], {"simp": {"a": False, "b": True}})
        self.assertEqual(res["finding"]["attribute_changes"]["names"], ["thm"])
        self.assertEqual(res["finding"]["version"]["level"], "minor")

    def test_extraction_failure_is_unresolved_never_preservation_or_loss(self):
        rows = base_rows()
        b = facts([r for r in rows if r["name"] != "h"], failures=[{"module": "M", "reason": "extraction_failed",
                                                                     "diagnostic": "the reader crashed"}])
        b_rows = copy.deepcopy(rows)
        b_rows[3] = {"name": "h", "module": "M", "kind": "definition", "failed": {"reason": "extraction_failed",
                                                                                  "diagnostic": "bad row"}}
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(cls(res, "h"), "unresolved:dependency_unavailable")
        self.assertEqual(res["coverage"]["unresolved_by_reason"], {"dependency_unavailable": 1})
        self.assertNotIn("M3", {cls(res, n) for n in ("f", "g", "thm")})
        # a module of B that could not be read: its declarations are unresolved with that reason
        res = C.compare(facts(rows), b, None)
        self.assertEqual(cls(res, "h"), "unresolved:extraction_failed")
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")
        self.assertEqual(res["coverage"]["classified"] + res["coverage"]["unresolved"], 4)

    def test_upstream_change_shown_with_identical_local_syntax(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[0]["value"]["d"] = "V1-changed"                               # f's body changes
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(cls(res, "f"), "M3")
        for n in ("g", "thm"):
            r = rec(res, n)
            self.assertEqual(r["local"], "same")
            self.assertEqual(r["closure"], "changed")
            self.assertEqual(r["class"], "M3")
            self.assertIn("upstream changed", r["why"])
        self.assertEqual(cls(res, "h"), "M0")
        up = [u for u in res["finding"]["upstream_changes"] if u["name"] == "f"]
        self.assertEqual(len(up), 1)                                          # reported once
        self.assertEqual(set(up[0]["affected"]), {"g", "thm"})

    def test_dependents_of_interchangeable_change_need_own_scope_evidence(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[0]["value"]["d"] = "V1-changed"
        w = witness(rows[0], b_rows[0], direction="both_ways", kind="definition", transformation=("pointwise_eq",))
        res = C.compare(facts(rows), facts(b_rows), {"kind": "restate", "witnesses": [w]})
        self.assertEqual(cls(res, "f"), "M2")
        self.assertEqual(cls(res, "g"), "unresolved:migration_evidence_missing")
        res = C.compare(facts(rows), facts(b_rows), {"kind": "restate", "witnesses": [w]},
                        {"interchangeable_upstream": "M2"})
        self.assertEqual(cls(res, "g"), "M2")
        self.assertFalse(rec(res, "g")["own_scope_checked"])
        # a both-ways witness only under a constraint is not interchangeability: dependents are changed
        wc = witness(rows[0], b_rows[0], direction="both_ways", kind="definition", transformation=("pointwise_eq",),
                     constraints=[{"bi": "c", "text": "Nonempty α"}])
        res = C.compare(facts(rows), facts(b_rows), {"kind": "restate", "witnesses": [wc]})
        self.assertEqual(cls(res, "f"), "M2")
        self.assertEqual(cls(res, "g"), "M3")

    def test_proof_only_change_affects_grounding_separately(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[2]["value"] = {"d": "P1-other-proof", "c": ["Eq.symm"]}
        res = C.compare(facts(rows), facts(b_rows), None)
        r = rec(res, "thm")
        self.assertEqual(r["class"], "M0")
        self.assertEqual(r["grounding"], "changed")
        self.assertEqual(r["proof"], "changed")
        self.assertEqual(res["finding"]["version"], {"status": "proposed", "level": "patch", "because": []})

    def test_valid_rename_with_unexplained_disappearance_does_not_pass(self):
        rows = base_rows()
        b_rows = [r for r in rename(rows, {"f": "f2"}) if r["name"] != "h"] + \
            [row("other", "definition", ("D7", ["Nat"]), ("V7", ["Nat"]))]
        sigma = {"kind": "rename", "mapping": {"declarations": {"f": "f2"}}}
        res = C.compare(facts(rows), facts(b_rows), sigma)
        self.assertEqual(cls(res, "f"), "M1")
        self.assertEqual(rec(res, "h")["accounting"], "gap")
        self.assertFalse(res["finding"]["complete"])
        rel = C.verify_relocation(facts(rows), facts(b_rows), sigma)
        self.assertFalse(rel["certified"])
        self.assertIn("disappeared (M3)", rel["refusals"])
        self.assertIn("added in B (not σ of any declaration of A)", rel["refusals"])
        self.assertEqual(rel["check"]["outcome"], "fail")
        self.assertEqual(rel["check"]["failure"], "detected")

    def test_sameness_is_by_name_under_sigma_not_digest(self):
        rows = base_rows()
        b_rows = rename(rows, {"f": "f2"})
        b_rows[1]["value"]["c"] = ["h"]                                       # g's body retargeted to h: same structure
        sigma = {"kind": "rename", "mapping": {"declarations": {"f": "f2"}}}
        res = C.verify_relocation(facts(rows), facts(b_rows), sigma)
        self.assertFalse(res["certified"])
        self.assertEqual(res["refusals"]["changed (M3)"]["names"], ["g", "thm"])
        self.assertEqual(rec(res, "thm")["closure"], "changed")             # locally identical, upstream changed
        self.assertEqual(rec(res, "g")["local_diff"][0]["at"], "f")
        ok = C.verify_relocation(facts(rows), facts(rename(rows, {"f": "f2"})), sigma)
        self.assertTrue(ok["certified"], ok.get("refusals"))
        self.assertEqual(ok["check"]["outcome"], "pass")

    def test_private_and_generated_declarations_map_with_parents(self):
        gen = {"kind": "generated", "parent": "S", "by": ["projection"], "range_independent": False}
        rows = [row("S", "structure", ("DS", ["Nat"]), None, module="Old", ctors=[{"name": "S.mk", "d": "CS", "c": ["Nat"], "fields": 1}],
                    struct_fields=["x"], params=0, indices=0, all=["S"]),
                row("S.mk", "constructor", ("CS", ["Nat", "S"]), module="Old",
                    own={"kind": "generated", "parent": "S", "by": ["constructor"], "range_independent": False},
                    induct="S", cidx=0, fields=1),
                row("S.x", "definition", ("PX", ["S", "Nat"]), ("PV", ["S"]), module="Old", own=gen),
                row("_private.Old.0.helper", "definition", ("D1", ["Nat"]), ("V1", ["Nat"]), module="Old"),
                row("use", "theorem", ("SU", ["S", "S.x", "_private.Old.0.helper"]), ("PU", []), module="Old")]
        mapping = {"S": "T", "S.mk": "T.mk", "S.x": "T.x", "_private.Old.0.helper": "_private.New.0.helper"}
        b_rows = rename(rows, mapping)
        for r in b_rows:
            r["module"] = "New"
        b_rows[0]["ctors"][0]["name"] = "T.mk"
        b_rows[0]["all"] = ["T"]
        b_rows[1]["induct"] = "T"
        for r in b_rows[1:3]:
            r["own"] = dict(r["own"], parent="T")
        sigma = {"kind": "move", "mapping": {"declarations": {"S": "T"}, "modules": {"Old": "New"}}}
        res = C.verify_relocation(facts(rows), facts(b_rows), sigma)
        self.assertTrue(res["certified"], res.get("refusals"))
        self.assertEqual(rec(res, "S.x")["target"]["name"], "T.x")
        self.assertEqual(rec(res, "_private.Old.0.helper")["target"]["name"], "_private.New.0.helper")
        self.assertEqual(res["coverage"]["private"], 1)
        self.assertEqual(res["coverage"]["generated"], 2)
        # one private reference retargeted: refused
        bad = copy.deepcopy(b_rows)
        bad.append(row("_private.New.0.other", "definition", ("D1", ["Nat"]), ("V1", ["Nat"]), module="New"))
        bad[4]["type"]["c"][2] = "_private.New.0.other"
        res = C.verify_relocation(facts(rows), facts(bad), sigma)
        self.assertFalse(res["certified"])
        self.assertIn("use", res["refusals"]["changed (M3)"]["names"])

    def test_module_move_renames_macro_scoped_children_with_the_module(self):
        """Lean writes the main module into a hygienic name (`SF.match_on_same_ctor._@.<Module>.<h>._hygCtx._hyg.81`
        from `deriving DecidableEq`), so a module move renames the child although its parent keeps its name.  M1
        with and without σ entries for the children; refused when an entry disagrees with the derivation."""
        OLD, NEW = "RECOVERIES.«RR-04».FixedGraph", "CascadeMemory.Successor.RECOVERIES.«RR-04».FixedGraph"
        scope = lambda m: "._@." + m.replace("«", "").replace("»", "") + ".4020163105._hygCtx._hyg.81"
        P = "IntegratedRecovery.FixedGraph."

        def side(mod):
            sc = scope(mod)
            gen = lambda by, parent=P + "SF": {"kind": "generated", "parent": parent, "by": [by],
                                               "range_independent": None}
            moc, het = P + "SF.match_on_same_ctor" + sc, P + "SF.match_on_same_ctor.het" + sc
            dec = P + "instDecidableEqSF.decEq"
            return [
                row(P + "SF", "inductive", ("DSF", []), None, module=mod, params=0, indices=0, all=[P + "SF"],
                    ctors=[{"name": P + "SF.a", "d": "CA", "c": [P + "SF"], "fields": 0}]),
                row(P + "SF.a", "constructor", ("CA", [P + "SF"]), module=mod, own=gen("constructor"),
                    induct=P + "SF", cidx=0, fields=0),
                row(moc, "abbrev", ("DM", [P + "SF"]), ("VM", [P + "SF"]), module=mod, own=gen("matcher")),
                row(het, "abbrev", ("DH", [P + "SF"]), ("VH", [moc]), module=mod, own=gen("aux_recursor")),
                row(P + "instDecidableEqSF", "instance", ("DI", [P + "SF"]), ("VI", [dec]), module=mod,
                    own=gen("range_within_parent")),
                row(dec, "definition", ("DD", [P + "SF"]), ("VD", [het, moc, dec + "._proof_1"]), module=mod,
                    own=gen("range_within_parent")),
                row(dec + "._proof_1", "theorem", ("DP", [het]), ("VP", [moc]), module=mod,
                    own=gen("internal_name", dec)),
                row(P + "use", "theorem", ("DU", [P + "instDecidableEqSF", P + "SF"]), ("VU", [dec]), module=mod),
            ]
        a, b = side(OLD), side(NEW)
        for r in a + b:
            r["attrs"] = dict(r["attrs"], instance=r["kind"] == "instance")
        moves = {"modules": {OLD: NEW}}
        res = C.verify_relocation(facts(a, externals=[]), facts(b, externals=[]), {"kind": "move", "mapping": moves})
        self.assertTrue(res["certified"], res.get("refusals"))
        het_a = P + "SF.match_on_same_ctor.het" + scope(OLD)
        het_b = P + "SF.match_on_same_ctor.het" + scope(NEW)
        self.assertEqual(rec(res, het_a)["target"]["name"], het_b)
        self.assertEqual(rec(res, het_a)["class"], "M1")
        self.assertEqual(rec(res, P + "instDecidableEqSF.decEq")["class"], "M1")
        # relocate's explicit entries for the children agree with the derivation
        explicit = {r["name"]: q["name"] for r, q in zip(a, b) if r["name"] != q["name"]}
        self.assertEqual(len(explicit), 2)
        res = C.verify_relocation(facts(a, externals=[]), facts(b, externals=[]),
                                  {"kind": "move", "mapping": dict(moves, declarations=explicit)})
        self.assertTrue(res["certified"], res.get("refusals"))
        self.assertEqual(rec(res, het_a)["target"]["name"], het_b)
        # an entry that disagrees with the derivation is refused, and so is a recorded removal of a child
        # Lean regenerates
        # (the matcher is produced on demand and otherwise takes its parent's standing; a conflict stays visible)
        moc_a, moc_b = (P + "SF.match_on_same_ctor" + scope(m) for m in (OLD, NEW))
        for name, right in ((het_a, het_b), (moc_a, moc_b)):
            for wrong in (dict(explicit, **{name: right + "x"}), None):
                mapping = dict(moves, declarations=wrong) if wrong else moves
                entry = {"kind": "move", "mapping": mapping}
                if wrong is None:
                    entry["removals"] = [name]
                res = C.verify_relocation(facts(a, externals=[]), facts(b, externals=[]), entry)
                self.assertFalse(res["certified"])
                r = rec(res, name)
                self.assertEqual(r["reason"]["kind"], "sigma_ambiguous")
                self.assertIn("conflict", r["reason"]["detail"])
                self.assertIn(right, [c["name"] for c in r["reason"]["detail"]["candidates"]])

    def test_ambiguous_ownership_is_not_parentage(self):
        rows = base_rows() + [row("f.lemma", "theorem", ("SL", ["f"]), ("PL", []),
                                  own={"kind": "ambiguous", "parent": "f", "by": ["prefix_constant"],
                                       "range_independent": None})]
        b_rows = rename(rows, {"f": "f2"})                                     # f.lemma is not carried along
        res = C.compare(facts(rows), facts(b_rows), {"kind": "rename", "mapping": {"declarations": {"f": "f2"}}})
        self.assertEqual(rec(res, "f.lemma")["target"]["name"], "f.lemma")
        self.assertEqual(cls(res, "f.lemma"), "M1")

    def test_plan_bound_to_inputs_and_stale_application_refused(self):
        a, b = facts(base_rows()), facts(rename(base_rows(), {"f": "f2"}))
        plan = C.make_plan(a, {"declarations": {"f": "f2"}}, b=b)
        self.assertFalse(plan["grants_authority"])
        self.assertEqual(plan["bound_to"]["a"]["facts_digest"], a.facts_digest)
        self.assertIn("compare", plan["bound_to"]["tools"])
        self.assertTrue(C.verify_relocation(a, b, plan)["certified"])
        other = facts(base_rows() + [row("extra", "definition", ("D1", ["Nat"]), ("V1", ["Nat"]))])
        res = C.verify_relocation(other, b, plan)
        self.assertEqual(res["execution"]["status"], "refused")
        self.assertEqual(res["execution"]["reason"], "stale_plan")
        self.assertFalse(res["certified"])
        self.assertEqual(res["check"]["outcome"], "fail")
        self.assertEqual(res["check"]["failure"], "could_not_run")
        entry = C.entry("rename", a.identity, b.identity, {"declarations": {"f": "f2"}},
                               authority={"commission": "CE-38", "participant": "engine"})
        self.assertEqual(entry["schema"], C.ENTRY_SCHEMA)
        self.assertIn("compare", entry["tools"])

    def test_a_copy_merged_into_a_standing_declaration_is_found_from_the_two(self):
        rows = base_rows() + [row("M.f", "definition", ("D1", ["Nat"]), ("V1", ["Nat"])),
                              row("user", "theorem", ("S", ["Eq", "M.f"]), ("P", ["rfl"]))]
        after = [dict(r, type={"d": "S", "c": ["Eq", "f"]}) if r["name"] == "user" else r for r in rows if r["name"] != "M.f"]
        res = C.compare(facts(rows), facts(after))
        self.assertEqual((cls(res, "M.f"), cls(res, "user")), ("M1", "M1"))
        got = next(r for r in res["records"] if r["name"] == "M.f")
        self.assertEqual((got["target"]["name"], bool(got["proposed"])), ("f", True))

    def test_declaration_replaced_by_expression_needs_checked_recovery(self):
        """`descB` became the expression `flip connects`."""
        rows = [row("connects", "definition", ("DC", ["Nat"]), ("VC", ["Nat"])),
                row("descB", "definition", ("DB", ["Nat"]), ("VB", ["Nat"])),
                row("B_of_A", "theorem", ("S", ["Eq", "descB"]), ("P", ["rfl"]))]
        b_rows = [rows[0], row("B_of_A", "theorem", ("S'", ["Eq", "flip", "connects"]), ("P", ["rfl"]))]
        ex = NAT + [ext("flip")]
        ev = {"kind": "restate", "mapping": {"replacements": {"descB": "flip connects"}}}
        res = C.compare(facts(rows, ex), facts(b_rows, ex), ev)
        self.assertEqual(cls(res, "B_of_A"), "unresolved:migration_evidence_missing")   # not M0/M1, not M3
        self.assertEqual(rec(res, "descB")["accounting"], "replaced_by_expression")
        w = witness(rows[2], b_rows[1], direction="both_ways", transformation=("application", "definitional"))
        w["bridges"] = [{"replaces": "descB", "statement": "descB = flip connects", "proof": "rfl",
                         "definitional": True}]
        w.pop("id")
        w["id"] = C.digest_obj(w)[:16]
        res = C.compare(facts(rows, ex), facts(b_rows, ex), dict(ev, witnesses=[w]))
        self.assertEqual(cls(res, "B_of_A"), "M2")
        self.assertEqual(rec(res, "descB")["replacement_checked_by"], [w["id"]])
        self.assertTrue(res["finding"]["complete"])

    # ------------------------------------------------------------------ boundary fixtures (Toolchain changes)

    def boundary_pair(self):
        """Fixed Cascade consumers of two tiny external dependencies: `Mathlib.succ2` (Mathlib ownership) and
        `Nat.add` (Lean core ownership)."""
        ex_a = [ext("Nat"), ext("Eq", kind="inductive"),
                ext("Mathlib.succ2", root="Mathlib", d="Tfun", c=["Nat"], value_d="body1"),
                ext("Mathlib.succ2_pos", root="Mathlib", kind="theorem", d="Tpos", c=["Nat", "Mathlib.succ2"],
                    value_d="proof1"),
                ext("Nat.add", root="Init", d="Tadd", c=["Nat"], value_d="add1")]
        rows = [row("wrap", "definition", ("D1", ["Nat"]), ("VW", ["Mathlib.succ2"])),
                row("wrap2", "definition", ("D1", ["Nat"]), ("VW2", ["Mathlib.succ2", "Nat.add"])),
                row("uses_pos", "theorem", ("SP", ["Nat", "Mathlib.succ2_pos"]), ("PP", ["Mathlib.succ2_pos"])),
                row("control", "definition", ("D1", ["Nat"]), ("VC", ["Nat.add"]))]
        return rows, ex_a

    def test_boundary_pin_or_proof_only_change_is_M0(self):
        rows, ex_a = self.boundary_pair()
        ex_b = copy.deepcopy(ex_a)
        ex_b[3]["value_d"] = "proof2"                                          # an upstream proof changed
        b_rows = copy.deepcopy(rows)
        b_rows[2]["value"]["d"] = "PP-repaired"                                # a toolchain-forced proof repair
        res = C.compare(facts(rows, ex_a), facts(b_rows, ex_b), None)
        self.assertEqual(res["finding"]["classes"], {"M0": 4, "M1": 0, "M2": 0, "M3": 0})
        self.assertEqual(res["finding"]["version"], {"status": "proposed", "level": "patch", "because": []})
        churn = [u for u in res["finding"]["upstream_changes"] if u["kind"] == "external_proof_changed"]
        self.assertEqual(len(churn), 1)

    def test_boundary_external_refactor_with_checked_preservation_reported_once(self):
        rows, ex_a = self.boundary_pair()
        ex_b = copy.deepcopy(ex_a)
        ex_b[2]["value_d"] = "body1-refactored"
        ev = {"kind": "restate", "preservations": [{"external": "Mathlib.succ2", "checked": True,
                                                    "witness": "fixture"}]}
        res = C.compare(facts(rows, ex_a), facts(rows, ex_b), ev)
        self.assertEqual(res["finding"]["classes"]["M3"], 0)                  # no cascading M3
        self.assertEqual(res["coverage"]["unresolved"], 0)
        up = [u for u in res["finding"]["upstream_changes"] if u["name"] == "Mathlib.succ2"]
        self.assertEqual(len(up), 1)
        self.assertEqual(up[0]["owner"], "mathlib")
        self.assertEqual(up[0]["preservation"], "checked")
        self.assertEqual(set(up[0]["affected"]), {"wrap", "wrap2"})
        # without the preservation the affected consumers need evidence: unresolved, not M3
        res = C.compare(facts(rows, ex_a), facts(rows, ex_b), None)
        self.assertEqual(cls(res, "wrap"), "unresolved:observation_withheld")
        self.assertEqual(cls(res, "control"), "M0")

    def test_boundary_upstream_rename_then_incompatible_type_change(self):
        rows, ex_a = self.boundary_pair()
        ex_b = copy.deepcopy(ex_a)
        ex_b[2]["name"] = "Mathlib.succTwo"
        ex_b[3]["type"]["c"] = ["Nat", "Mathlib.succTwo"]
        b_rows = rename(rows, {"Mathlib.succ2": "Mathlib.succTwo"})
        b_rows[2]["type"]["c"] = ["Nat", "Mathlib.succ2_pos"]
        ev = {"kind": "rename", "mapping": {"externals": {"Mathlib.succ2": "Mathlib.succTwo"}}}
        res = C.compare(facts(rows, ex_a), facts(b_rows, ex_b), ev)
        self.assertTrue(res["finding"]["external_mappings"][0]["verified"])
        self.assertEqual({cls(res, n) for n in ("wrap", "wrap2")}, {"M1"})    # the mapped uses
        self.assertEqual(cls(res, "uses_pos"), "M0")                         # names only an unrenamed lemma
        # then its type changes incompatibly: the uses on both sides are checked, and differ
        ex_c = copy.deepcopy(ex_b)
        ex_c[2]["type"] = {"d": "Tfun-other", "c": ["Nat", "Bool"]}
        res = C.compare(facts(rows, ex_a), facts(b_rows, ex_c), ev)
        self.assertFalse(res["finding"]["external_mappings"][0]["verified"])   # a proposed rename alone proves nothing
        self.assertEqual(cls(res, "wrap"), "M3")
        self.assertEqual(cls(res, "control"), "M0")
        # and where the consumer no longer builds: unresolved with its diagnostic
        broken = facts([r for r in b_rows if r["name"] not in ("wrap", "wrap2")], ex_c,
                       failures=[{"module": "M", "reason": "build_failed", "diagnostic": "unknown constant succ2"}])
        res = C.compare(facts(rows, ex_a), broken, ev)
        self.assertEqual(cls(res, "wrap"), "unresolved:build_failed")
        self.assertEqual(rec(res, "wrap")["reason"]["detail"]["diagnostic"], "unknown constant succ2")
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")

    def test_boundary_changed_evaluation_behind_wrapper_is_M3_control_M0(self):
        rows, ex_a = self.boundary_pair()
        ex_b = copy.deepcopy(ex_a)
        ex_b[2]["value_d"] = "body2"                                           # n + 1 became n + 2, same name and type
        obs_a = [{"name": "wrap", "expr": "wrap 3", "value": "4"}, {"name": "control", "expr": "control 3", "value": "6"},
                 {"name": "wrap2", "expr": "wrap2 3", "value": "7"}]
        obs_b = [{"name": "wrap", "expr": "wrap 3", "value": "5"}, {"name": "control", "expr": "control 3", "value": "6"},
                 {"name": "wrap2", "expr": "wrap2 3", "value": "7"}]
        res = C.compare(facts(rows, ex_a, observations=obs_a), facts(rows, ex_b, observations=obs_b), None)
        self.assertEqual(cls(res, "wrap"), "M3")
        self.assertEqual(rec(res, "wrap")["why"], "its evaluation changed")
        self.assertEqual(res["finding"]["evaluation_changed"]["names"], ["wrap"])
        self.assertEqual(cls(res, "control"), "M0")
        self.assertEqual(cls(res, "wrap2"), "M0")                              # observed equal: discharged
        self.assertEqual(cls(res, "uses_pos"), "M0")
        self.assertEqual(res["finding"]["version"], {"status": "proposed", "level": "major",
                                                     "because": ["0 M2 and 1 M3 among A's declarations"]})

    def test_boundary_required_observation_withheld_is_unresolved(self):
        rows, ex_a = self.boundary_pair()
        ex_b = copy.deepcopy(ex_a)
        ex_b[2]["value_d"] = "body2"
        obs_a = [{"name": "wrap", "expr": "wrap 3", "value": "4"}]
        res = C.compare(facts(rows, ex_a, observations=obs_a), facts(rows, ex_b, observations=[]), None)
        self.assertEqual(cls(res, "wrap"), "unresolved:observation_withheld")
        self.assertEqual(res["coverage"]["observations"]["withheld"], 1)
        self.assertEqual(res["coverage"]["unresolved_by_reason"]["observation_withheld"], 2)   # wrap, wrap2
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")
        self.assertIn("no_number_because", res["finding"]["version"])

    # ------------------------------------------------------------------ result shape and scale

    def test_result_shape_decision_72(self):
        res = C.compare(facts(base_rows()), facts(base_rows()), None)
        self.assertEqual(res["schema"], "CASCADE-COMPARISON-1")
        for key in ("execution", "inputs", "coverage", "finding", "records", "action"):
            self.assertIn(key, res)
        for key in ("a", "b", "evidence", "tools", "config", "key"):
            self.assertIn(key, res["inputs"])
        res = C.compare(facts(base_rows()), facts(base_rows(), externals=None), None)
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")   # an exclusion is explicit
        self.assertEqual(res["coverage"]["exclusions"][0]["what"], "external boundary not compared")

    def test_cli_report_ends_with_verdict(self):
        tmp = pathlib.Path(tempfile.mkdtemp(prefix="compare-cli-"))
        try:
            (tmp / "a.json").write_text(json.dumps({"rows": base_rows(), "externals": NAT}))
            (tmp / "b.json").write_text(json.dumps({"rows": rename(base_rows(), {"f": "f2"}), "externals": NAT}))
            (tmp / "s.json").write_text(json.dumps({"kind": "rename", "mapping": {"declarations": {"f": "f2"}}}))
            p = subprocess.run([sys.executable, str(HERE.parent / "compare.py"), "verify-relocation", "--a",
                                str(tmp / "a.json"), "--b", str(tmp / "b.json"), "--sigma", str(tmp / "s.json"),
                                "--out", str(tmp / "out")], capture_output=True, text=True)
            self.assertEqual(p.returncode, 0, p.stderr)
            self.assertTrue(p.stdout.strip().splitlines()[-1].startswith("VERDICT: certified"))
            self.assertTrue((tmp / "out" / "result.json").is_file())
            self.assertEqual(len((tmp / "out" / "records.jsonl").read_text().splitlines()), 4)
            p = subprocess.run([sys.executable, str(HERE.parent / "compare.py"), "selftest"], capture_output=True,
                               text=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        finally:
            shutil.rmtree(tmp)

    def test_speed_on_60k_synthetic_rows(self):
        n = 60000
        rows = []
        for k in range(n):
            deps = [f"d{k - 1}", f"d{k // 2}"] if k else []
            rows.append(row(f"d{k}", "definition" if k % 3 else "theorem", (f"T{k % 97}", ["Nat"] + deps),
                            (f"V{k}", deps), module=f"M{k // 60}"))
        a = C.Facts(rows, externals=NAT)
        moved = {f"d{k}": f"e{k}" for k in range(0, n, 10)}
        b = C.Facts(rename(rows, moved), externals=NAT)
        t0 = time.time()
        res = C.compare(a, b, {"kind": "rename", "mapping": {"declarations": moved}})
        secs = time.time() - t0
        self.assertEqual(res["execution"]["status"], "completed")
        self.assertEqual(res["coverage"]["unresolved"], 0)
        self.assertTrue(res["finding"]["complete"])
        self.assertLess(secs, 60, f"{secs:.1f}s for {n} declarations")
        print(f"\n[speed] {n} declarations, {len(moved)} renamed: {secs:.1f}s", file=sys.stderr)


class ReleaseRuleOneTest(unittest.TestCase):
    """Release rule 1."""

    def test_rule1_pass(self):
        res = C.compare(facts(base_rows()), facts(base_rows()), None)
        chk = C.as_check(res, "edition unchanged", lambda r: r["finding"]["classes"]["M0"] == 4)
        self.assertEqual(chk["outcome"], "pass")
        self.assertTrue(C.release_rule_1([chk])["finding"]["satisfied"])

    def test_rule1_skip_only_on_independent_documented_grounds(self):
        ok = C.check_record("toolchain fixtures", applicability={"applies": False, "grounds": "no toolchain change in "
                                                                  "this release", "source": "VERSIONS.json diff"})
        self.assertEqual(ok["outcome"], "skip")
        selfjust = C.check_record("toolchain fixtures", applicability={
            "applies": False, "grounds": "Lean is not installed", "source": "runner", "basis": "unavailable"},
            execution={"status": "could_not_run", "reason": "lean: not found"})
        self.assertEqual(selfjust["outcome"], "fail")
        self.assertIn("unavailable test cannot justify its own exclusion", selfjust["why"])
        undocumented = C.check_record("x", applicability={"applies": False, "grounds": "seems fine"})
        self.assertEqual(undocumented["outcome"], "fail")

    def test_rule1_could_not_run_timeout_resources_are_failed_with_reason(self):
        for status, reason in (("could_not_run", "lean missing"), ("timeout", "900s"),
                               ("resources_exhausted", "out of memory")):
            chk = C.check_record("edition comparison", execution={"status": status, "reason": reason})
            self.assertEqual((chk["outcome"], chk["failure"], chk["execution_reason"]), ("fail", "could_not_run", reason))
        res = C.compare(facts(base_rows()), "/nonexistent/facts", None)
        chk = C.as_check(res, "edition comparison", lambda r: True)
        self.assertEqual(chk["outcome"], "fail")
        self.assertEqual(chk["failure"], "could_not_run")
        self.assertTrue(chk["execution_reason"])

    def test_rule1_completed_incompatibility_is_successful_detection(self):
        rows = base_rows()
        b_rows = copy.deepcopy(rows)
        b_rows[3]["comp"] = "noncomputable"
        res = C.compare(facts(rows), facts(b_rows), None)
        self.assertEqual(res["execution"]["status"], "completed")
        chk = C.as_check(res, "no incompatible change", lambda r: r["finding"]["classes"]["M3"] == 0)
        self.assertEqual((chk["outcome"], chk["failure"]), ("fail", "detected"))
        rule = C.release_rule_1([chk])
        self.assertEqual(rule["finding"]["detections"], ["no incompatible change"])
        self.assertEqual(rule["finding"]["could_not_run"], [])

    def test_rule1_owner_exception_recorded_separately_failure_preserved(self):
        chk = C.check_record("computability", execution={"status": "completed"},
                             finding={"established": False, "observed": "Question.field noncomputable"},
                             owner_exception={"authority": "Owner", "reference": "the ruling, 1.0.1",
                                              "scope": "Question.field"})
        self.assertEqual(chk["outcome"], "fail")
        self.assertFalse(chk["owner_exception"]["granted_by_this_tool"])
        self.assertTrue(chk["owner_exception"]["valid_form"])
        rule = C.release_rule_1([chk])
        self.assertFalse(rule["finding"]["satisfied"])
        self.assertEqual(rule["owner_exceptions"][0]["failure_preserved"], "fail")
        forged = C.check_record("computability", execution={"status": "completed"}, finding={"established": False},
                                owner_exception={"authority": "lead"})
        self.assertFalse(forged["owner_exception"]["valid_form"])


# ---------------------------------------------------------------------- Lean-backed

def lean_available():
    try:
        import finder
        finder.lean_setup()
        return shutil.which("lean") is not None
    except (Exception, SystemExit):
        return False


LEAN = lean_available()

NEW = """
namespace N
def P (n : Nat) : Prop := n = n
theorem gen (n : Nat) : P n := rfl
theorem curried (a b : Nat) (h : a = b ∧ b = a) : b = a := h.2
theorem weak (n : Nat) (_h : 0 < n) : n = n := rfl
theorem iffy (a b : Nat) : a = b ↔ b = a := ⟨Eq.symm, Eq.symm⟩
theorem one_eq : 1 = 1 := rfl
def f (n : Nat) : Nat := Nat.succ n
def Q : Prop := True
def Sat {α : Type} (p : α → Prop) : Prop := ∃ _ : α, ∀ y, p y
end N
"""
OLD = """
namespace O
theorem inst : N.P 3 := N.gen 3
theorem unc (a b : Nat) (h1 : a = b) (h2 : b = a) : b = a := h2
theorem str (n : Nat) (h : 0 < n) (_h5 : 5 < n) : n = n := rfl
theorem rev (n : Nat) : n = n := rfl
theorem arb : 2 = 2 := rfl
theorem dir (a b : Nat) (h : a = b) : b = a := h.symm
theorem succ (n : Nat) : n + 1 = n + 1 := rfl
theorem vac (n : Nat) : (False → n = n) ∧ (False → n = n) := ⟨fun _ => rfl, fun _ => rfl⟩
def f (n : Nat) : Nat := n + 1
def Q : Prop := 2 + 2 = 4
def Sat {α : Type} (p : α → Prop) : Prop := ∀ x, p x
end O
"""


@unittest.skipUnless(LEAN, "Lean and the foundation are not available here (CI has none)")
class RecoveryLeanTest(unittest.TestCase):
    """M2: checked directional recovery in Lean (Recover.lean through compare.recover)."""

    @classmethod
    def setUpClass(cls):
        import finder
        cls.tmp = tempfile.TemporaryDirectory(prefix="recover-test-")
        root = pathlib.Path(cls.tmp.name)
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        cls.facts = {}
        for side, files in (("a", {"N/New.lean": NEW, "O/Old.lean": "import N.New\n" + OLD}),
                            ("b", {"N/New.lean": NEW})):
            src, out = root / side / "src", root / side / "olean"
            e = dict(env, LEAN_PATH=os.pathsep.join([str(out), paths[-1]]))
            units = []
            for rel, text in files.items():
                (src / rel).parent.mkdir(parents=True, exist_ok=True)
                (src / rel).write_text(text.lstrip("\n"), encoding="utf-8")
                olean = out / (rel[:-5] + ".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=e,
                                   capture_output=True, text=True)
                assert p.returncode == 0 and ": error" not in p.stdout, p.stdout + p.stderr
                units.append({"id": "research:" + rel[:-5], "tier": "research", "modpath": rel[:-5],
                              "module": rel[:-5].replace("/", "."), "olean": str(olean), "file": rel, "state": "ok"})
            finder.read_units(units, e, exe, key, {"lean": foundation["lean"], "foundation": "test"},
                              dump=root / side / "dump", jobs=1, say=lambda m: None)
            cls.facts[side] = C.load_facts(root / side / "dump")
            if side == "b":
                cls.env = e

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def run_requests(self, reqs):
        return C.recover(reqs, self.facts["a"], self.facts["b"], imports=["N.New"], env=self.env)

    def test_accept_instantiation_currying_and_strengthening_in_recovery_direction(self):
        t0 = time.time()
        out = self.run_requests([
            {"old": {"name": "O.inst", "statement": "N.P 3"}, "new": "N.gen", "adapter": "N.gen 3"},
            {"old": {"name": "O.unc", "statement": "∀ (a b : Nat), a = b → b = a → b = a"}, "new": "N.curried",
             "adapter": "fun a b h1 h2 => N.curried a b ⟨h1, h2⟩"},
            {"old": {"name": "O.str", "statement": "∀ (n : Nat), 0 < n → 5 < n → n = n"}, "new": "N.weak",
             "adapter": "fun n h _ => N.weak n h"},
            {"old": {"name": "O.dir", "statement": "∀ (a b : Nat), a = b → b = a"}, "new": "N.iffy",
             "adapter": "fun a b h => (N.iffy a b).mp h"},
            {"kind": "definition", "old": {"name": "O.f", "source": "(n : Nat) : Nat := n + 1"}, "new": "N.f",
             "statement": "∀ n, OLD n = N.f n", "adapter": "fun n => rfl"}])
        self.assertEqual(out["execution"]["status"], "completed", out["execution"])
        self.assertEqual(out["rejected"], [], json.dumps(out["rejected"], indent=1, ensure_ascii=False)[:3000])
        tr = {w["old"]["name"]: w for w in out["witnesses"]}
        self.assertIn("instantiation", tr["O.inst"]["transformation"])
        self.assertIn("pairing", tr["O.unc"]["transformation"])
        self.assertIn("drop_premise", tr["O.str"]["transformation"])
        self.assertIn("iff_direction", tr["O.dir"]["transformation"])
        self.assertEqual(tr["O.str"]["direction"], "one_way")
        self.assertEqual((tr["O.f"]["direction"], tr["O.f"]["transformation"]), ("both_ways", ["pointwise_eq"]))
        self.assertEqual(out["check"]["outcome"], "pass")
        # a witness is evidence for the engine: O.dir is M2 against B
        res = C.compare(self.facts["a"], self.facts["b"],
                        {"kind": "restate", "mapping": {"declarations": {"O.dir": "N.iffy", "O.inst": "N.gen"}},
                         "witnesses": out["witnesses"]}, {"allow_missing_facts": ["externals"]})
        self.assertEqual(cls(res, "O.dir"), "M2")
        self.assertEqual(cls(res, "O.inst"), "M2")
        print(f"\n[recovery] accepted 5 in {time.time() - t0:.1f}s", file=sys.stderr)

    def test_reject_iff_of_unrelated_proved_propositions(self):
        out = self.run_requests([
            {"kind": "definition", "old": {"name": "O.Q", "source": ": Prop := 2 + 2 = 4"}, "new": "N.Q",
             "statement": "OLD ↔ N.Q", "adapter": "⟨fun _ => trivial, fun _ => rfl⟩"},
            {"old": {"name": "O.arb", "statement": "2 = 2"}, "new": "N.one_eq", "adapter": "(fun _ => rfl) N.one_eq"}])
        self.assertEqual(out["witnesses"], [])
        whys = [" ".join(r["why"]) for r in out["rejected"]]
        self.assertIn("bare iff", whys[0])
        self.assertIn("unused citation", whys[1])
        self.assertEqual(out["check"]["failure"], "detected")
        self.assertIn("no proof of inequivalence", out["rejected"][0]["establishes"])

    def test_closed_premise_discharged_outright_but_not_from_a_non_binder_hypothesis(self):
        """Owner's ruling: a proof argument that uses no hypothesis of the adapter's context proves
        the instantiated premise outright and is accepted, recorded as `discharged_outright`; one built from a
        local hypothesis that is not an old binder (here `hf`, introduced at the conclusion) is still refused."""
        out = self.run_requests([
            {"old": {"name": "O.succ", "statement": "∀ (n : Nat), n + 1 = n + 1"}, "new": "N.weak",
             "adapter": "fun n => N.weak (n + 1) (Nat.succ_pos n)"},
            {"old": {"name": "O.vac", "statement": "∀ (n : Nat), (False → n = n) ∧ (False → n = n)"}, "new": "N.weak",
             "adapter": "fun n => ⟨fun hf => N.weak n hf.elim, fun hf => N.weak n hf.elim⟩"}])
        self.assertEqual(len(out["witnesses"]), 1, out["rejected"])
        w = out["witnesses"][0]
        self.assertIn("discharged_outright", w["transformation"])
        self.assertIn(w["discharged_outright"][0]["premise"], ("0 < n + 1", "0 < n.succ"))   # as the proof states it
        self.assertEqual(len(out["rejected"]), 1)
        self.assertIn("built with False.elim, not from the old binders", " ".join(out["rejected"][0]["why"]))

    def test_reject_reverse_only_weakening(self):
        out = self.run_requests([{"old": {"name": "O.rev", "statement": "∀ (n : Nat), n = n"}, "new": "N.weak"},
                                 {"old": {"name": "O.rev", "statement": "∀ (n : Nat), n = n"}, "new": "N.weak",
                                  "adapter": "fun n => N.weak n (Nat.lt_of_lt_of_le Nat.zero_lt_one sorry)"}])
        self.assertEqual(out["witnesses"], [])
        self.assertTrue(out["rejected"][0]["why"])                              # no adapter elaborates
        self.assertTrue(any("sorryAx" in w or "not from the old binders" in w for w in out["rejected"][1]["why"]))

    def test_reject_equivalence_silently_dropping_nonempty(self):
        src = "{α : Type} (p : α → Prop) : Prop := ∀ x, p x"
        good = ("fun {α} p _ => ⟨fun h => Nonempty.elim (inferInstance : Nonempty α) (fun a => ⟨a, h⟩), "
                "fun e => Exists.elim e (fun _ h => h)⟩")
        out = self.run_requests([
            {"kind": "definition", "old": {"name": "O.Sat", "source": src}, "new": "N.Sat",
             "statement": "∀ {α : Type} (p : α → Prop) [Nonempty α], OLD p ↔ N.Sat p", "constraints": [],
             "adapter": good},
            {"kind": "definition", "old": {"name": "O.Sat", "source": src}, "new": "N.Sat",
             "statement": "∀ {α : Type} (p : α → Prop), OLD p ↔ N.Sat p", "constraints": [],
             "adapter": "fun p => ⟨fun h => sorry, fun e => Exists.elim e (fun _ h => h)⟩"},
            {"kind": "definition", "old": {"name": "O.Sat", "source": src}, "new": "N.Sat",
             "statement": "∀ {α : Type} (p : α → Prop) [Nonempty α], OLD p ↔ N.Sat p",
             "constraints": ["Nonempty α"], "adapter": good}])
        self.assertEqual(len(out["rejected"]), 2, out["rejected"])
        self.assertIn("constraints are not the declared ones", " ".join(out["rejected"][0]["why"]))
        self.assertIn("sorry", " ".join(out["rejected"][1]["why"]))
        # declared, the constraint is the recorded scope, and the witness is conditional
        self.assertEqual(len(out["witnesses"]), 1, out["rejected"])
        self.assertEqual(out["witnesses"][0]["constraints"][0]["text"], "Nonempty α")


LIB = """
namespace Mathlib
def succ2 (n : Nat) : Nat := n + {k}
theorem succ2_pos (n : Nat) : 0 < succ2 n := Nat.succ_pos _
end Mathlib
"""
CONSUMER = """
import Mathlib.Succ
namespace T
def wrap (n : Nat) : Nat := Mathlib.succ2 n
def control (n : Nat) : Nat := Nat.add n n
theorem uses (n : Nat) : 0 < wrap n := {proof}
end T
"""


@unittest.skipUnless(LEAN, "Lean and the foundation are not available here (CI has none)")
class BoundaryLeanTest(unittest.TestCase):
    """The boundary fixtures end to end: a stand-in for a Mathlib dependency (`Mathlib.Succ`, outside the dumped
    population, so its constants are externals) and Lean core (`Nat.add`), with fixed Cascade consumers (`T.C`),
    compiled, dumped with the real reader, observed with `#eval`, and compared."""

    SIDES = {"a": (1, "Mathlib.succ2_pos n"),
             "proof": (1, "Nat.lt_of_lt_of_le (Mathlib.succ2_pos n) (Nat.le_refl _)"),
             "b": (2, "Mathlib.succ2_pos n")}

    @classmethod
    def setUpClass(cls):
        import finder
        cls.tmp = tempfile.TemporaryDirectory(prefix="boundary-test-")
        root = pathlib.Path(cls.tmp.name)
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        cls.dumps = {}
        for side, (k, proof) in cls.SIDES.items():
            src, out = root / side / "src", root / side / "olean"
            e = dict(env, LEAN_PATH=os.pathsep.join([str(out), paths[-1]]))
            units = []
            for rel, text in (("Mathlib/Succ.lean", LIB.replace("{k}", str(k))),
                              ("T/C.lean", CONSUMER.replace("{proof}", proof))):
                (src / rel).parent.mkdir(parents=True, exist_ok=True)
                (src / rel).write_text(text.lstrip("\n"), encoding="utf-8")
                olean = out / (rel[:-5] + ".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=e,
                                   capture_output=True, text=True)
                assert p.returncode == 0 and ": error" not in p.stdout, p.stdout + p.stderr
                if rel.startswith("T/"):                       # the population: Cascade's consumers only
                    units.append({"id": "research:T/C", "tier": "research", "modpath": "T/C", "module": "T.C",
                                  "olean": str(olean), "file": rel, "state": "ok"})
            dump = root / side / "dump"
            finder.read_units(units, e, exe, key, {"lean": foundation["lean"], "foundation": "test"},
                              dump=dump, jobs=1, say=lambda m: None)
            got = C.observe([{"name": "T.wrap", "expr": "T.wrap 3"}, {"name": "T.control", "expr": "T.control 3"}],
                            ["T.C"], env=e)
            assert got["execution"]["status"] == "completed", got
            cls.dumps[side] = (dump, got["rows"])

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def facts(self, side, observed=True):
        dump, rows = self.dumps[side]
        obs = dump / "observations.jsonl"
        if observed:
            obs.write_text("".join(json.dumps(r) + "\n" for r in rows))
        elif obs.exists():
            obs.unlink()
        return C.load_facts(dump)

    def test_boundary_lean_externals_recorded(self):
        f = self.facts("a")
        self.assertIn("Mathlib.succ2", f.externals)
        self.assertEqual(f.externals["Mathlib.succ2"]["root"], "Mathlib")
        self.assertEqual(f.externals["Nat.add"]["root"], "Init")
        self.assertEqual(f.observations["T.wrap"]["T.wrap 3"], "4")

    def test_boundary_lean_pin_or_proof_only_change_is_M0(self):
        res = C.compare(self.facts("a"), self.facts("proof"), None)
        self.assertEqual(res["execution"]["status"], "completed", res["execution"])
        self.assertEqual(res["finding"]["classes"]["M0"], res["coverage"]["declarations_a"])
        self.assertEqual(rec(res, "T.uses")["grounding"], "changed")
        self.assertEqual(res["finding"]["version"], {"status": "proposed", "level": "patch", "because": []})

    def test_boundary_lean_changed_evaluation_is_M3_control_M0(self):
        res = C.compare(self.facts("a"), self.facts("b"), None)
        self.assertEqual(cls(res, "T.wrap"), "M3")
        self.assertEqual(rec(res, "T.wrap")["observation"]["expressions"][0], {"expr": "T.wrap 3", "a": "4", "b": "5"})
        self.assertEqual(cls(res, "T.control"), "M0")
        self.assertEqual(cls(res, "T.uses"), "unresolved:observation_withheld")   # not propagated as M3
        up = [u for u in res["finding"]["upstream_changes"] if u["name"] == "Mathlib.succ2"]
        self.assertEqual((len(up), up[0]["kind"], up[0]["owner"]), (1, "external_implementation_changed", "mathlib"))

    def test_boundary_lean_required_observation_withheld_is_unresolved(self):
        res = C.compare(self.facts("a"), self.facts("b", observed=False), None)
        self.assertEqual(cls(res, "T.wrap"), "unresolved:observation_withheld")
        self.assertEqual(cls(res, "T.control"), "unresolved:observation_withheld")   # its observation is missing too
        self.assertGreater(res["coverage"]["unresolved"], 0)
        self.assertEqual(res["finding"]["version"]["status"], "lower_bound")
        self.assertIn("observations", [e["what"] for e in res["coverage"]["exclusions"]])



DERIVED = """
namespace IR.FixedGraph
inductive SF where
  | tt
  | ff
  | route (S T : List Nat) (l : Nat)
  | ex (x : Nat)
  | some (a x : Nat)
  | same (as : List Nat) (s r : Nat)
  | co (a b x : Nat)
  | not (p : SF)
  | and (p q : SF)
  | or (p q : SF)
  deriving DecidableEq
theorem use (x : SF) : decide (x = x) = true := by simp
end IR.FixedGraph
"""


@unittest.skipUnless(LEAN, "Lean and the foundation are not available here (CI has none)")
class ModuleMoveLeanTest(unittest.TestCase):
    """A module move compiled with the real elaborator and read with the real reader: `deriving DecidableEq` in
    `R.«RR-04».G`, then in `X.R.«RR-04».G`.  The hygienic children Lean names after the module follow the move."""

    OLD, NEW = "R.«RR-04».G", "X.R.«RR-04».G"

    @classmethod
    def setUpClass(cls):
        import finder
        cls.tmp = tempfile.TemporaryDirectory(prefix="module-move-test-")
        root = pathlib.Path(cls.tmp.name)
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        cls.facts = {}
        for side, mod in (("a", cls.OLD), ("b", cls.NEW)):
            plain = mod.replace("«", "").replace("»", "")
            rel = plain.replace(".", "/") + ".lean"
            src, out = root / side / "src", root / side / "olean"
            e = dict(env, LEAN_PATH=os.pathsep.join([str(out), paths[-1]]))
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(DERIVED.lstrip("\n"), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=e,
                               capture_output=True, text=True)
            assert p.returncode == 0 and ": error" not in p.stdout, p.stdout + p.stderr
            units = [{"id": "research:" + rel[:-5], "tier": "research", "modpath": rel[:-5], "module": mod,
                      "olean": str(olean), "file": rel, "state": "ok"}]
            dump = root / side / "dump"
            finder.read_units(units, e, exe, key, {"lean": foundation["lean"], "foundation": "test"},
                              dump=dump, jobs=1, say=lambda m: None)
            cls.facts[side] = dump

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_module_move_lean_macro_scoped_children_follow_the_module(self):
        a, b = C.load_facts(self.facts["a"]), C.load_facts(self.facts["b"])
        scoped = [d["name"] for d in a.decls if "._@." in d["name"]]
        self.assertTrue(scoped, "deriving DecidableEq produced no hygienic declaration")
        self.assertTrue(all("._@.R.RR-04.G." in n for n in scoped), scoped)
        moves = {"modules": {self.OLD: self.NEW}}
        res = C.verify_relocation(a, b, {"kind": "move", "mapping": moves})
        self.assertTrue(res["certified"], res.get("refusals"))
        for n in scoped:
            self.assertEqual(rec(res, n)["target"]["name"], n.replace("._@.R.RR-04.G.", "._@.X.R.RR-04.G."))
        self.assertEqual(cls(res, "IR.FixedGraph.instDecidableEqSF"), "M1")
        # with relocate's explicit entries for the derived names
        explicit = {n: n.replace("._@.R.RR-04.G.", "._@.X.R.RR-04.G.") for n in scoped}
        res = C.verify_relocation(a, b, {"kind": "move", "mapping": dict(moves, declarations=explicit)})
        self.assertTrue(res["certified"], res.get("refusals"))
        # one that disagrees is refused
        explicit[scoped[0]] = explicit[scoped[0]] + "x"
        res = C.verify_relocation(a, b, {"kind": "move", "mapping": dict(moves, declarations=explicit)})
        self.assertFalse(res["certified"])
        self.assertEqual(cls(res, scoped[0]), "unresolved:sigma_ambiguous")

# relocate's JOIN fixture (tests/relocate_test.py), with a private local notation beside the public syntax kind
MACROS = """namespace {ns}
inductive Col | red | blue deriving DecidableEq
syntax "twice! " term : term
macro_rules | `(twice! $x) => `($x + $x)
def four : Nat := twice! 2
local notation "dbl" => Nat.succ
def six : Nat := dbl 5
end {ns}
"""


@unittest.skipUnless(LEAN, "Lean and the foundation are not available here (CI has none)")
class NameLiteralLeanTest(unittest.TestCase):
    """A syntax kind's name is a literal in its parser, macro and unexpander (Dump.lean `nl`): it follows a module
    move and a namespace rename under σ like any reference, so the move and the rename are M1."""

    SIDES = {"a": ("M.Mac", "Mac"), "b": ("CascadeMemory.Successor.M.Mac", "Mac"), "c": ("M.Mac", "Cascade.Mac")}

    @classmethod
    def setUpClass(cls):
        import finder
        cls.tmp = tempfile.TemporaryDirectory(prefix="name-literal-test-")
        root = pathlib.Path(cls.tmp.name)
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        cls.facts = {}
        for side, (mod, ns) in cls.SIDES.items():
            rel = mod.replace(".", "/") + ".lean"
            src, out = root / side / "src", root / side / "olean"
            e = dict(env, LEAN_PATH=os.pathsep.join([str(out), paths[-1]]))
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(MACROS.format(ns=ns), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=e,
                               capture_output=True, text=True)
            assert p.returncode == 0 and ": error" not in p.stdout, p.stdout + p.stderr
            units = [{"id": "research:" + rel[:-5], "tier": "research", "modpath": rel[:-5], "module": mod,
                      "olean": str(olean), "file": rel, "state": "ok"}]
            dump = root / side / "dump"
            finder.read_units(units, e, exe, key, {"lean": foundation["lean"], "foundation": "test"},
                              dump=dump, jobs=1, say=lambda m: None)
            cls.facts[side] = C.load_facts(dump)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def aux(self, a, b):
        """relocate's explicit entries for the names Lean derives from the module and namespace
        (`_aux_<module>___macroRules_<kind>_1`, `…___unexpand_…`): the one counterpart of each, as relocate
        computes it from the compiled names."""
        def key(n):
            return tuple(w in n for w in ("macroRules", "unexpand", "termTwice", "termDbl", "Nat_succ", "_private"))
        out = {}
        for d in a.decls:
            if "_aux_" in d["name"]:
                [n] = [e["name"] for e in b.decls if "_aux_" in e["name"] and key(e["name"]) == key(d["name"])]
                # a private name is mapped by its user part; the module it embeds follows the module map
                out[C.PRIVATE.sub(r"\2", d["name"])] = C.PRIVATE.sub(r"\2", n)
        return out

    def test_module_move_certifies(self):
        a, b = self.facts["a"], self.facts["b"]
        lits = [d["name"] for d in a.decls if d.get("vn")]
        self.assertGreaterEqual(len(lits), 4, lits)        # two kinds, a macro, an unexpander at least
        sigma = {"kind": "move", "mapping": {"modules": {"M.Mac": "CascadeMemory.Successor.M.Mac"},
                                             "declarations": self.aux(a, b)}}
        res = C.verify_relocation(a, b, sigma)
        self.assertTrue(res["certified"], res.get("refusals"))
        for n in lits:
            self.assertEqual(cls(res, n), "M1", n)

    def test_namespace_rename_certifies(self):
        a, c = self.facts["a"], self.facts["c"]
        sigma = {"kind": "rename", "mapping": {"namespaces": {"Mac": "Cascade.Mac"},
                                               "declarations": self.aux(a, c)}}
        res = C.verify_relocation(a, c, sigma)
        self.assertTrue(res["certified"], res.get("refusals"))
        self.assertEqual(cls(res, "Mac.termTwice!_"), "M1")

    def test_literals_are_compared(self):
        # a kind's name literal that does not follow σ is a difference, not a pass
        a, b = self.facts["a"], self.facts["b"]
        broken = copy.deepcopy(b)
        for d in broken.decls:
            if d.get("vn") and "macroRules" in d["name"] and "termTwice" in d["name"]:
                d["vn"] = tuple(x + "x" for x in d["vn"])
        sigma = {"kind": "move", "mapping": {"modules": {"M.Mac": "CascadeMemory.Successor.M.Mac"},
                                             "declarations": self.aux(a, b)}}
        res = C.verify_relocation(a, broken, sigma)
        self.assertFalse(res["certified"])


REPR = """namespace {ns}
inductive T | a | b deriving Repr
def step (n : Nat) : Nat := n + 1
syntax "stp " term : tactic
macro_rules | `(tactic| stp $x) => `(tactic| exact (step $x))
def seven : Nat := by stp 6
{extra}
end {ns}
"""


@unittest.skipUnless(LEAN, "Lean and the foundation are not available here (CI has none)")
class PrintedNameLeanTest(unittest.TestCase):
    """A derived `Repr` prints its constructors' full names as strings (Dump.lean `sl`), and a tactic macro's
    quotation names its current namespace (`ns`): both follow σ.  A string σ would rename but the source did not
    rewrite is refused with its reason."""

    SIDES = {"a": ("Old.Ns", ""), "b": ("New.Ns", ""),
             "as": ("Old.Ns", 'def s : String := "Old.Ns.T.a"'),
             "bs": ("New.Ns", 'def s : String := "Old.Ns.T.a"'),       # relocate edits identifiers, not strings
             "bs_ok": ("New.Ns", 'def s : String := "New.Ns.T.a"'),
             "a4": ("Old.Ns.Mac", ""), "b6": ("Cascade.Form.Glue.Examples.Mac", "")}

    @classmethod
    def setUpClass(cls):
        import finder
        cls.tmp = tempfile.TemporaryDirectory(prefix="printed-name-test-")
        root = pathlib.Path(cls.tmp.name)
        env, paths, foundation, project = finder.lean_setup()
        exe, key = finder.build_tool(env, foundation)
        cls.facts = {}
        for side, (ns, extra) in cls.SIDES.items():
            rel, mod = "M/Rep.lean", "M.Rep"
            src, out = root / side / "src", root / side / "olean"
            e = dict(env, LEAN_PATH=os.pathsep.join([str(out), paths[-1]]))
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(REPR.format(ns=ns, extra=extra), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=e,
                               capture_output=True, text=True)
            assert p.returncode == 0 and ": error" not in p.stdout, p.stdout + p.stderr
            units = [{"id": "research:" + rel[:-5], "tier": "research", "modpath": rel[:-5], "module": mod,
                      "olean": str(olean), "file": rel, "state": "ok"}]
            dump = root / side / "dump"
            finder.read_units(units, e, exe, key, {"lean": foundation["lean"], "foundation": "test"},
                              dump=dump, jobs=1, say=lambda m: None)
            cls.facts[side] = C.load_facts(dump)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    @staticmethod
    def pairs(a, b, old, new):
        """relocate's explicit entries, one per declaration: the namespace prefix replaced, and the names Lean
        derives from the namespace (`_aux_M_Rep___macroRules_<kind>_1`) paired by what they are for."""
        names = {d["name"] for d in b.decls}
        out = {}
        for d in a.decls:
            n = d["name"]
            m = new + n[len(old):] if n.startswith(old + ".") else n
            if m not in names:
                [m] = [x for x in names if "_aux_" in x and "macroRules" in x and "_aux_" in n and "macroRules" in n]
            out[n] = m
        return out

    def test_repr_rename_certifies(self):
        a, b = self.facts["a"], self.facts["b"]
        printed = [d["name"] for d in a.decls if d.get("vs")]
        self.assertTrue(printed, [d["name"] for d in a.decls])
        self.assertIn("Old.Ns.T.a", a.decls[a.by_name[printed[0]][0]]["vs"])
        for sigma in ({"kind": "rename", "mapping": {"namespaces": {"Old.Ns": "New.Ns"},
                                                     "declarations": {k: v for k, v in self.pairs(a, b, "Old.Ns", "New.Ns").items()
                                                                      if "_aux_" in k}}},
                      {"kind": "move", "mapping": {"declarations": self.pairs(a, b, "Old.Ns", "New.Ns")}}):
            res = C.verify_relocation(a, b, sigma)
            self.assertTrue(res["certified"], res.get("refusals"))
            for n in printed:
                self.assertEqual(cls(res, n), "M1", n)

    def test_unrewritten_string_is_refused(self):
        a, b = self.facts["as"], self.facts["bs"]
        sigma = {"kind": "move", "mapping": {"declarations": self.pairs(a, b, "Old.Ns", "New.Ns")}}
        res = C.verify_relocation(a, b, sigma)
        self.assertFalse(res["certified"])
        self.assertNotEqual(cls(res, "Old.Ns.s"), "M1")
        self.assertIn("a string naming Old.Ns.T.a was not renamed to New.Ns.T.a", json.dumps(res))
        # rewritten, it certifies; and a string σ leaves in place is accepted
        ok = C.verify_relocation(a, self.facts["bs_ok"], sigma)
        self.assertTrue(ok["certified"], ok.get("refusals"))
        same = C.verify_relocation(a, self.facts["as"], {"kind": "move", "mapping": {"modules": {}}})
        self.assertTrue(same["certified"], same.get("refusals"))

    def test_kind_grows_from_four_to_six_components(self):
        a, b = self.facts["a4"], self.facts["b6"]
        kind = "Old.Ns.Mac.tacticStp_"
        macro = [d for d in a.decls if "macroRules" in d["name"]]
        self.assertEqual(len(macro), 1)
        self.assertIn(kind, macro[0]["vn"])
        self.assertEqual(macro[0]["vns"], ("Old.Ns.Mac",))
        # the builders of the kind's literal (mkStr4) and of the namespace's (mkStr3) are not constants of the value;
        # mkStr4 remains only for `Lean.Parser.Term.paren` and the like, which name nothing without `import Lean`
        self.assertNotIn("Lean.Name.mkStr3", macro[0]["vc"])
        self.assertNotIn("Lean.Name.mkStr6", self.facts["b6"].decls[[d["i"] for d in b.decls if "macroRules" in d["name"]][0]]["vc"])
        # the real trial's σ: explicit declarations only, so the namespace's image is derived from them
        sigma = {"kind": "move", "mapping": {"declarations": self.pairs(a, b, "Old.Ns.Mac", "Cascade.Form.Glue.Examples.Mac")}}
        res = C.verify_relocation(a, b, sigma)
        self.assertTrue(res["certified"], res.get("refusals"))
        self.assertEqual(cls(res, macro[0]["name"]), "M1")
        self.assertEqual(cls(res, kind), "M1")
        # a namespace literal that does not follow σ is a difference
        broken = copy.deepcopy(b)
        for d in broken.decls:
            if d.get("vns"):
                d["vns"] = ("Old.Ns.Mac",)
        self.assertFalse(C.verify_relocation(a, broken, sigma)["certified"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
