#!/usr/bin/env python3
"""Synthetic controls; no actual cases, standing or release decisions are created."""
import copy
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import case_bank as cb


def fixture():
    d = {"schema": cb.SCHEMA, "cases": [], "batches": []}
    for i in range(16):
        cb.add_case(d, {"id": "TEST-" + str(i), "family": "family-" + str(i // 2),
                       "original": "Synthetic situation " + str(i), "domains": ["water" if i < 8 else "fire"],
                       "scale": "component", "complexity": "simple", "difficulty": "easy"})
    return d


def rule(evaluation=False):
    r = {"slots": [{"name": "water", "where": {"domains": ["water"]}}, {"name": "fire", "where": {"domains": ["fire"]}}]}
    if evaluation:
        r["evaluation"] = {"candidate_sha256": "a" * 64, "frozen_at": "2000-01-01T00:00:00+00:00",
                           "scope": "TEST", "capabilities": ["TEST"], "material_change_rule": "TEST criterion",
                           # v4 claim-specific usage review (Setup and Records R3); synthetic basis, no exclusions
                           "usage_review": {"basis": "TEST fixture usage basis", "excluded_families": []}}
        r["commission"] = "TEST"
    return r


def draw(d, r=None, kind="discovery", name="TEST-B1", seed="seed"):
    return cb.select(d, r or rule(kind == "evaluation"), seed, kind, name, cb.sha(cb.canonical(d)))


class Controls(unittest.TestCase):
    def test_description_only_is_valid_but_not_sampleable(self):
        d = {"schema": cb.SCHEMA, "cases": [], "batches": []}
        cb.add_case(d, {"id": "TEST-unclassified", "original": "A stable original description."})
        cb.validate(d)
        cb.open_case(d, "TEST-unclassified", "TEST examination before classification")
        with self.assertRaises(ValueError): cb.choose(d, {"slots": [{"name": "one"}]}, "s", "discovery")
        c = d["cases"][0]
        c.update(family="later-family", domains=["water"], scale="component", complexity="simple", difficulty="easy")
        self.assertEqual(cb.exposures(d)["later-family"], 1)

    def test_reproducible_across_population_order(self):
        d = fixture(); rev = copy.deepcopy(d); rev["cases"].reverse()
        a, ah = cb.choose(d, rule(), "s", "discovery"); b, bh = cb.choose(rev, rule(), "s", "discovery")
        self.assertEqual(ah, bh); self.assertEqual([x["id"] for x in a], [x["id"] for x in b])

    def test_domain_only_draw_accepts_case_without_unused_labels(self):
        d = {"schema": cb.SCHEMA, "cases": [], "batches": []}
        cb.add_case(d, {"id": "TEST-domain-only", "family": "water-family",
                        "original": "Synthetic water situation.", "domains": ["water"]})
        domain_slot = {"name": "water", "where": {"domains": ["water"]}}
        scale_slot = {"name": "water-component", "where": {"domains": ["water"], "scale": ["component"]}}
        with self.assertRaisesRegex(ValueError, "insufficient eligible distinct families"):
            cb.choose(d, {"slots": [scale_slot]}, "seed", "discovery")
        selected = draw(d, {"slots": [domain_slot]})["selected"]
        self.assertEqual([c["id"] for c in selected], ["TEST-domain-only"])
        for label in ("scale", "complexity", "difficulty"):
            self.assertNotIn(label, selected[0])

    def test_groups_and_no_duplicate_family(self):
        d = fixture(); b = draw(d)
        self.assertEqual(len({x["family"] for x in b["selected"]}), 2)
        self.assertEqual(b["selected"][0]["domains"], ["water"])
        self.assertNotIn("original", b["selected"][0])

    def test_overlapping_groups_find_feasible_assignment(self):
        d = fixture(); d["cases"] = [d["cases"][0], d["cases"][8]]
        r = {"slots": [{"name": "either", "where": {}}, {"name": "onlywater", "where": {"domains": ["water"]}}]}
        b = draw(d, r); self.assertEqual(b["selected"][0]["domains"], ["fire"])

    def test_insufficient_family_refuses_without_mutation(self):
        d = fixture(); d["cases"] = d["cases"][:2]; before = copy.deepcopy(d)
        with self.assertRaises(ValueError): draw(d, {"slots": [{"name": "one"}, {"name": "two"}]})
        self.assertEqual(d, before)

    def test_reserved_is_unexposed_but_unavailable(self):
        d = fixture(); b = draw(d)
        self.assertTrue(all(cb.exposures(d).get(x["family"], 0) == 0 for x in b["selected"]))
        c = draw(d, name="TEST-B2")
        self.assertFalse({x["family"] for x in b["selected"]} & {x["family"] for x in c["selected"]})

    def test_opening_exposes_family_and_does_not_repeat(self):
        d = fixture(); b = draw(d); cb.open_batch(d, b["id"]); ex = cb.exposures(d)
        cb.open_batch(d, b["id"]); self.assertEqual(ex, cb.exposures(d))
        self.assertTrue(all(ex[x["family"]] == 1 for x in b["selected"]))

    def test_failed_evaluation_consumes_freshness(self):
        d = fixture(); b = draw(d, kind="evaluation"); cb.open_batch(d, b["id"]); cb.close_batch(d, b["id"], "failed")
        # v4: the claim-specific usage review encodes the families already used as explicit exclusions
        r2 = rule(True); r2["evaluation"]["usage_review"]["excluded_families"] = sorted({x["family"] for x in b["selected"]})
        c = draw(d, r2, kind="evaluation", name="TEST-B2")
        self.assertFalse({x["family"] for x in b["selected"]} & {x["family"] for x in c["selected"]})

    def test_outside_opening_invalidates_reserved_evaluation(self):
        d = fixture(); b = draw(d, kind="evaluation")
        b["algorithm"] = cb.ALGORITHM  # historical (pre-v4) issued reservation keeps its zero-opening gate (R3)
        variant = next(c for c in d["cases"] if c["family"] == b["selected"][0]["family"] and c["id"] != b["selected"][0]["id"])
        cb.open_case(d, variant["id"], "TEST prior examination")
        with self.assertRaises(ValueError): cb.open_batch(d, b["id"])
        self.assertNotIn("opened_at", b)

    def test_evaluation_requires_real_shape_freeze(self):
        d = fixture()
        with self.assertRaises(ValueError): draw(d, rule(), kind="evaluation")
        r = rule(True); r["evaluation"]["frozen_at"] = "2999-01-01T00:00:00+00:00"
        with self.assertRaises(ValueError): draw(d, r, kind="evaluation")

    def test_original_edit_and_id_overwrite_rejected(self):
        d = fixture()
        with self.assertRaises(ValueError): cb.add_case(d, copy.deepcopy(d["cases"][0]))
        d["cases"][0]["original"] = "Changed text"
        with self.assertRaises(ValueError): cb.validate(d)

    def test_correction_preserves_family_exposure(self):
        d = fixture(); c = d["cases"][0]; cb.open_case(d, c["id"], "TEST")
        correction = dict(c, id="TEST-corrected", original="Corrected TEST", corrects=c["id"])
        correction.pop("opened_outside_batches")
        cb.add_case(d, correction)
        self.assertEqual(cb.exposures(d)[correction["family"]], 1)

    def test_closed_unopened_reservation_can_be_released(self):
        d = fixture(); b = draw(d)
        cb.close_batch(d, b["id"], "withdrawn")
        self.assertEqual(cb.reservations(d), set())
        self.assertEqual(sum(cb.exposures(d).values()), 0)

    def test_same_batch_cannot_be_redrawn(self):
        d = fixture(); draw(d)
        with self.assertRaises(ValueError): draw(d, seed="convenient")

    def test_fresh_discovery_preferred(self):
        d = fixture()
        for c in d["cases"][:6]: cb.open_case(d, c["id"], "TEST")
        b = draw(d)
        self.assertEqual(b["selected"][0]["family"], "family-3")

    def test_source_channel_not_compulsory(self):
        d = fixture(); self.assertEqual(len(draw(d)["selected"]), 2)
        r = rule(); r["slots"][0]["where"]["source_channel"] = ["inspection"]
        with self.assertRaises(ValueError): cb.choose(fixture(), r, "s", "discovery")

    def test_setup_not_sampled(self):
        d = fixture()
        for c in d["cases"]: c["use"] = "setup"
        with self.assertRaises(ValueError): draw(d)

    def test_moved_file_and_lock_protection(self):
        with tempfile.TemporaryDirectory() as t:
            p = Path(t) / "collection.json"; d = fixture(); raw = cb.canonical(d); p.write_bytes(raw)
            with cb.locked(p):
                with self.assertRaises(ValueError):
                    with cb.locked(p): pass
                p.write_bytes(b"intervening work")
                with self.assertRaises(ValueError): cb.save(p, d, raw)
                self.assertEqual(p.read_bytes(), b"intervening work")

    def test_lock_creates_and_removes_no_file(self):
        # 1March03: a bank write leaves the directory holding exactly the collection file.
        with tempfile.TemporaryDirectory() as t:
            p = Path(t) / "collection.json"; d = fixture(); raw = cb.canonical(d); p.write_bytes(raw)
            with cb.locked(p):
                self.assertEqual(sorted(x.name for x in Path(t).iterdir()), ["collection.json"])
                draw(d); cb.save(p, d, raw)
            self.assertEqual(sorted(x.name for x in Path(t).iterdir()), ["collection.json"])
            with cb.locked(p): pass  # lock is released after replacement

    def test_lock_excludes_second_process(self):
        import subprocess
        with tempfile.TemporaryDirectory() as t:
            p = Path(t) / "collection.json"; p.write_bytes(cb.canonical(fixture()))
            code = ("import sys; sys.path.insert(0, %r); import case_bank as cb; from pathlib import Path\n"
                    "try:\n with cb.locked(Path(%r)): print('ACQUIRED')\nexcept ValueError: print('HELD')") % (
                        str(Path(cb.__file__).parent), str(p))
            with cb.locked(p):
                out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True).stdout.strip()
            self.assertEqual(out, "HELD")
            out = subprocess.run([sys.executable, "-c", code], capture_output=True, text=True).stdout.strip()
            self.assertEqual(out, "ACQUIRED")

    def test_write_readback_roundtrip(self):
        with tempfile.TemporaryDirectory() as t:
            p = Path(t) / "collection.json"; d = fixture(); raw = cb.canonical(d); p.write_bytes(raw)
            with cb.locked(p):
                draw(d); h = cb.save(p, d, raw)
            self.assertEqual(h, cb.sha(p.read_bytes())); cb.validate(json.loads(p.read_bytes()))



def correct(d, target, new_id=None, **changes):
    """Add a same-family correction of `target` through the ordinary add path."""
    base = next(c for c in d["cases"] if c["id"] == target)
    c = {k: v for k, v in base.items() if k not in ("opened_outside_batches", "original_sha256")}
    c.update(id=new_id or target + "-c1", original="Corrected " + base["original"], corrects=target, **changes)
    cb.add_case(d, c)
    return c


def one_family(n=2):
    d = {"schema": cb.SCHEMA, "cases": [], "batches": []}
    for i in range(n):
        cb.add_case(d, {"id": "TEST-F" + str(i), "family": "fam-" + str(i), "original": "Synthetic " + str(i),
                        "domains": ["water"], "scale": "component", "complexity": "simple", "difficulty": "easy"})
    return d


WATER = {"slots": [{"name": "water", "where": {"domains": ["water"]}}]}


class Supersession(unittest.TestCase):
    def ids(self, d, r=WATER, seed="s"):
        return {c["id"] for c in cb.choose(d, r, seed, "discovery")[0]}

    def test_old_versus_current_selection(self):
        d = one_family(1); correct(d, "TEST-F0")
        for seed in range(20):
            self.assertEqual(self.ids(d, seed=seed), {"TEST-F0-c1"})
        self.assertEqual(cb.superseded(d), {"TEST-F0": ["TEST-F0-c1"]})
        self.assertEqual(len(cb.validate(d)), 2)  # exact original lookup kept
        cb.open_case(d, "TEST-F0", "TEST exact original still openable")

    def test_current_version_qualifies_on_own_labels(self):
        d = one_family(1); correct(d, "TEST-F0", domains=["fire"])
        with self.assertRaisesRegex(ValueError, "insufficient"): cb.choose(d, WATER, "s", "discovery")
        r = {"slots": [{"name": "fire", "where": {"domains": ["fire"]}}]}
        self.assertEqual(self.ids(d, r), {"TEST-F0-c1"})

    def test_exposed_predecessor_keeps_family_exposure_and_ordering(self):
        d = one_family(2); cb.open_case(d, "TEST-F0", "TEST prior examination"); correct(d, "TEST-F0")
        self.assertEqual(cb.exposures(d)["fam-0"], 1)
        for seed in range(20):
            self.assertEqual(self.ids(d, seed=seed), {"TEST-F1"})  # fresh family first
        ev = dict(WATER, commission="TEST", evaluation=rule(True)["evaluation"])
        ev["evaluation"]["usage_review"]["excluded_families"] = ["fam-0"]  # v4: exposed family excluded by the review
        self.assertEqual({c["id"] for c in cb.choose(d, ev, "s", "evaluation")[0]}, {"TEST-F1"})
        d2 = one_family(1); correct(d2, "TEST-F0"); b = draw(d2, WATER)
        self.assertEqual(b["selected"][0]["id"], "TEST-F0-c1")

    def test_reserved_batch_naming_original_blocks_corrected_version(self):
        d = one_family(2)
        b = draw(d, {"slots": [{"name": "w", "where": {"domains": ["water"]}}]}, seed="x")
        target = b["selected"][0]["id"]; other = ({"TEST-F0", "TEST-F1"} - {target}).pop()
        correct(d, target)
        for seed in range(10): self.assertEqual(self.ids(d, seed=seed), {other})
        cb.open_case(d, target, "TEST opening superseded original")
        self.assertEqual(cb.exposures(d)[b["selected"][0]["family"]], 1)

    def test_historical_batch_validates_with_untouched_provenance(self):
        d = one_family(1); b = draw(d, WATER); b["algorithm"] = "sha256-family-matching-v2"
        stored = copy.deepcopy(b); correct(d, "TEST-F0")
        cb.validate(d); self.assertEqual(d["batches"][0], stored)
        self.assertEqual(stored["selected"][0]["id"], "TEST-F0")
        cb.close_batch(d, b["id"], "withdrawn")
        nb = draw(d, WATER, name="TEST-B2")
        self.assertEqual(nb["algorithm"], cb.ALGORITHM); self.assertNotEqual(cb.ALGORITHM, "sha256-family-matching-v2")
        self.assertEqual(nb["superseded_excluded"], ["TEST-F0"]); self.assertEqual(nb["selected"][0]["id"], "TEST-F0-c1")

    def test_population_unchanged_without_corrections(self):
        d = fixture(); _, h = cb.choose(d, rule(), "s", "discovery")
        pool = [c for c in d["cases"]]
        self.assertEqual(h, cb.sha(cb.canonical(sorted([cb.metadata(c) for c in pool], key=lambda x: x["id"]))))

    def test_domain_only_corrected_case(self):
        d = {"schema": cb.SCHEMA, "cases": [], "batches": []}
        cb.add_case(d, {"id": "TEST-D", "family": "dfam", "original": "Domain-only water.", "domains": ["water"]})
        correct(d, "TEST-D")
        selected = draw(d, WATER)["selected"]
        self.assertEqual([c["id"] for c in selected], ["TEST-D-c1"])
        for label in ("scale", "complexity", "difficulty"): self.assertNotIn(label, selected[0])

    def test_correction_chain_only_last_is_current(self):
        d = one_family(1); correct(d, "TEST-F0"); correct(d, "TEST-F0-c1", "TEST-F0-c2")
        for seed in range(20): self.assertEqual(self.ids(d, seed=seed), {"TEST-F0-c2"})
        self.assertEqual(cb.superseded(d), {"TEST-F0": ["TEST-F0-c1"], "TEST-F0-c1": ["TEST-F0-c2"]})

    def test_two_current_variants_respect_one_per_family(self):
        d = one_family(1); correct(d, "TEST-F0", "TEST-F0-a"); correct(d, "TEST-F0", "TEST-F0-b")
        seen = set()
        for seed in range(40): seen |= self.ids(d, seed=seed)
        self.assertEqual(seen, {"TEST-F0-a", "TEST-F0-b"})  # both independent corrections are current
        with self.assertRaisesRegex(ValueError, "insufficient"):
            cb.choose(d, {"slots": [{"name": "a", "where": {}}, {"name": "b", "where": {}}]}, "s", "discovery")
        d2 = one_family(1)
        cb.add_case(d2, {"id": "TEST-F0-v", "family": "fam-0", "original": "Variant", "domains": ["water"]})
        seen = set()
        for seed in range(40): seen |= self.ids(d2, seed=seed)
        self.assertEqual(seen, {"TEST-F0", "TEST-F0-v"})

    def test_malformed_links_raise(self):
        def bad(mutate, msg):
            d = one_family(2); correct(d, "TEST-F0"); mutate(d)
            with self.assertRaisesRegex(ValueError, msg): cb.validate(d)
        c1 = lambda d: next(c for c in d["cases"] if c["id"] == "TEST-F0-c1")
        bad(lambda d: c1(d).update(corrects="TEST-F0-c1"), "itself")
        bad(lambda d: d["cases"][0].update(corrects="TEST-F0-c1"), "cycle")
        for v in ("", "  ", None, 7, ["TEST-F0"]):
            bad(lambda d, v=v: c1(d).update(corrects=v), "nonempty case ID")
        bad(lambda d: c1(d).update(corrects="TEST-missing"), "missing corrected original")
        bad(lambda d: c1(d).update(corrects="TEST-F1"), "retain family")
        bad(lambda d: c1(d).update(use="setup"), "retain use")

    def test_use_change_rejected_on_add_not_silent(self):
        d = one_family(1)
        with self.assertRaisesRegex(ValueError, "retain use"): correct(d, "TEST-F0", use="setup")
        self.assertEqual(len(d["cases"]), 2)  # add_case appended then validate refused; caller must not save
        d = one_family(1); d["cases"][0]["use"] = "setup"; correct(d, "TEST-F0", use="setup")
        with self.assertRaises(ValueError): cb.choose(d, WATER, "s", "discovery")

    def test_choose_does_not_mutate(self):
        d = one_family(2); correct(d, "TEST-F0"); before = copy.deepcopy(d)
        cb.choose(d, WATER, "s", "discovery"); self.assertEqual(d, before)


if __name__ == "__main__":
    unittest.main(verbosity=2)
