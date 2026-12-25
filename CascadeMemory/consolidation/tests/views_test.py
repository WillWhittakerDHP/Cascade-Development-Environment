#!/usr/bin/env python3
"""views.py on a small set of facts: what is shown, what is left out and said so, and that nothing is edited by hand.

    python3 CascadeMemory/consolidation/tests/views_test.py
"""
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import views  # noqa: E402


def row(name, kind="theorem", refs=(), proof=(), **kw):
    area = name.split(".")[1]
    return {"name": name, "kind": kind, "module": f"CascadeMemory.{area}.Basic", "file": f"CascadeMemory/{area}/Basic.lean",
            "line": kw.pop("line", 1), "tier": kw.pop("tier", "research"), "refs": {"statement": list(refs), "proof": list(proof)},
            "size": [3, 9], "established": "proved" if kind == "theorem" else "-", "sig": f"{name} : Stated", **kw}


ROWS = [row("Cascade.Pan.Pot", "structure", doc="What holds: the soup.  More words.", parts=["w : Nat"]),
        row("Cascade.Pan.full", "definition", ["Cascade.Pan.Pot"], value="3 < p.w", tier="foundation"),
        row("Cascade.Pan.holds", refs=["Cascade.Pan.full"], proof=["Cascade.Pan.step"]),
        row("Cascade.Pan.step", refs=["Cascade.Pan.full"]),
        row("Cascade.Pan.not_all_full", refs=["Cascade.Pan.full"], roles=["limit"]),
        row("Cascade.Pan.asked", "wanted", ["Cascade.Pan.full"]),
        row("Cascade.Pan.given_asked", refs=["Cascade.Pan.full"], assumes=["Cascade.Pan.asked"]),
        row("Cascade.Stove.heats", refs=["Cascade.Pan.Pot"], proof=["Cascade.Pan.holds"]),
        row("Cascade.Controls.broken")]
W = {"Cascade.Pan.asked": {"state": "open", "statement": "∀ p,\n  full p", "settled_by": [], "assumes": ["Cascade.Pan.given_asked"]}}


class Views(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.d = pathlib.Path(self.tmp.name)
        self.facts = self.d / "facts"
        self.facts.mkdir()
        (self.facts / "facts.jsonl").write_text("".join(json.dumps(r) + "\n" for r in ROWS))
        (self.facts / "wanted.json").write_text(json.dumps(W))
        (self.facts / "FACTS.json").write_text("{}")
        self.cfg = json.loads(views.SETTINGS.read_text())
        self.c = views.Corpus(self.facts, self.cfg)

    def test_landscape(self):
        t = views.landscape(self.c)
        self.assertEqual(sorted(t), ["Pan", "Stove"])
        self.assertEqual(t["Pan"], "**Pan** (1 open): Basic")
        self.assertIn("Controls (1)", views.landscape_md(self.c, t))
        full = views.landscape_extended(self.c)
        for want in ("2 definitions", "4 theorems", "1 conditional", "1 limit", "1 open", "1 adopted", "What holds: the soup",
                     "used by Stove 2", "rests on Pan 2"):
            self.assertIn(want, full)

    def test_parts_are_the_second_level_largest_first_and_adopted_areas_share_a_line(self):
        for n, m in (("holds", "Pan.JointReturns.A"), ("step", "Pan.JointReturns.B"), ("given_asked", "Pan")):
            self.c.rows["Cascade.Pan." + n]["module"] = "CascadeMemory." + m
        self.c.rows["Cascade.Stove.heats"]["tier"] = "foundation"
        t = views.landscape(self.c)
        self.assertEqual(t["Pan"], "**Pan** (1 open): Basic, Joint Returns")
        page = views.landscape_md(self.c, t)
        self.assertIn("- Adopted foundation only: Stove\n", page)
        self.assertNotIn("**Stove**", page)

    def test_atlas(self):
        a = views.atlas(self.c)
        ids = [x["id"] for x in a["cards"]]
        self.assertEqual(ids, ["CascadeMemory.Pan.Basic", "CascadeMemory.Stove.Basic"])
        self.assertEqual(a["arcs"], [[1, 0, "rests on", {"references": 2}]])
        self.assertEqual([h["label"] for h in a["neighbourhoods"]], ["Pan", "Stove"])
        self.assertEqual(a["cards"][0]["s"], "open")
        p, q = a["neighbourhoods"]
        self.assertGreater(((p["x"] - q["x"]) ** 2 + (p["y"] - q["y"]) ** 2) ** 0.5, p["r"] + q["r"])

    def test_development(self):
        t = views.development(self.c, "Pan")
        self.assertIn("Cascade.Pan.full : Stated :=\n  3 < p.w", t)
        self.assertIn("-- used in Stove", t)
        self.assertIn("assumes Pan.asked (open)", t)
        self.assertIn("`Pan.asked` (open): ∀ p, full p", t)
        self.assertIn("- full (1): step", t)                             # a lemma something here uses: by name only
        self.assertIn("Cascade.Pan.not_all_full : Stated", t.split("## Limits")[1].split("##")[0])

    def test_what_a_budget_leaves_out_is_named(self):
        t = views.development(self.c, "Pan", budget=300)
        self.assertLess(len(t), 1100)
        for n in ("Pot", "full", "not_all_full", "holds"):
            self.assertIn(n, t)
        self.assertIn('detail="full"', t)

    def test_a_group(self):
        t = views.development(self.c, "Pan", group="Cascade.Pan.full")
        self.assertIn("Cascade.Pan.step : Stated", t)
        self.assertIsNone(views.development(self.c, "Pan", group="Cascade.Pan.nothing"))

    def test_exactly_when(self):
        """A characterization nothing uses is named beside its construction, within a budget too; examples are not."""
        for name, sig in (("Cascade.Pan.full_iff", "full p ↔ 3 < p.w"), ("Cascade.Pan.Examples.full_iff", "full e ↔ True")):
            self.c.rows[name] = row(name, refs=["Cascade.Pan.full"], roles=["characterization"], sig=f"{name} : {sig}")
            self.c.dev["Pan"].append(name)
            self.c.home[name] = "Pan"
        for budget in (None, 25600):
            t = views.development(self.c, "Pan", budget)
            self.assertEqual(t.split("## Exactly when")[1].split("##")[0].strip().splitlines()[-1], "- full: full_iff")
        self.assertNotIn("## Exactly when", views.development(self.c, "Stove"))

    def test_a_group_names_what_else_is_stated_with_it(self):
        t = views.development(self.c, "Pan", group="Cascade.Pan.Pot")
        self.assertIn("Also stated with it (1): Stove.heats.", t)

    def test_the_same_twice_and_a_hand_edit_is_refused(self):
        a, b = self.d / "a", self.d / "b"
        views.build(self.facts, a, log=lambda m: None)
        views.build(self.facts, b, log=lambda m: None)
        names = sorted(p.relative_to(a) for p in a.rglob("*") if p.is_file())
        self.assertTrue(all((a / n).read_bytes() == (b / n).read_bytes() for n in names))
        self.assertEqual(views.check(a, self.facts), [])
        (a / "landscape.md").write_text("mine\n")
        (a / "extra.md").write_text("x")
        (a / "open.md").unlink()
        self.assertEqual(len(views.check(a, self.facts)), 3)


if __name__ == "__main__":
    unittest.main(verbosity=1)
