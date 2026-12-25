"""population.py without Lean: which units enter the current population, which are left out and why, and how the
units are grouped so that no import-all module meets one name declared in two files. The Lean stages (compiling the
import-all modules and tracing them) run where Lean is (README, Population and search interface)."""
import json
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import population as P  # noqa: E402


def unit(uid, module, names, imports=(), dump=True, **extra):
    u = {"id": uid, "module": module, "file": extra.pop("file", f"T/{module}.lean"), "imports": list(imports),
         "state": "ok" if dump else extra.pop("state", "failed"), **extra}
    if dump:
        u["dump"] = f"{uid.replace(':', '/')}.jsonl"
    return u, names


class Population(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dump = pathlib.Path(self.tmp.name)
        specs = [
            unit("foundation:F", "F", ["F.x", "F.f.eq_1"]),
            unit("research:A", "A", ["A.a", "Dup.d", "Dup.d.match_1", "F.f.eq_1"], ["foundation:F"]),
            unit("maintained:B", "B", ["Dup.d", "Dup.d.match_1"], ["foundation:F"]),    # a copy of A's Dup.d
            unit("research:C", "C", ["C.c"], ["research:A"]),
            unit("research:D", "D", ["D.d", "F.f.eq_1"], ["foundation:F"]),             # realized eq_1 again: fine
            unit("research:E", "E", [], dump=False, state="failed", first_error="unknown identifier"),
            unit("research:G", "G", [], dump=False, state="blocked", blocked_by=["T/E.lean"]),
            unit("research:N", "N", [], dump=False, state="failed", file="T/COMMISSIONS/X/probe_INVERTED.lean"),
        ]
        self.index = {"units": {}}
        for u, names in specs:
            self.index["units"][u["id"]] = u
            if u.get("dump"):
                path = self.dump / u["dump"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("".join(json.dumps({"name": n}) + "\n" for n in names))
        P.controls = lambda: {"COMMISSIONS/X/probe_INVERTED.lean": "negative control"}

    def tearDown(self):
        self.tmp.cleanup()

    def test_coverage(self):
        units, left = P.coverage(self.index)
        self.assertEqual(sorted(u["id"] for u in units),
                         ["foundation:F", "maintained:B", "research:A", "research:C", "research:D"])
        why = {r["unit"]: r for r in left}
        self.assertEqual(why["research:E"]["why"], "failed")
        self.assertEqual(why["research:E"]["first_error"], "unknown identifier")
        self.assertEqual(why["research:G"]["blocked_by"], ["T/E.lean"])
        self.assertEqual(why["research:N"]["why"], "negative control")
        units, _ = P.coverage(self.index, foundation=False)
        self.assertNotIn("foundation:F", [u["id"] for u in units])

    def test_groups_keep_copies_apart(self):
        units, _ = P.coverage(self.index)
        groups = [sorted(u["id"] for u in g) for g in P.groups_of(units, self.index, self.dump)]
        where = {uid: k for k, g in enumerate(groups) for uid in g}
        self.assertNotEqual(where["research:A"], where["maintained:B"], "two files declaring Dup.d never meet")
        self.assertEqual(where["research:D"], where["foundation:F"], "a realized equation lemma (F.f.eq_1, in F too) is no collision")
        self.assertEqual(len(groups), 2)
        # C imports A, so it cannot join B's group
        self.assertEqual(where["research:C"], where["research:A"])

    def test_unit_names_drop_realized_equations(self):
        u = self.index["units"]["research:A"]
        self.assertEqual(P.unit_names(u, self.dump), {"A.a", "Dup.d", "Dup.d.match_1"})


if __name__ == "__main__":
    unittest.main()
