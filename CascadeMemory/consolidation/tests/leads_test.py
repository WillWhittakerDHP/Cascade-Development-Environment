#!/usr/bin/env python3
"""leads.py on a small made-up corpus: what becomes a lead, what doesn't, and when its key changes.

    python3 CascadeMemory/consolidation/tests/leads_test.py
"""
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import integrity  # noqa: E402
import leads  # noqa: E402

FILES = {"Pan": "import CascadeMemory.Stove\nimport CascadeMemory.Lid\nimport CascadeMemory.Salt\n-- see `Cascade.Pan.kettle`, `Cascade.Pan.pot` and `Pan.pot`\n",
         "Stove": "import CascadeMemory.Base\n", "Lid": "", "Salt": "notation \"salt\" => 1\n", "Base": ""}
IMPORTS = {"Pan": ["Stove", "Lid", "Salt"], "Stove": ["Base"]}
USES = {"Pan": ["Cascade.Base.b"], "Stove": ["Cascade.Base.b"]}


def path(area):
    return f"CascadeMemory/{area}.lean"


def fact(name, area, kind="theorem", refs=("x",), size=20):
    return {"name": name, "kind": kind, "file": path(area), "module": f"CascadeMemory.{area}", "tier": "research",
            "established": "proved" if kind == "theorem" else "-", "refs": {"statement": list(refs), "proof": []},
            "size": [size, 1], "digests": {"statement": name}}


FACTS = [fact("Cascade.Pan.pot", "Pan"), fact("Cascade.Pan.bound", "Pan", refs=()), fact("Cascade.Pan.tiny", "Pan", refs=(), size=3),
         fact("Cascade.Pan.lidOld", "Pan"), fact("Cascade.Pan.threshold", "Pan"), fact("Cascade.Stove.flame", "Stove", "structure"),
         fact("Stove.lost", "Stove"), fact("Cascade.Stove.inst«x»", "Stove", "structure")]


def family(names, status, digest="d1", areas=("Pan", "Stove")):
    return {"id": digest, "class": "definitional_copy", "digest": digest, "standing": {"status": status},
            "members": [{"name": n, "file": path(a), "users": 2} for n, a in zip(names, areas)]}


class Leads(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.d = d = pathlib.Path(tmp.name)
        for a, text in FILES.items():
            (d / path(a)).parent.mkdir(exist_ok=True)
            (d / path(a)).write_text(text)
        for n in ("index", "dump", "facts"):
            (d / n).mkdir()
        (d / "facts/facts.jsonl").write_text("".join(json.dumps(r) + "\n" for r in FACTS))
        units = {f"r:{a}": {"tier": "research", "state": "ok", "file": path(a), "module": f"CascadeMemory.{a}", "dump": f"{a}.jsonl",
                            "imports": [f"r:{i}" for i in IMPORTS.get(a, ())]} for a in FILES}
        units["r:Bad"] = {"tier": "research", "state": "failed", "file": path("Bad"), "first_error": {"text": "unknown id"}}
        (d / "dump/INDEX.json").write_text(json.dumps({"units": units}))
        for a in FILES:
            (d / f"dump/{a}.jsonl").write_text(json.dumps({"name": f"Cascade.{a}.b", "type": {"c": USES.get(a, [])}, "value": None}) + "\n")
        self.families({"a": family(["Cascade.Pan.pot", "Cascade.Stove.kettle"], "not consolidated")})

    def families(self, doc):
        (self.d / "index/families.000.json").write_text(json.dumps(doc))

    def build(self):
        labels = integrity.Labels(["CE-36"], [])
        with mock.patch.object(leads.tree, "REPO", self.d), mock.patch.object(leads.integrity, "load_labels", lambda *a, **k: (labels, {}, None)):
            doc = leads.build(self.d / "index", self.d / "facts", self.d / "dump")
        out = {}
        for r in doc["leads"]:
            out.setdefault(r["kind"], []).append(r)
        self.assertEqual(doc["counts"], {k: len(v) for k, v in out.items()})
        return out

    def test_what_is_a_lead(self):
        got = self.build()
        self.assertEqual({k: len(v) for k, v in got.items()},
                         {"family": 1, "names": 1, "not_compiled": 1, "import": 1, "only_mathlib": 1, "version": 1, "convention": 2, "dangling": 1})
        # Pan reaches Base only through Stove, and Salt declares syntax no term shows, so only Lid is left
        self.assertIn("CascadeMemory.Lid", got["import"][0]["text"])
        self.assertEqual(got["only_mathlib"][0]["names"], ["Cascade.Pan.bound"])
        self.assertEqual(got["version"][0]["names"], ["Cascade.Pan.lidOld"])     # not `threshold`
        self.assertEqual(sorted(r["names"][0] for r in got["convention"]), ["Cascade.Stove.flame", "Stove.lost"])
        self.assertIn(":4 writes Cascade.Pan.kettle, which nothing declares", got["dangling"][0]["text"])
        self.assertIn("unknown id", got["not_compiled"][0]["text"])

    def test_a_family_inside_the_foundation_is_no_lead(self):
        for status, want in (("foundation", set()), ("not consolidated", {"family", "names"})):
            self.families({"a": family(["Cascade.Pan.pot", "Cascade.Stove.kettle"], status)})
            self.assertEqual(set(self.build()) & {"family", "names"}, want, status)

    def test_the_key_follows_what_it_rests_on(self):
        a = self.build()["family"][0]["key"]
        self.assertEqual(a, self.build()["family"][0]["key"])
        self.families({"a": family(["Cascade.Pan.pot", "Cascade.Stove.kettle"], "not consolidated", "d2")})
        self.assertNotEqual(a, self.build()["family"][0]["key"])


if __name__ == "__main__":
    unittest.main()
