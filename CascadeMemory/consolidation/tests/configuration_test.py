#!/usr/bin/env python3
"""configuration.py on made-up settings: what a stale path and an expired exception do, and what they must not do.

    python3 CascadeMemory/consolidation/tests/configuration_test.py
"""
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import configuration  # noqa: E402


def build(tmp, historical=("CascadeMemory/Inherited",), maintained=("CascadeMemory/Inherited",),
          tree_root="CascadeMemory", default_in_tool=None, populate=True):
    """A scratch repository whose configuration names what the arguments say, with the named material present."""
    repo = pathlib.Path(tmp) / "repo"
    (repo / "CascadeMemory/consolidation").mkdir(parents=True)
    (repo / "CascadeMemory/consolidation/integrity.json").write_text(json.dumps({
        "maintained_dirs": list(maintained), "historical_dirs": list(historical),
        "labels": "ci/labels.json", "labels_tool": "tool.py",
        "foundation_plan": "plan.json", "negative_controls": "controls.json"}))
    (repo / "CascadeMemory/consolidation/settings.json").write_text(json.dumps({
        "tree_root": tree_root, "compiled": {}, "exclude": []}))
    for named in ("ci/labels.json", "tool.py", "plan.json", "controls.json"):
        (repo / named).parent.mkdir(parents=True, exist_ok=True)
        (repo / named).write_text("{}")
    (repo / tree_root).mkdir(parents=True, exist_ok=True)
    if populate:
        for entry in set(historical) | set(maintained):
            (repo / entry).mkdir(parents=True, exist_ok=True)
            (repo / entry / "Kept.lean").write_text("-- kept\n")
    if default_in_tool:
        (repo / "CascadeMemory/consolidation/tree.py").write_text(
            f'DEFAULTS = {{"tree_root": "{default_in_tool}"}}\n')
    return repo


class Configuration(unittest.TestCase):
    def test_a_configuration_naming_only_what_is_there_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(configuration.run(build(tmp))["refused"], [])

    def test_an_exception_whose_directory_is_gone_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = build(tmp, historical=("CascadeMemory/Inherited", "CascadeMemory/Departed"), populate=False)
            (repo / "CascadeMemory/Inherited").mkdir(parents=True)
            (repo / "CascadeMemory/Inherited/Kept.lean").write_text("-- kept\n")
            res = configuration.run(repo)
            self.assertIn("exceptions", res["refused"])
            self.assertIn("paths", res["refused"])
            self.assertTrue(any("Departed" in f for f in res["findings"]["exceptions"]))

    def test_an_exception_that_covers_nothing_any_more_is_refused(self):
        """The directory survives, empty. The exemption would otherwise silence the label check for nothing."""
        with tempfile.TemporaryDirectory() as tmp:
            repo = build(tmp)
            for p in (repo / "CascadeMemory/Inherited").rglob("*"):
                p.unlink()
            res = configuration.run(repo)
            self.assertIn("exceptions", res["refused"])
            self.assertTrue(any("expired" in f for f in res["findings"]["exceptions"]))

    def test_a_tools_own_stale_default_is_refused(self):
        """A default is what a tool uses when no settings file answers, which is when a stale one goes unnoticed."""
        with tempfile.TemporaryDirectory() as tmp:
            repo = build(tmp, default_in_tool="CascadeMemory/Successor")
            res = configuration.run(repo)
            self.assertIn("paths", res["refused"])
            self.assertTrue(any("Successor" in f for f in res["findings"]["paths"]))

    def test_a_tools_current_default_is_not_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(configuration.run(build(tmp, default_in_tool="CascadeMemory"))["refused"], [])

    def test_prose_in_a_tool_is_not_read_as_configuration(self):
        """Only dictionaries bound to a configuration name are read, so a path in a docstring is not a finding."""
        with tempfile.TemporaryDirectory() as tmp:
            repo = build(tmp)
            (repo / "CascadeMemory/consolidation/tree.py").write_text(
                '"""Once CascadeMemory/Successor held the corpus."""\nOTHER = "CascadeMemory/Gone"\n')
            self.assertEqual(configuration.run(repo)["refused"], [])

    def test_a_stale_exclude_is_reported_and_not_refused(self):
        """An exclude entry that matches nothing skips nothing: stale, not wrong."""
        with tempfile.TemporaryDirectory() as tmp:
            repo = build(tmp)
            settings = json.loads((repo / "CascadeMemory/consolidation/settings.json").read_text())
            settings["exclude"] = ["Gone"]
            (repo / "CascadeMemory/consolidation/settings.json").write_text(json.dumps(settings))
            res = configuration.run(repo)
            self.assertEqual(res["refused"], [])
            self.assertTrue(any("Gone" in f for f in res["findings"]["excludes"]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
