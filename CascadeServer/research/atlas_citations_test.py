"""Exercise the edition citation cache with a real, changing research-memory Git checkout."""
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import yaml
import cascade_research_service as service


class EditionCitations(unittest.TestCase):
    def test_public_membership_history_and_complete_lists(self):
        with tempfile.TemporaryDirectory() as home:
            root = Path(home)
            repo = root / "repo"
            editions = root / "atlas/editions"
            editions.mkdir(parents=True)
            records = repo / "research/records"
            records.mkdir(parents=True)

            def git(*args):
                return subprocess.check_output(["git", "-C", str(repo), "-c", "user.name=Test",
                                                "-c", "user.email=test@example.invalid", *args], text=True).strip()

            def record(name, **fields):
                (records / (name + ".md")).write_text("---\n" + yaml.safe_dump(fields) + "---\ntext\n")

            def save_edition():
                git("add", ".")
                git("commit", "-qm", "edition")
                commit = git("rev-parse", "HEAD")
                (editions / (commit + ".json")).write_text(json.dumps({"cards": [{"id": "public"}, {"id": "empty"}]}))
                return commit

            git("init", "-q")
            exp = "exp:" + "3" * 40
            record("public", lean=[{"decl": "T.n" + str(i)} for i in range(62)] + [{"decl": "T.both"}],
                   indexed_lean=[{"decl": "T.both", "source": exp}, {"decl": "T.only", "build": exp}])
            record("private", lean=[{"decl": "NeverExported"}])
            record("empty", kind="question")
            old = save_edition()
            record("public", lean=[{"decl": "New.name"}])
            new = save_edition()
            with patch.object(service, "ATLAS_DIR", editions), patch.object(service, "REPO", repo):
                raw = service.atlas_citations({"at": old})
                data = json.loads(raw)
                self.assertEqual(data["commit"], old)
                self.assertEqual(set(data["cards"]), {"public", "empty"})
                self.assertEqual(data["cards"]["empty"], {})
                self.assertEqual(len(data["cards"]["public"]), 64)
                self.assertEqual(data["cards"]["public"]["T.both"], 3)
                self.assertEqual(data["cards"]["public"]["T.only"], 2)
                self.assertEqual(json.loads(service.atlas_citations({"at": new}))["cards"]["public"], {"New.name": 1})
                with patch.object(service, "load_at", side_effect=AssertionError("cache miss")):
                    self.assertEqual(service.atlas_citations({"at": old}), raw)
                with self.assertRaises(service.Missing):
                    service.atlas_citations({"at": "0" * 40})
                with self.assertRaises(service.Bad):
                    service.atlas_citations({"at": "HEAD"})


if __name__ == "__main__":
    unittest.main()
