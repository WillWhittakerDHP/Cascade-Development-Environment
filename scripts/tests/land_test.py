#!/usr/bin/env python3
"""scripts/land.py on repositories made here: `git` is real, GitHub's answers are stand-ins."""
import importlib.util
import json
import pathlib
import subprocess
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("land", HERE.parent / "land.py")
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)
ID = ["-c", "user.name=t", "-c", "user.email=t@example.com"]


class Landing(unittest.TestCase):
    def setUp(self):
        self.dir = tempfile.TemporaryDirectory()
        self.addCleanup(self.dir.cleanup)
        top = pathlib.Path(self.dir.name)
        self.remote, self.repo = top / "o" / "r.git", top / "work"
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", self.remote], check=True)
        subprocess.run(["git", "clone", "-q", self.remote, self.repo], check=True, capture_output=True)
        for k, v in (("user.name", "t"), ("user.email", "t@example.com")):
            self.git("config", k, v)
        self.write("a", "1\n2\n3\n4\n5\n")
        self.git("push", "-q", "origin", "HEAD:main")
        was = L.REPO, L.EVERY, L.api
        L.REPO, L.EVERY, L.api = self.repo, 0, self.api
        self.addCleanup(lambda: (setattr(L, "REPO", was[0]), setattr(L, "EVERY", was[1]), setattr(L, "api", was[2])))
        self.failing, self.before_finish, self.runs = None, None, []

    def git(self, *a, at=None):
        return subprocess.run(["git", *a], cwd=at or self.repo, check=True, capture_output=True, text=True).stdout.strip()

    def write(self, name, text, message=None):
        (self.repo / name).write_text(text)
        self.git("add", name)
        self.git("commit", "-qm", message or f"write {name}")

    def api(self, path):
        """GitHub, with checks.yml: a branch that is there and has no run gets one, and its last job acts."""
        if path.endswith("/jobs?per_page=100"):
            run = next(r for r in self.runs if f"/{r['id']}/" in path)
            return {"jobs": [{"name": n, "conclusion": c, "html_url": "u"} for n, c in run["jobs"]]}
        sha = path.split("head_sha=")[1].split("&")[0]
        for branch in self.heads():
            if branch.startswith(("land/", "check/")) and self.git("rev-parse", branch, at=self.remote) == sha:
                self.runs.insert(0, self.checks(branch, sha))
        return {"workflow_runs": [r for r in self.runs if r["head_sha"] == sha]}

    def checks(self, branch, sha):
        run = {"id": len(self.runs) + 1, "path": L.WORKFLOW, "head_branch": branch, "head_sha": sha, "status": "completed", "html_url": "u", "jobs": []}
        if self.failing == "startup_failure":
            return {**run, "conclusion": "startup_failure"}
        jobs = [("memory / memory", "failure" if self.failing else "success"), ("oauth", "skipped")]
        if self.before_finish:
            self.before_finish, act = None, self.before_finish
            act()
        if branch.startswith("land/") and not self.failing:
            forward = subprocess.run(["git", "merge-base", "--is-ancestor", "main", sha], cwd=self.remote).returncode == 0
            if forward:
                self.git("update-ref", "refs/heads/main", sha, at=self.remote)
            jobs.append((L.FINISH, "success" if forward else "failure"))
        self.git("update-ref", "-d", f"refs/heads/{branch}", at=self.remote)
        bad = any(c == "failure" for _, c in jobs)
        return {**run, "jobs": jobs, "conclusion": "failure" if bad else "success"}

    def heads(self):
        return self.git("for-each-ref", "--format=%(refname:short)", "refs/heads", at=self.remote).split()

    def main(self):
        return self.git("log", "--format=%s", "main", at=self.remote).split("\n")

    def test_several_commits_become_one_and_the_branch_goes(self):
        self.write("b", "x"), self.write("b", "y")
        with self.assertRaisesRegex(L.Stop, "2 commits become one"):
            L.land(None, False)
        self.assertEqual(L.land("One change\n\nwhy", False), 0)
        self.assertEqual((self.main(), self.heads()), (["One change", "write a"], ["main"]))
        self.assertEqual(self.git("show", "main:b", at=self.remote), "y")
        self.assertEqual(L.land("One change", False), 0)       # main holds it: nothing is pushed or checked
        self.assertEqual(len(self.runs), 1)

    def test_a_failed_check_or_check_only_leaves_main_and_a_second_run_is_a_new_one(self):
        self.write("b", "x")
        self.failing = "failure"
        self.assertEqual(L.land(None, False), 1)
        self.assertEqual(L.land(None, True), 1)
        self.failing = None
        self.assertEqual(L.land(None, True), 0)
        self.assertEqual((self.main(), self.heads()), (["write a"], ["main"]))
        self.assertEqual(L.land(None, False), 0)               # the same commit: the failed run before it does not count
        self.assertEqual(self.main(), ["write b", "write a"])

    def test_checks_that_cannot_start_are_reported(self):
        self.write("b", "x")
        self.failing = "startup_failure"
        self.assertEqual(L.land(None, False), 1)

    def test_main_moves_meanwhile_and_the_change_is_checked_again(self):
        self.write("b", "x")

        def move():
            other = pathlib.Path(self.dir.name) / "other"
            subprocess.run(["git", "clone", "-q", self.remote, other], check=True, capture_output=True)
            (other / "c").write_text("z")
            self.git("add", "c", at=other)
            self.git(*ID, "commit", "-qm", "other", at=other)
            self.git("push", "-q", "origin", "HEAD:main", at=other)
        self.before_finish = move
        self.assertEqual(L.land(None, False), 0)
        self.assertEqual((self.main(), self.heads(), len(self.runs)), (["write b", "other", "write a"], ["main"], 2))

    def test_an_interrupted_run_is_taken_up(self):
        self.write("b", "x")
        commit = L.one_commit(self.git("rev-parse", "main", at=self.remote), self.git("rev-parse", "HEAD"), "write b\n")
        self.git("push", "-q", "origin", f"{commit}:refs/heads/{L.branch_for(commit, 'write b', False)}")
        self.assertEqual(L.land(None, False), 0)
        self.assertEqual((self.git("rev-parse", "main", at=self.remote), len(self.runs)), (commit, 1))

    def test_a_conflict_or_uncommitted_work_stops_before_any_push(self):
        self.write("a", "1\n2\nmine\n4\n5\n")
        mine = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "--detach", "HEAD~1")
        self.write("a", "1\n2\ntheirs\n4\n5\n")
        self.git("push", "-q", "origin", "HEAD:main")
        self.git("switch", "-q", "--detach", mine)
        with self.assertRaisesRegex(L.Stop, "conflicts with main.*\n  a"):
            L.land("m", False)
        (self.repo / "a").write_text("loose")
        with self.assertRaisesRegex(L.Stop, "commit your changes"):
            L.land("m", False)
        self.assertEqual((self.heads(), self.runs), (["main"], []))


class Planning(unittest.TestCase):
    TABLE = {"memory": ["CascadeMemory/**", "VERSIONS.json"], "oauth": ["x/oauth.py"]}

    def test_patterns(self):
        for paths, want in ((["CascadeMemory/A.lean"], ["memory"]), (["CascadeMemoryX"], []), (["x/oauth.py"], ["oauth"]),
                            ([".github/workflows/oauth.yml"], ["oauth"]), (["README.md"], []), (["VERSIONS.json", "x/oauth.py"], ["memory", "oauth"])):
            self.assertEqual(L.touches(paths, self.TABLE), want, paths)

    def test_every_planned_workflow_is_called_and_awaited_and_its_paths_exist(self):
        root = HERE.parent.parent
        table = json.loads((root / "ci/checks.json").read_text())["workflows"]
        checks = (root / ".github/workflows/checks.yml").read_text()
        awaited = checks.split("needs: [plan, repository, ")[1].split("]")[0].split(", ")
        self.assertEqual(awaited, list(table))
        for w, patterns in table.items():
            self.assertIn(f"uses: ./.github/workflows/{w}.yml", checks)
            self.assertIn("workflow_call:", (root / f".github/workflows/{w}.yml").read_text())
            # GitHub starts nothing when a called workflow asks for more than its caller grants
            if "checks: write" in (root / f".github/workflows/{w}.yml").read_text():
                self.assertIn("checks: write", checks.split(f"\n  {w}:\n")[1].split("uses:")[0])
            for p in patterns:
                self.assertTrue((root / p.removesuffix("/**")).exists(), p)


if __name__ == "__main__":
    unittest.main()
