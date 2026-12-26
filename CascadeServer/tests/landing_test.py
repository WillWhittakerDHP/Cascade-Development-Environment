#!/usr/bin/env python3
"""cascade-land and cascade-github on repositories made here. Git is real, over a local remote; GitHub's API is a stand-in that
keeps GitHub's own rule: a branch moves without force only to a descendant, and `main` only to a commit the App has checked.

    landing_test.py [--sandbox]     --sandbox also runs steps in bubblewrap (needs root and the cascade-check user)
"""
import ipaddress, http.server, importlib.machinery, importlib.util, json, os, pathlib, re, subprocess, sys, tempfile, threading, time, unittest, unittest.mock

HERE = pathlib.Path(__file__).resolve().parent
SERVER = HERE.parent
REPO = SERVER.parent
APP_ID, OWNER_ID, REPO_ID = 77, 141931024, 4242


def load(name, path):
    loader = importlib.machinery.SourceFileLoader(name, str(path))
    m = importlib.util.module_from_spec(importlib.util.spec_from_loader(name, loader))
    loader.exec_module(m)
    return m


class GitHub(http.server.BaseHTTPRequestHandler):
    """What cascade-land asks of GitHub. `w` is the test's world."""
    w = None

    def log_message(self, *a):
        pass

    def answer(self, code, body=None):
        raw = json.dumps(body or {}).encode()
        self.send_response(code); self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def do(self):
        w, n = self.w, int(self.headers.get("Content-Length") or 0)
        body = json.loads(self.rfile.read(n) or b"{}")
        path, auth = self.path.split("?")[0], self.headers.get("Authorization", "")
        w.calls.append((self.command, path))
        hook = w.hooks.pop((self.command, path.rsplit("/", 1)[-1]), None)
        if hook and (reply := hook(self)):
            return self.answer(*reply)
        if path.startswith("/app-manifests/"):
            return self.answer(201, w.new_app)
        if path == "/app":
            return self.answer(200, {"permissions": w.app_permissions})
        if path == f"/repos/{w.slug}/installation":
            return self.answer(200, {"id": 9, "permissions": w.app_permissions}) if w.installed else self.answer(404, {"message": "Not Found"})
        if path == "/app/installations/9/access_tokens":
            asked = body["permissions"]
            if body["repository_ids"] != [REPO_ID] or any(w.app_permissions.get(k) not in (v, "write") for k, v in asked.items()):
                return self.answer(422, {"message": "The permissions requested are not granted to this installation."})
            t = f"ghs_{len(w.tokens)}"
            w.tokens[t] = asked
            return self.answer(201, {"token": t, "permissions": asked})
        scope = w.tokens.get(auth.removeprefix("Bearer "))
        if scope is None or w.expired:
            return self.answer(401, {"message": "Bad credentials"})
        if path == f"/repos/{w.slug}":
            return self.answer(200, {"id": w.number, "default_branch": "main"})
        if self.command == "GET" and (m := re.fullmatch(rf"/repos/{w.slug}/git/ref/heads/(.+)", path)):
            sha = w.at(m[1])
            return self.answer(200, {"object": {"sha": sha}}) if sha else self.answer(404, {"message": "Not Found"})
        if path.startswith((f"/repos/{w.slug}/rulesets", f"/repos/{w.slug}/actions/permissions")):
            if scope.get("administration") != "write":
                return self.answer(403, {"message": "Resource not accessible by integration"})
            if path.endswith("/actions/permissions"):
                w.actions = body["enabled"] if self.command == "PUT" else w.actions
                return self.answer(200, {"enabled": w.actions})
            if path.endswith("/rulesets"):
                return self.answer(200, [{"id": k} for k in w.rulesets])
            r = w.rulesets[int(path.rsplit("/", 1)[-1])]
            if self.command == "PUT":
                r.update(body)
            return self.answer(200, r)
        if m := re.fullmatch(rf"/repos/{w.slug}/issues(?:/(\d+)(/comments)?)?", path):
            if scope != {"issues": "write"}:
                return self.answer(403, {"message": "Resource not accessible by integration"})
            if self.command == "GET":
                q = dict(x.split("=") for x in self.path.partition("?")[2].split("&"))
                return self.answer(200, [i for i in w.issues if q["state"] in ("all", i["state"]) and q["labels"] in i["labels"]] if q.get("page", "1") == "1" else [])
            if m[2]:
                w.comments.append((int(m[1]), body["body"])); return self.answer(201)
            if m[1]:
                w.issues[int(m[1]) - 1].update(body); return self.answer(200)
            w.issues.append({**body, "number": len(w.issues) + 1, "state": "open"})
            return self.answer(201, w.issues[-1])
        if path == f"/repos/{w.slug}/check-runs":
            if scope.get("checks") != "write":
                return self.answer(403, {"message": "Resource not accessible by integration"})
            w.checked[body["head_sha"]] = (body["name"], body["conclusion"])
            return self.answer(201)
        if m := re.fullmatch(rf"/repos/{w.slug}/git/refs/heads/(.+)", path):
            if scope.get("contents") != "write":
                return self.answer(403, {"message": "Resource not accessible by integration"})
            if self.command == "DELETE":
                w.git("update-ref", "-d", f"refs/heads/{m[1]}", at=w.remote)
                return self.answer(204)
            new, old = body["sha"], w.at(m[1])
            if w.checked.get(new) != ("checks", "success"):
                return self.answer(422, {"message": "Required status check \"checks\" is expected."})
            if body.get("force") or subprocess.run(["git", "merge-base", "--is-ancestor", old, new], cwd=w.remote).returncode:
                return self.answer(422, {"message": "Update is not a fast forward"})
            w.git("update-ref", f"refs/heads/{m[1]}", new, old, at=w.remote)
            return self.answer(200)
        self.answer(404, {"message": f"no {path}"})

    do_GET = do_POST = do_PUT = do_PATCH = do_DELETE = do


class World(unittest.TestCase):
    sandbox, handler = "none", GitHub

    def setUp(self):
        d = tempfile.TemporaryDirectory(prefix="landing-", dir="/var/tmp"); self.addCleanup(d.cleanup)
        self.top = pathlib.Path(d.name); self.top.chmod(0o711)
        self.slug, self.number = "o/r", REPO_ID
        self.remote, self.repo = self.top / "remote/o/r", self.top / "work"
        self.git("init", "-q", "--bare", "-b", "main", str(self.remote), at=self.top)
        self.git("clone", "-q", str(self.remote), str(self.repo), at=self.top)
        self.commit("a", "1\n2\n3\n"); self.commit("ci/checks.json", json.dumps({"workflows": {"extra": ["x/**"]}}))
        self.git("push", "-q", "origin", "HEAD:main")
        self.calls, self.tokens, self.checked, self.hooks = [], {}, {}, {}
        self.installed, self.expired = True, False
        self.app_permissions = {"contents": "write", "checks": "write", "metadata": "read"}
        srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), type("G", (self.handler,), {"w": self}))
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close); self.addCleanup(srv.shutdown)
        src = self.top / "src"
        (src / "CascadeServer/config").mkdir(parents=True); (src / "ci").mkdir()
        (src / "ci/checks.json").write_text((self.repo / "ci/checks.json").read_text())
        self.policy = {"owner": {"login": "o", "id": OWNER_ID}, "repositories": {"r": {"slug": self.slug, "id": REPO_ID, "main": "main",
                       "selection": "ci/checks.json", "always": ["base"], "history": True, "leave_out": []}},
                       "checks": {"r": {"base": {"minutes": 1, "steps": [{"mode": "plain", "run": "test ! -e broken"}]},
                                        "extra": {"minutes": 1, "steps": [{"mode": "plain", "run": "test -e x/ok"}]}}}}
        self.policy["app"] = {"permissions": {"contents": "write"}, "events": []}
        self.policy_file = src / "CascadeServer/config/landing.json"; self.write_policy()
        env = {"CASCADE_LAND_TEST": "1", "CASCADE_GITHUB_TEST": "1", "CASCADE_LAND_SRC": str(src), "CASCADE_LAND_STATE": str(self.top / "state"), "CASCADE_LAND_LEAN": str(self.top / "lean"),
               "CASCADE_LAND_REMOTE": str(self.top / "remote") + "/", "CASCADE_LAND_SANDBOX": self.sandbox, "CASCADE_LANDING_POLICY": str(self.policy_file),
               "CASCADE_GITHUB_API": f"http://127.0.0.1:{srv.server_port}", "CASCADE_GITHUB_HOME": str(self.top / "app"),
               "CASCADE_GITHUB_LOGIN": str(self.top / "login.json")}
        if self.sandbox == "none":
            env["CASCADE_LAND_USER"] = __import__("pwd").getpwuid(os.getuid()).pw_name
        was = dict(os.environ); os.environ.update(env)
        self.addCleanup(lambda: (os.environ.clear(), os.environ.update(was)))
        self.L = load("cascade_land", SERVER / "sbin/cascade-land"); self.H = self.L.hub
        if self.sandbox == "none":                       # the step runs where it stands: these scenarios are about git and GitHub
            self.L.boxed = lambda step, box, base, uid: ["bash", "-c", f"cd {box}/work && {step['run']}"]
        home = self.top / "app"; home.mkdir(mode=0o700)
        (home / "app.json").write_text(json.dumps({"id": APP_ID, "slug": "cascade-ops-test"}))
        subprocess.run(["openssl", "genrsa", "-out", str(home / "key.pem"), "2048"], check=True, capture_output=True)
        self.n = 0

    def write_policy(self):
        self.policy_file.write_text(json.dumps(self.policy))

    def git(self, *a, at=None):
        return subprocess.run(["git", "-c", "user.name=Ann", "-c", "user.email=ann@example.com", *a], cwd=at or self.repo, check=True,
                              capture_output=True, text=True).stdout.strip()

    def at(self, ref):
        r = subprocess.run(["git", "rev-parse", "-q", "--verify", f"refs/heads/{ref}"], cwd=self.remote, capture_output=True, text=True)
        return r.stdout.strip() or None

    def commit(self, name, text, message=None):
        p = self.repo / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(text)
        self.git("add", "-A"); self.git("commit", "-qm", message or f"write {name}")
        return self.git("rev-parse", "HEAD")

    def change(self, name="b", text="new\n", branch="topic", message=None):
        """A pushed branch that holds one change of main: (its commit, main)."""
        self.git("fetch", "-q", "origin"); self.git("checkout", "-q", "-B", branch, "origin/main")
        c = self.commit(name, text, message); self.git("push", "-qf", "origin", f"HEAD:{branch}")
        return c, self.at("main")

    def land(self, source, base, mode="land", message="", name="r"):
        self.n += 1
        return self.L.main_run(f"land-20260101T000000Z-{self.n:06x}", name, source, base, mode, message)

    def advance(self, name="other", text="x\n"):
        """Someone else lands."""
        t = self.top / f"o{time.monotonic_ns()}"; self.git("clone", "-q", str(self.remote), str(t), at=self.top)
        (t / name).write_text(text); self.git("add", "-A", at=t); self.git("commit", "-qm", "theirs", at=t); self.git("push", "-q", "origin", "HEAD:main", at=t)


class Landing(World):
    def test_lands_exactly_the_checked_commit(self):
        c, main = self.change(message="Add b\n\nWhy it is needed")
        r = self.land(c, main)
        self.assertEqual((r["state"], r["checks"]), ("landed", {"base": "passed"}))
        self.assertEqual(self.at("main"), r["landed"]); self.assertEqual(r["landed"], r["commit"])
        self.assertEqual(self.git("rev-parse", f"{r['landed']}^", at=self.remote), main)
        self.assertEqual(self.git("rev-parse", f"{r['landed']}^{{tree}}", at=self.remote), self.git("rev-parse", f"{c}^{{tree}}"))
        self.assertEqual(self.git("log", "-1", "--format=%an|%cn|%s", r["landed"], at=self.remote), "Ann|Cascade Ops|Add b [skip ci]")
        self.assertEqual([b for b in self.git("branch", "--format=%(refname:short)", at=self.remote).split() if b.startswith("landing/")], [])

    def test_check_only_touches_nothing_and_a_landing_uses_its_evidence(self):
        c, main = self.change()
        r = self.land(c, main, "check")
        self.assertEqual((r["state"], self.at("main")), ("checked", main)); self.assertFalse(self.checked)
        r = self.land(c, main)
        self.assertEqual(r["state"], "landed"); self.assertIn("checked at", r["evidence"])

    def test_evidence_is_for_one_commit_one_runner_one_day(self):
        c, main = self.change(); self.land(c, main, "check")
        e = next((self.top / "state/evidence").iterdir()); d = json.loads(e.read_text())
        e.write_text(json.dumps({**d, "passed_at": time.time() - 25 * 3600}))
        self.assertNotIn("evidence", self.land(c, main, "check"))
        self.policy["checks"]["r"]["base"]["steps"][0]["run"] = "false"; self.write_policy()
        r = self.land(c, main)
        self.assertEqual((r["state"], self.at("main")), ("refused", main))

    def test_a_failed_check_lands_nothing_and_says_nothing_to_github(self):
        c, main = self.change("broken")
        r = self.land(c, main)
        self.assertEqual((r["state"], r["checks"], self.at("main")), ("refused", {"base": "failed"}, main))
        self.assertFalse(self.checked); self.assertNotIn(("PATCH", "/repos/o/r/git/refs/heads/main"), self.calls)

    def test_a_check_that_cannot_run_has_not_passed(self):
        self.L.examine = lambda *a: 1 / 0
        c, main = self.change(); r = self.land(c, main)
        self.assertEqual((r["state"], self.at("main")), ("refused", main)); self.assertIn("could not run", r["failures"]["base"]["tail"][0])

    def test_checks_side_by_side_record_their_progress(self):
        run, replace, failed = self.L.Run("land-x"), os.replace, []

        def slow(a, b):
            time.sleep(0.002); replace(a, b)

        def one(i):
            try:
                for _ in range(20):
                    run.note(**{f"check{i}": "running"})
            except OSError as e:
                failed.append(e)
        with unittest.mock.patch.object(self.L.os, "replace", slow):
            threads = [threading.Thread(target=one, args=(i,)) for i in range(4)]
            for t in threads: t.start()
            for t in threads: t.join()
        self.assertEqual(failed, [])
        self.assertEqual({k for k in json.loads(run.path.read_text()) if k != "op"}, {f"check{i}" for i in range(4)})

    def test_a_stale_main_is_refused(self):
        c, main = self.change(); self.advance()
        r = self.land(c, main)
        self.assertEqual(r["state"], "refused"); self.assertIn("not " + main, r["outcome"])

    def test_main_moving_during_the_checks_means_checking_again(self):
        c, main = self.change(); real, seen = self.L.examine, []
        def examine(*a):
            seen.append(a[4])
            if len(seen) == 1:
                self.advance()
            return real(*a)
        self.L.examine = examine
        r = self.land(c, main)
        self.assertEqual((r["state"], len(set(seen))), ("landed", 2)); self.assertEqual(self.at("main"), seen[1])
        self.assertEqual(self.git("show", f"{r['landed']}:other", at=self.remote), "x")

    def test_main_moving_between_the_look_and_the_move(self):
        c, main = self.change(); self.hooks["PATCH", "main"] = lambda h: self.advance()
        r = self.land(c, main)
        self.assertEqual(r["state"], "landed"); self.assertEqual(len(r["moved"]), 1)

    def test_main_that_never_rests(self):
        c, main = self.change(); real = self.L.examine; k = iter(range(9))
        self.L.examine = lambda *a: (self.advance(f"o{next(k)}"), real(*a))[1]
        r = self.land(c, main)
        self.assertEqual(r["state"], "refused"); self.assertIn("moved 3 times", r["outcome"])

    def test_a_lost_answer_is_settled_by_looking(self):
        c, main = self.change()
        def lost(h):
            sha = next(iter(self.checked)); self.git("update-ref", "refs/heads/main", sha, at=self.remote); return 502, {"message": "Bad gateway"}
        self.hooks["PATCH", "main"] = lost
        self.assertEqual(self.land(c, main)["state"], "landed")

    def test_github_falling_silent_after_the_move(self):
        c, main = self.change()
        def silent(h):
            self.hooks["GET", "main"] = silent; return 502, {"message": "Bad gateway"}
        def moved(h):
            self.git("update-ref", "refs/heads/main", next(iter(self.checked)), at=self.remote); silent(h); return 200, {}
        self.hooks["PATCH", "main"] = moved
        r = self.land(c, main)
        self.assertEqual(r["state"], "refused"); self.assertIn("call again", r["outcome"])
        self.hooks.clear()
        self.assertEqual(self.land(c, main)["state"], "landed")

    def test_a_change_cannot_hide_its_files_from_its_checks(self):
        self.policy["repositories"]["r"]["history"] = False; self.write_policy()
        self.change("broken"); c, main = self.commit(".gitattributes", "broken export-ignore\nb export-subst\n"), self.at("main")
        self.git("push", "-qf", "origin", "HEAD:topic")
        r = self.land(c, main, message="hide")
        self.assertEqual((r["state"], self.at("main"), r["checks"]), ("refused", main, {"base": "failed"}))

    def test_a_link_is_not_ordinary(self):
        self.policy["repositories"]["r"]["ordinary"] = ["maths/*"]; self.write_policy()
        self.git("fetch", "-q", "origin"); self.git("checkout", "-q", "-B", "topic", "origin/main")
        (self.repo / "maths").mkdir(); (self.repo / "maths/a").symlink_to("/etc/passwd")
        self.git("add", "-A"); self.git("commit", "-qm", "link"); self.git("push", "-qf", "origin", "HEAD:topic")
        r = self.land(self.git("rev-parse", "HEAD"), self.at("main"))
        self.assertIn("land:server", r["outcome"])

    def test_the_corpus_reading_is_copied_beside_the_change_not_into_it(self):
        victim, tree = self.top / "victim", self.L.LEAN / "loogle/corpus/build/tree"
        victim.mkdir(); tree.mkdir(parents=True); (tree / "x").write_text("x")
        self.policy["checks"]["r"]["base"]["steps"][0]["reading"] = True; self.write_policy()
        self.git("fetch", "-q", "origin"); self.git("checkout", "-q", "-B", "topic", "origin/main")
        for name in (".reading", "reading"):
            (self.repo / name).symlink_to(victim)
        self.git("add", "-A"); self.git("commit", "-qm", "link"); self.git("push", "-qf", "origin", "HEAD:topic")
        self.assertEqual(self.land(self.git("rev-parse", "HEAD"), self.at("main"))["state"], "landed")
        self.assertEqual(list(victim.iterdir()), [])

    def test_a_flood_of_output_is_cut_and_its_end_is_kept(self):
        self.L.LOG_BYTES = 1 << 20
        self.policy["checks"]["r"]["base"]["steps"][0]["run"] = "yes | head -c 9000000; echo the end; exit 3"; self.write_policy()
        c, main = self.change(); r = self.land(c, main)
        self.assertEqual((r["state"], r["failures"]["base"]["exit"], r["failures"]["base"]["tail"][-1]), ("refused", 3, "the end"))
        self.assertLess(sum(p.stat().st_size for p in (self.top / "state/logs").rglob("*.log")), 2 << 20)

    def test_a_check_that_fills_the_disk_is_stopped(self):
        self.L.FREE_BYTES = 1 << 60
        self.policy["checks"]["r"]["base"]["steps"][0]["run"] = "sleep 60"; self.write_policy()
        c, main = self.change(); began = time.monotonic(); r = self.land(c, main)
        self.assertLess(time.monotonic() - began, 20); self.assertIn("of the disk", r["failures"]["base"]["tail"][-1])

    def test_what_a_killed_landing_left_is_cleared(self):
        left = self.top / "state/work/land-20250101T000000Z-aaaaaa/base"; left.mkdir(parents=True)
        other = self.top / "state/work/land-20250101T000000Z-bbbbbb"; other.mkdir()
        self.L.write(self.top / "state/results" / f"{other.name}.json", {"repository": "another"})
        c, main = self.change(); self.land(c, main)
        self.assertFalse(left.parent.exists()); self.assertTrue(other.exists())
        self.assertEqual(self.L.git(self.top / "state/repos/r.git", "for-each-ref", "refs/candidates").count("refs/"), 1)

    def test_how_a_step_is_given_to_systemd(self):
        self.L.SANDBOX = "systemd"
        a = self.L.unit("n", ["bash", "-c", 'echo "${x}"'], 5)
        self.assertLess(a.index("--expand-environment=no"), a.index("--")); self.assertNotIn("--property=Delegate=yes", a)
        self.assertIn("--property=Delegate=yes", self.L.unit("n", ["x"], 5, machine=True))
        for deny in [x.split("=", 2)[2] for x in self.L.unit("n", ["x"], 5, network=True) if x.startswith("--property=IPAddress")]:
            for net in deny.split():                     # systemd-run takes a list of nothing but prefixes
                ipaddress.ip_network(net)

    def test_a_repeated_call_after_success_is_harmless(self):
        c, main = self.change(); first = self.land(c, main)["landed"]
        r = self.land(c, main)
        self.assertEqual((r["state"], r["outcome"], self.at("main")), ("landed", "main already holds this change", first))

    def test_a_retry_after_an_interruption(self):
        c, main = self.change(); self.hooks["POST", "check-runs"] = lambda h: (500, {"message": "down"})
        self.assertEqual((self.land(c, main)["state"], self.at("main")), ("refused", main))
        self.assertEqual(self.land(c, main)["state"], "landed")

    def test_a_conflict(self):
        c, main = self.change("a", "mine\n"); self.advance("a", "theirs\n")
        r = self.land(c, self.at("main"))
        self.assertEqual(r["state"], "refused"); self.assertIn("conflict", r["outcome"])

    def test_two_landings_at_once(self):
        c, main = self.change()
        import fcntl
        (self.top / "state").mkdir(exist_ok=True)
        with open(self.top / "state/r.lock", "w") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            r = self.land(c, main)
        self.assertEqual((r["state"], self.at("main")), ("refused", main)); self.assertIn("another landing", r["outcome"])

    def test_the_commit_must_be_on_a_branch(self):
        c, main = self.change(); self.land(c, main, "check")        # the server has it from an earlier call
        self.git("update-ref", "-d", "refs/heads/topic", at=self.remote)
        self.assertIn("on no branch", self.land(c, main)["outcome"]); self.assertEqual(self.at("main"), main)

    def test_another_repository_under_the_same_name(self):
        c, main = self.change(); self.number = 5
        self.assertIn("names another one", self.land(c, main)["outcome"])

    def test_credentials(self):
        c, main = self.change(); self.expired = True
        self.assertIn("401", self.land(c, main)["outcome"])
        self.expired, self.installed = False, False
        self.assertIn("not installed on o/r", self.land(c, main)["outcome"])
        self.installed = True; self.app_permissions = {"contents": "read", "metadata": "read", "checks": "write"}
        r = self.land(c, main)
        self.assertEqual((r["state"], self.at("main")), ("refused", main))
        self.assertTrue(all("ghs_" not in p.read_text() for p in (self.top / "state").rglob("*.json")))

    def test_workflows_need_a_permission_of_their_own(self):
        c, main = self.change(".github/workflows/w.yml", "on: push\n")
        self.assertEqual((self.land(c, main)["state"], self.at("main")), ("refused", main))
        self.app_permissions["workflows"] = "write"
        r = self.land(c, main)
        self.assertEqual((r["state"], r["changed_examiners"]), ("landed", [".github/workflows/w.yml"]))

    def test_a_change_does_not_choose_its_examiner(self):
        # it drops the table's entry and touches x: main's table still asks for `extra`, which fails
        self.git("fetch", "-q"); self.git("checkout", "-q", "-B", "topic", "origin/main")
        self.commit("x/bad", "1"); c = self.commit("ci/checks.json", json.dumps({"workflows": {}})); self.git("push", "-qf", "origin", "HEAD:topic")
        r = self.land(c, self.at("main"), message="drop it")
        self.assertEqual((r["state"], r["checks"]["extra"]), ("refused", "failed")); self.assertIn("ci/checks.json", r["changed_examiners"])

    def test_a_check_the_server_cannot_run(self):
        del self.policy["checks"]["r"]["extra"]; self.write_policy()
        c, main = self.change("x/ok"); r = self.land(c, main)
        self.assertEqual((r["state"], self.at("main")), ("refused", main)); self.assertIn("cannot run extra", r["outcome"])

    def test_several_commits_need_a_message(self):
        self.change(); c = self.commit("c", "2"); self.git("push", "-qf", "origin", "HEAD:topic"); main = self.at("main")
        self.assertIn("2 commits become one", self.land(c, main)["outcome"])
        r = self.land(c, main, message="Both\n")
        self.assertEqual(self.git("log", "-1", "--format=%s", r["landed"], at=self.remote), "Both [skip ci]")

    def test_what_is_left_out_is_not_there(self):
        self.policy["repositories"]["r"].update(history=False, leave_out=["*.dump", "/deep/q.sql"])
        self.policy["checks"]["r"]["base"]["steps"][0]["run"] = "test ! -e old.dump && test ! -e deep/z.dump && test ! -e deep/q.sql && test -e deep/k/q.sql"
        self.write_policy()
        for n in ("old.dump", "deep/z.dump", "deep/q.sql"):
            self.change(n, "secret", "topic")
            self.git("checkout", "-q", "-B", "keep"); self.git("push", "-q", "origin", "HEAD:main")
        c, main = self.change("deep/k/q.sql", "fine")
        self.assertEqual(self.land(c, main)["state"], "landed")

    def test_arguments(self):
        for bad in (("no", "a" * 40, "b" * 40), ("r", "main", "b" * 40), ("r", "a" * 40, "--x")):
            with self.assertRaises(self.L.Stop):
                self.land(bad[1], bad[2], name=bad[0])


class App(World):
    """The first installation: the code GitHub gives the Owner's browser becomes the server's credentials, once."""

    def setUp(self):
        super().setUp()
        for f in ("key.pem", "app.json"):
            (self.top / "app" / f).unlink()
        self.new_app = {"id": 78, "slug": "cascade-ops", "owner": {"id": OWNER_ID, "login": "o"}, "pem": "KEY", "client_id": "Iv1", "client_secret": "S",
                        "permissions": {"contents": "write"}, "events": []}

    def test_the_owners_app(self):
        r = self.H.exchange("c" * 40)
        self.assertNotIn("KEY", json.dumps(r)); self.assertNotIn("S", r)
        self.assertEqual((self.top / "app/key.pem").stat().st_mode & 0o777, 0o600)
        login = json.loads((self.top / "login.json").read_text())
        self.assertEqual((login["owner_id"], "pem" in login), (OWNER_ID, False))
        with self.assertRaisesRegex(self.H.Refused, "already has"):
            self.H.exchange("d" * 40)

    def test_someone_elses_app(self):
        self.new_app["owner"] = {"id": 1, "login": "mallory"}
        with self.assertRaisesRegex(self.H.Refused, "mallory"):
            self.H.exchange("c" * 40)
        self.assertFalse((self.top / "app/key.pem").exists() or (self.top / "login.json").exists())

    def test_an_app_that_may_do_more_than_was_asked(self):
        for more in ({"permissions": {"contents": "write", "secrets": "write"}}, {"events": ["push"]}):
            self.new_app = {**self.new_app, "permissions": {"contents": "write"}, "events": [], **more}
            with self.assertRaisesRegex(self.H.Refused, "nothing was kept"):
                self.H.exchange("c" * 40)
            self.assertFalse((self.top / "app/key.pem").exists())

    def test_landing_before_there_is_an_app(self):
        c, main = self.change(); r = self.land(c, main)
        self.assertEqual((r["state"], self.at("main")), ("refused", main)); self.assertIn("ops_setup", r["outcome"])


class ServerCode(World):
    def test_needs_its_own_permission(self):
        self.policy["repositories"]["r"]["ordinary"] = ["maths/*.lean"]; self.write_policy()
        c, main = self.change()
        r = self.land(c, main)
        self.assertIn("land:server", r["outcome"]); self.assertEqual((r["state"], self.at("main")), ("refused", main))
        self.assertEqual(self.land(c, main, "check")["state"], "checked")
        self.assertEqual(self.land(c, main, "land-server")["state"], "landed")
        self.assertEqual(self.land(*self.change("maths/A.lean", branch="m"))["state"], "landed")

    def test_a_name_git_would_quote_hides_nothing(self):
        self.policy["repositories"]["r"]["ordinary"] = ["maths/*.lean"]; self.write_policy()
        for name, why in (("x/é.sh", "land:server"), ('x/a"b', "file names"), ("x/a\nb", "file names")):
            c, main = self.change(name, branch="q")
            self.assertIn(why, self.land(c, main)["outcome"]); self.assertEqual(self.at("main"), main)
        c, main = self.change("x/é.sh", branch="q2")
        self.assertIn("extra", self.land(c, main, "check")["checks"])          # and it calls for the checks of its directory


class Watch(World):
    """What the server notices becomes issues, once each, through the App."""

    def setUp(self):
        super().setUp()
        self.app_permissions["issues"] = "write"; self.issues, self.comments = [], []
        self.policy["repositories"]["cascade"] = self.policy["repositories"]["r"]; self.write_policy()
        self.snap = self.top / "alerts.json"
        os.environ.update(CASCADE_WATCH_ALERTS=str(self.snap), CASCADE_WATCH_SRC=str(REPO))
        self.W = load("cascade_watch", SERVER / "sbin/cascade-watch")

    def notice(self, *keys):
        self.snap.write_text(json.dumps({"at": "T", "alerts": [{"key": k, "title": f"about {k}", "detail": "d"} for k in keys]}))
        return self.W.main(["alerts"])

    def test_an_alert_is_one_issue_until_it_clears(self):
        self.issues.append({"title": "[alert] mine — but not labelled", "labels": [], "number": 1, "state": "open"})
        u = "unit-failed:cascade-backup.service"
        self.assertEqual(self.notice("backup-stale", u), {"opened": ["backup-stale", u], "closed": []})
        self.assertEqual(self.notice("backup-stale", u), {"opened": [], "closed": []})
        self.assertEqual(self.notice(u), {"opened": [], "closed": ["backup-stale"]})
        self.assertEqual([i["state"] for i in self.issues], ["open", "closed", "open"])
        self.assertEqual([n for n, _ in self.comments], [2]); self.assertIn("Recovered", self.comments[0][1])
        self.assertEqual(self.notice("backup-stale", u)["opened"], ["backup-stale"])          # a new failure is a new issue

    def test_without_the_permission_it_fails_and_says_so(self):
        del self.app_permissions["issues"]
        with self.assertRaisesRegex(self.W.hub.Refused, "not granted"):
            self.notice("backup-stale")

    def test_no_snapshot_is_a_failure(self):
        with self.assertRaises(OSError):
            self.W.main(["alerts"])

    def test_a_new_toolchain_is_one_issue(self):
        found, real = {"state": "event", "registered": "v4.36.0", "pair": {"release": "v4.99.0", "lean_commit": "a", "mathlib_commit": "b", "passed_over": []}}, self.W.module
        def module(name, path):
            m = real(name, path); m.look = lambda registry: dict(found); return m
        self.W.module = module
        self.assertEqual(self.W.main(["toolchain"])["issue"], {"opened": 1})
        self.issues[0]["state"] = "closed"
        self.assertEqual(self.W.main(["toolchain"])["issue"], {"already": 1, "is": "closed"})
        found.clear(); found.update(state="unknown", could_not_read={"lean": "no answer"})
        with self.assertRaisesRegex(self.W.hub.Refused, "no answer"):
            self.W.main(["toolchain"])


class Settings(World):
    """The rule on main changes hands without changing: the App's word for GitHub Actions' word, everything else as it was."""

    def setUp(self):
        super().setUp()
        self.app_permissions["administration"] = "write"; self.actions = True
        checks = {"type": "required_status_checks", "parameters": {"strict_required_status_checks_policy": False, "required_status_checks": [
            {"context": "checks", "integration_id": 15368}, {"context": "other", "integration_id": 3}]}}
        self.rulesets = {5: {"id": 5, "name": "main holds checked commits", "target": "branch", "enforcement": "active", "bypass_actors": [],
                             "conditions": {"ref_name": {"include": ["~DEFAULT_BRANCH"], "exclude": []}}, "rules": [{"type": "deletion"}, {"type": "non_fast_forward"}, checks]},
                         6: {"id": 6, "name": "tags", "target": "tag", "enforcement": "active", "bypass_actors": [], "conditions": None, "rules": [{"type": "deletion"}]}}

    def test_the_source_of_checks(self):
        before = __import__("copy").deepcopy(self.rulesets)
        p = self.H.set_repository("ann", "r", "checks-source")
        self.assertEqual(self.rulesets, before)                        # a preview changes nothing
        r = self.H.set_repository("ann", "r", "checks-source", p["digest"])
        self.assertTrue(r["changed"])
        before[5]["rules"][2]["parameters"]["required_status_checks"][0]["integration_id"] = APP_ID
        self.assertEqual(self.rulesets, before)                        # one number, and nothing else
        self.assertFalse(self.H.set_repository("ann", "r", "checks-source")["changed"])

    def test_only_what_was_previewed(self):
        p = self.H.set_repository("ann", "r", "checks-source"); self.rulesets[5]["rules"].pop(0)
        with self.assertRaisesRegex(self.H.Refused, "look again"):
            self.H.set_repository("ann", "r", "checks-source", p["digest"])

    def test_no_rule_to_change(self):
        self.rulesets[5]["enforcement"] = "disabled"
        with self.assertRaisesRegex(self.H.Refused, "0 active rulesets"):
            self.H.set_repository("ann", "r", "checks-source")

    def test_actions_off(self):
        p = self.H.set_repository("ann", "r", "actions-off"); self.assertTrue(self.actions)
        self.assertEqual(self.H.set_repository("ann", "r", "actions-off", p["digest"])["is"], {"enabled": False}); self.assertFalse(self.actions)

    def test_the_policy_names_what_can_be_set(self):
        for name, setting in (("no", "actions-off"), ("r", "drop-protection")):
            with self.assertRaises(self.H.Refused):
                self.H.set_repository("ann", name, setting)


class Policy(unittest.TestCase):
    """Every check the repository's table names can run on the server."""

    def setUp(self):
        self.p = json.loads((SERVER / "config/landing.json").read_text())

    def test_every_check_of_the_table_can_run_here(self):
        table = json.loads((REPO / "ci/checks.json").read_text())["workflows"]
        self.assertEqual(set(table) | {"repository", "operations"}, set(self.p["checks"]["cascade"]))

    def test_every_path_of_the_table_exists(self):
        for patterns in json.loads((REPO / "ci/checks.json").read_text())["workflows"].values():
            for p in patterns:
                self.assertTrue((REPO / p.removesuffix("/**")).exists(), p)

    def test_every_test_exists_and_every_server_test_is_run(self):
        steps = "\n".join(s["run"] for c in self.p["checks"]["cascade"].values() for s in c["steps"])
        for m in re.finditer(r'for test in ([a-z0-9_ ]+); do \S+(?: -I)? -B? ?"([^"]*)\$\{test\}_test\.py"', steps):
            for t in m[1].split():
                self.assertTrue((REPO / f"{m[2]}{t}_test.py").exists(), f"{m[2]}{t}_test.py")

    def test_steps_are_well_formed(self):
        for repo, checks in self.p["checks"].items():
            for name, c in checks.items():
                for s in c["steps"]:
                    self.assertIn(s["mode"], ("fetch", "plain", "machine"), f"{repo}/{name}")
                    self.assertEqual(subprocess.run(["bash", "-n"], input=s["run"], text=True).returncode, 0)
            self.assertLessEqual(set(self.p["repositories"][repo]["always"]), set(checks))


@unittest.skipUnless("--sandbox" in sys.argv, "needs root, bubblewrap and the cascade-check user")
class Sandbox(World):
    sandbox = "bwrap"

    def step(self, run, mode="plain"):
        self.policy["checks"]["r"]["base"]["steps"] = [{"mode": mode, "run": run}]; self.write_policy()
        c, main = self.change(text=f"{time.monotonic_ns()}"); return self.land(c, main, "check")

    def test_what_a_check_can_reach(self):
        ok = [f"test ! -e {self.top}/app", "test ! -e /srv/cascade", "test ! -e /etc/cascade", "test ! -e /etc/shadow", "test \"$(id -u)\" != 0",
              "! touch /usr/x 2>/dev/null", "test -z \"$(env | grep -iE 'token|secret|ghs_')\"", "git log -1 >/dev/null", "echo x > /work/new",
              "! timeout 3 bash -c 'exec 3<>/dev/tcp/1.1.1.1/443' 2>/dev/null", "! git -C /work remote get-url origin 2>/dev/null"]
        for run in ok:
            r = self.step(run); self.assertEqual(r["state"], "checked", (run, r.get("failures")))

    def test_printing_success_is_not_success(self):
        self.assertEqual(self.step("echo 'all passed'; exit 3")["state"], "refused")
        self.assertEqual(self.step("false | true")["state"], "refused")

    def test_one_check_leaves_nothing_for_the_next(self):
        self.policy["repositories"]["r"]["always"] = ["base", "extra"]
        self.policy["checks"]["r"]["extra"]["steps"] = [{"mode": "plain", "run": "test ! -e /work/left && test ! -e /tmp/left && test ! -e /deps/left"}]
        self.assertEqual(self.step("touch /work/left /tmp/left /deps/left")["state"], "checked")


if __name__ == "__main__":
    unittest.main(argv=[a for a in sys.argv if a != "--sandbox"], verbosity=1)
