#!/usr/bin/env python3
"""cascade-release: what leaves a box, whose word a verdict is, and that a bundle is published once and as it was built.

  python3 CascadeServer/tests/release_test.py      a local GitHub; steps run as plain programs, without a sandbox"""
import hashlib, json, os, pathlib, re, subprocess, sys, unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import landing_test as T  # noqa: E402

A, B, C = (f"release-20260101T00000{i}Z-aaaaaa" for i in range(3))


class GitHub(T.GitHub):
    def do(self):
        w, path = self.w, self.path.split("?")[0]
        if not re.match(rf"/repos/{w.slug}/releases", path):
            return super().do()
        if w.tokens.get(self.headers.get("Authorization", "").removeprefix("Bearer ")) != {"contents": "write"}:
            return self.answer(403)
        raw = self.rfile.read(int(self.headers.get("Content-Length") or 0))
        tail = path.partition("/releases")[2].strip("/").split("/")
        if tail == [""]:
            if self.command == "GET":
                return self.answer(200, list(w.releases.values()))
            body = json.loads(raw); n = len(w.releases) + 1
            w.releases[n] = {**body, "id": n, "html_url": f"https://github.example/{body['tag_name']}", "assets": []}
            return self.answer(201, w.releases[n])
        r = w.releases[int(tail[0])]
        if tail[1:] == ["assets"]:
            if self.command == "GET":
                return self.answer(200, r["assets"])
            raw = w.spoil(raw)
            r["assets"].append({"name": self.path.partition("?name=")[2], "state": "uploaded", "size": len(raw), "digest": "sha256:" + hashlib.sha256(raw).hexdigest()})
            return self.answer(201)
        if self.command == "DELETE":
            del w.releases[int(tail[0])]; return self.answer(204)
        r.update(json.loads(raw)); return self.answer(200, r)

    do_GET = do_POST = do_PATCH = do_DELETE = do


class Release(T.World):
    handler = GitHub

    def setUp(self):
        super().setUp()
        self.releases, self.spoil = {}, lambda raw: raw
        self.policy["repositories"]["cascade"] = self.policy["repositories"]["r"]; self.write_policy()
        os.environ.update(CASCADE_RELEASE_RUNS=str(self.top / "runs"), CASCADE_RELEASE_UPLOADS=os.environ["CASCADE_GITHUB_API"])
        self.R = T.load("cascade_release", T.SERVER / "sbin/cascade-release")
        self.R.land.boxed = lambda step, box, base, uid: ["bash", "-c", "set -euo pipefail\n" + step["run"].replace("/deps/", f"{box}/deps/").replace("/work/", f"{box}/work/")]
        self.R.deployed = lambda: "d" * 40

    def built(self, **more):
        d = self.top / "runs" / A; (d / "assets").mkdir(parents=True)
        files = {"BUNDLE.json": b"{}", "lean.tar.zst": b"x" * 5000}
        for n, raw in files.items():
            (d / "assets" / n).write_bytes(raw)
        self.R.record(A, **{**dict(what="bundle", state="done", conclusion="success", foundation="9.9.9", tag="cascade-9.9.9-foundation-1", commit="c" * 40,
                      assets={n: {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)} for n, raw in files.items()}), **more})
        return d / "assets"

    def refused(self, why, *a):
        with self.assertRaisesRegex(self.R.Stop, why):
            self.R.main(list(a))

    def test_a_bundle_is_published_as_it_was_built_and_once(self):
        self.built(); self.releases[1] = {"id": 1, "tag_name": "cascade-9.9.9-foundation-1", "draft": True, "assets": [{"name": "half"}]}
        self.R.main(["publish", B, A])
        (r,) = self.releases.values()
        self.assertEqual((r["draft"], r["prerelease"], r["target_commitish"], [a["name"] for a in r["assets"]]), (False, True, "c" * 40, ["BUNDLE.json", "lean.tar.zst"]))
        self.refused("never replaced", "publish", C, A)

    def test_what_changed_on_the_way_stays_a_draft(self):
        self.built(); self.spoil = lambda raw: raw[:-1] + b"y"
        self.refused("unpublished draft", "publish", B, A)
        self.assertTrue(all(r["draft"] for r in self.releases.values()))
        self.assertEqual(json.loads((self.top / "runs" / B / "result.json").read_text())["conclusion"], "failure")

    def test_only_a_bundle_that_passed_and_is_untouched(self):
        assets = self.built(conclusion="neutral"); self.refused("passed Lean's check", "publish", B, A)
        self.R.record(A, conclusion="success"); (assets / "lean.tar.zst").write_bytes(b"other")
        self.refused("not as they were built", "publish", B, A); self.refused("left no result", "publish", B, C)
        self.assertEqual(self.releases, {})

    def box(self):
        self.R.land.box_for = lambda repo, r, name, steps, commit, base, op: (self.made(name), __import__("pwd").getpwuid(os.getuid()))
        (self.top / "runs" / A).mkdir(parents=True, exist_ok=True)
        return self.R.Box(A, "b")

    def made(self, name):
        p = self.top / name
        for d in ("deps", "work"):
            (p / d).mkdir(parents=True)
        return p

    def test_no_link_leaves_a_box(self):
        b = self.box(); secret = self.top / "secret"; secret.write_text("key")
        b.must("make", f"mkdir -p /deps/out/dir; cd /deps/out; echo good > good; ln -s {secret} link; mkfifo pipe; echo x > .hidden", 1)
        self.assertEqual(b.take("deps/out", self.top / "got"), ["good"])
        b.must("swap", f"rm -r /deps/out; ln -s {self.top} /deps/out", 1)
        with self.assertRaises(OSError):
            b.take("deps/out", self.top / "got2")

    def test_a_kernel_that_dies_or_lies_has_no_verdict(self):
        b, nc = self.box(), self.top / "nc"; nc.mkdir(); real = b.step
        def step(script, minutes, **kw):
            return real(f"mkdir -p /deps/v-con-ron; echo '{json.dumps({'kernel': 'con-ron', 'status': 'accepted'})}' > /deps/v-con-ron/con-ron.json; exit {self.rc}", minutes)
        b.step = step
        self.rc = 137; self.R.verdict(b, A, "con-ron", "e" * 64, nc, "/x", ":", "")
        self.assertEqual(json.loads((nc / "con-ron.json").read_text())["status"], "error")
        self.rc = 0; self.R.verdict(b, A, "con-ron", "e" * 64, nc, "/x", ":", "")
        self.assertEqual(json.loads((nc / "con-ron.json").read_text())["status"], "accepted")

    def test_a_release_is_named_by_what_github_says(self):
        c = self.at("main"); self.git("tag", "-am", "x", "v1"); self.git("push", "-q", "origin", "v1", "HEAD:refs/heads/v1")
        self.assertEqual(self.R.find(self.slug, "v1"), c)                  # the tag, and the commit it stands for
        for bad in ("nowhere", "../x", "--upload-pack=x"):
            with self.assertRaises(self.R.Stop):
                self.R.find(self.slug, bad)

    def test_what_a_bundle_may_bring(self):
        self.R.land.Remote.fetch = lambda s, repo: subprocess.run(["git", "clone", "-q", "--bare", str(self.remote), str(repo)], check=True)
        self.git("checkout", "-q", "-B", "topic", "origin/main"); (self.repo / "sources/9.9.9").mkdir(parents=True); (self.repo / "CascadeRuntime/locks").mkdir(parents=True)
        (self.repo / "CascadeRuntime/locks/9.9.9.json").write_text("{}"); (self.repo / "sources/9.9.9/a.zip").symlink_to("/etc/passwd")
        self.git("add", "-A"); self.git("commit", "-qm", "x"); self.git("push", "-q", "origin", "HEAD:topic")
        self.box(); self.refused("all plain files", "bundle", A, "9.9.9", self.git("rev-parse", "HEAD"))
        self.refused("usage", "bundle", A, "9.9.9"); self.refused("foundation id", "bundle", A, "../x", "a" * 40)


if __name__ == "__main__":
    unittest.main()
