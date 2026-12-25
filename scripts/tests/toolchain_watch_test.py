"""The upstream detector: a newer pair, the same pair again, a release candidate, a source that does not answer.
    python3 scripts/tests/toolchain_watch_test.py"""
import pathlib, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import toolchain_watch as W  # noqa: E402

bad = 0


def ok(c, what, x=""):
    global bad
    bad += not c
    print(("PASS " if c else "FAIL ") + what + (f"  [{x}]" if not c else ""))


REG = {"toolchains": {"a": {"elan": "leanprover/lean4:v4.35.0"}, "b": {"elan": "leanprover/lean4:v4.36.0"}}}


def src(lean, mathlib):
    def read(url):
        got = lean if "leanprover/lean4" in url else mathlib
        if isinstance(got, str):
            raise OSError(got)
        return {v: "c" * 40 for v in got if len(v) == 3}, {v for v in got if len(v) == 4}
    return read


old, a, b = (4, 36, 0), (4, 37, 0), (4, 37, 1)
r = W.look(REG, src([old], [old]))
ok(r == {"state": "unchanged", "registered": "v4.36.0"}, "nothing new", r)
r = W.look(REG, src([old, a, b], [old, a, b]))
ok(r["state"] == "event" and r["pair"]["release"] == "v4.37.1" and r["pair"]["passed_over"] == ["v4.37.0"], "a newer pair is an event, the newest of several", r)
db = []


def call(method, path, body):
    if method == "POST":
        db.append({**body, "number": len(db) + 1, "state": "open"})
        return db[-1]
    return db


ok(W.record(r, call) == {"opened": 1} and W.record(r, call) == {"already": 1, "is": "open"} and len(db) == 1, "one pair, one event")
db[0]["state"] = "closed"
ok(W.record(r, call) == {"already": 1, "is": "closed"}, "nor again once it is dealt with")
r = W.look(REG, src([old, (4, 38, 0, "-rc2")], [old, (4, 38, 0, "-rc2")]))
ok(r["state"] == "unchanged" and r["release_candidate"] == "v4.38.0-rc2", "a release candidate is mentioned and is not one", r)
r = W.look(REG, src([old, a], [old]))
ok(r["state"] == "unchanged" and r["waiting_for_mathlib"] == ["v4.37.0"], "nor is a Lean that Mathlib has not matched", r)
for s in (src("down", [old, a]), src([old, a], "down")):
    r = W.look(REG, s)
    ok(r["state"] == "unknown" and "down" in str(r["could_not_read"]), "a source that does not answer is unknown, never unchanged", r)
with tempfile.TemporaryDirectory() as t:
    g = lambda *x: subprocess.run(["git", "-C", t, "-c", "user.name=t", "-c", "user.email=t@t", *x], check=True, capture_output=True, text=True).stdout.strip()
    g("init", "-q"); g("commit", "-q", "--allow-empty", "-m", "x"); head = g("rev-parse", "HEAD")
    g("tag", "v4.36.0"); g("tag", "-a", "v4.37.0", "-m", "annotated"); g("tag", "v4.38.0-rc1"); g("tag", "v4.9-odd")
    ok(W.tags(t) == ({old: head, a: head}, {(4, 38, 0, "-rc1")}), "tags are read from git, annotated ones to their commit", W.tags(t))
    try:
        W.tags(t + "/none"); ok(False, "an unreachable repository is an error")
    except OSError:
        ok(True, "an unreachable repository is an error")
print("FAILED" if bad else "all passed")
sys.exit(bool(bad))
