#!/usr/bin/env python3
"""Show that Lessons/check.py fails where it should: each case breaks a copy of the lesson one way and expects the
failure at the right station.   python3 Lessons/check/test_check.py"""
import importlib.util, json, pathlib, shutil, subprocess, sys, tempfile, os

LESSONS = pathlib.Path(__file__).resolve().parents[1]
REPO = LESSONS.parent
P = F = 0


def check(cond, name, extra=""):
    global P, F
    if cond: P += 1; print("PASS", name)
    else: F += 1; print("FAIL", name, extra)


def run(mutate, decls):
    with tempfile.TemporaryDirectory() as t:
        copy = pathlib.Path(t) / "Lessons"
        shutil.copytree(LESSONS, copy, ignore=shutil.ignore_patterns(".git"))
        mutate(copy / "books-i-ii")
        r = subprocess.run([sys.executable, "-I", str(copy / "check.py"), "--declarations", decls, "--json"],
                           capture_output=True, text=True, env=dict(os.environ, CASCADE_LESSONS_REPO=str(REPO)),
                           timeout=900)
        rep = json.loads(r.stdout)["lessons"][0]
        bad = {s["id"]: s["failures"] for s in rep.get("stations", []) if s["failures"]}
        return r.returncode, bad, rep


def edit(rel, old, new):
    def m(d):
        p = d / rel; s = p.read_text(encoding="utf-8")
        assert old in s, (rel, old)
        p.write_text(s.replace(old, new, 1), encoding="utf-8")
    return m


with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False) as f:
    for n in ("Cascade.ask", "Cascade.askScoped", "Cascade.askCellScoped", "Cascade.inquire"):
        f.write(json.dumps({"name": n, "module": "x", "kind": "def"}) + "\n")
    decls = f.name

code, bad, rep = run(lambda d: None, decls)
check(code == 0 and not bad and rep["stations_run"] == 66, "the lesson as it stands passes", bad)

code, bad, _ = run(edit("content/slides2.js", "<code>Cascade.inquire</code>", "<code>Cascade.inquireNope</code>"), decls)
check(code == 1 and any("Cascade.inquireNope" in x for x in bad.get("answers", [])), "an unknown declaration fails at its station", bad)

code, bad, _ = run(edit("content/slides2.js", "'§3.5 Possibility is a separate supply'", "'§3.9 Possibility is a separate supply'"), decls)
check(code == 1 and any("no §3.9" in x for x in bad.get("possibility", [])), "a section that does not exist fails at its station", bad)

code, bad, _ = run(edit("content/slides2.js", "kicker: '§3.5'", "kicker: 'Book I §99.1'"), decls)
check(code == 1 and any("§99.1" in x for x in bad.get("possibility", [])), "a kicker naming a missing section fails", bad)

code, bad, _ = run(edit("engine/widgets1.js", "M.ring = function (el) {", "M.ring = function (el) { throw new Error('ring broke');"), decls)
check(code == 1 and any("ring broke" in x for x in bad.get("assembly", [])), "a script error fails at the station that ran it", bad)

# the rule for titles, directly: fail only when the cited words were in the section and no longer are
spec = importlib.util.spec_from_file_location("chk", LESSONS / "check.py"); C = importlib.util.module_from_spec(spec)
sys.argv = ["x"]; spec.loader.exec_module(C)
taught = {"Book I": {"4.2": ["Revision and widening"]}, "Book II": {}}
active = {"Book I": {"4.2": ["Revision only"]}, "Book II": {}}
f_, n_ = C.resolve("§4.2 Revision and widening", "Book I", active, taught)
check(f_ and "no longer contains" in f_[0], "a retitled section fails", f_)
f_, n_ = C.resolve("§4.2 the second half", "Book I", active, taught)
check(not f_ and n_, "words that were never a heading are a note, not a failure", (f_, n_))
f_, n_ = C.resolve("§4.2", "Book I", {"Book I": {}, "Book II": {}}, taught)
check(f_ and "it was" in f_[0], "a removed section fails and says what it was", f_)
os.unlink(decls)
print(f"{P} passed, {F} failed"); sys.exit(1 if F else 0)
