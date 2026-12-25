"""The notices of lean_check and workspace_publish (pointofuse.py).
    python3 CascadeServer/tests/pointofuse_test.py      (needs the gateway's requirements)
A report as sandbox/elab.py returns it goes in; what each recipient is told, once, comes out."""
import hashlib, json, os, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="pointofuse-test-"))
os.environ.update(CASCADE_ROOT=str(T / "root"), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(REPO))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import candidates as CA, core as C, edition as ED, pointofuse as PU  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:500]}]" if not c else ""))


def serve(key, revision):
    d = ED.home() / "editions" / key
    (d / "reader").mkdir(parents=True)
    (d / "reader/TOOL").write_text("tool-1\n")
    (d / "EDITION.json").write_text(json.dumps({"schema": ED.SCHEMA, "revision": revision, "foundation_build": "b", "built_at": "t"}))
    cur = ED.home() / "current"
    cur.unlink(missing_ok=True)
    cur.symlink_to("editions/" + key)
    (ED.home() / "wanted.json").write_text(json.dumps({"key": key}))
    ED._CACHE.clear()


class Me:
    name = "someone"


def who(commission=None, participant=None):
    C.CALL.set(("lean_check", "someone", commission))
    C.CALL_PARTICIPANT.set(participant)


check(PU.edition() is None, "no edition served: nothing is asked for")
serve("corpus--a", "a" * 40)
check(PU.edition() == "corpus--a", "the edition a check is told to use")
sweep = []
CA.for_names = lambda names, limit=5: [c for c in sweep if set(c["members"]) & set(names)]
repo = C.WS_ROOT / "ws-1" / "repo"
repo.mkdir(parents=True)


def report(rows, text="v1", ok=True, edition="corpus--a", unavailable=None):
    (repo / "A.lean").write_text(text)
    sha = hashlib.sha256(text.encode()).hexdigest()
    res = {"unavailable": unavailable} if unavailable else {"rows": rows, "changed": [r["name"] for r in rows], "read": 9}
    return {"ok": ok, "modules": [{"entry_point": "A.lean", "rows": [{"path": "A.lean", "sha256": sha}]}],
            "corpus": {"edition": edition, "entry_points": {"A.lean": res}}}


row = lambda n, **kw: {"name": n, "kind": "theorem", "file": "A.lean", "line": 3, "digest": "d-" + n, "same": [], "nearly": [],  # noqa: E731
                       **kw}
near, same = row("X.a", nearly=[["M.b", "M.lean"]]), row("X.c", same=[["M.c", "M.lean"]])
who("CE-90", "formalizer-1")
r = report([near, same])
n = PU.after_check(Me, "ws-1", ["A.lean"], r)
check(len(n["leads"]) == 2 and "already in the corpus as M.c" in n["leads"][0] and "nearly M.b" in n["leads"][1],
      "an exact match first, then a near one", n)
check("migrate" in n["reuse"], "a direct match offers a consolidation plan", n)
check("corpus" not in r and "existing(" in n["all"] and n["from"]["revision"] == "a" * 40, "the raw lookup leaves the report; the rest is callable", n)
check(PU.after_check(Me, "ws-1", ["A.lean"], report([near, same])) is None, "the same again: nothing is repeated")
check(PU.after_publish(Me, "ws-1", ["A.lean", "notes.md"]) is None, "nor at publication")
who("CE-90", "critic-1")
n = PU.after_publish(Me, "ws-1", ["A.lean"])
check(len(n["leads"]) == 2 and "existing" in n["reuse"], "another recipient sees the reminder at publication")
who("CE-90", "critic-2")
check("reuse" not in PU.after_check(Me, "ws-1", ["A.lean"], report([near])), "a near match alone offers no merge")
who("CE-90", "formalizer-1")
n = PU.after_check(Me, "ws-1", ["A.lean"], report([near, row("X.c", same=[["M.c", "M.lean"], ["N.c", "N.lean"]])]))
check(len(n["leads"]) == 1 and "N.c" in n["leads"][0], "a new match of a known declaration is news", n)
sweep.append({"kind": "converse", "fingerprint": "f1", "score": 1, "members": ["X.a", "Z.q"]})
n = PU.after_check(Me, "ws-1", ["A.lean"], report([near]))
check(n["leads"] == ["sweep lead (converse): X.a, Z.q"], "so is a sweep lead on it", n)
written = row("X.w", unfolded=[["M.w", "M.lean"]])
n = PU.after_check(Me, "ws-1", ["A.lean"], report([written]))
check(n["leads"] == ["X.w (A.lean:3) is the same as M.w once abbreviations are written out"],
      "a declaration that differs only by an abbreviation is a lead", n)
many = [row(f"X.m{i}", same=[[f"M.m{i}", "M.lean"]]) for i in range(12)]
n = PU.after_check(Me, "ws-1", ["A.lean"], report(many))
check(len(n["leads"]) == 5 and n["more"] == 7, "bounded, the rest counted", n)
check(PU.after_check(Me, "ws-1", ["A.lean"], report(many)) is None, "and what was counted is not announced as new later")

n = PU.after_check(Me, "ws-1", ["A.lean"], report([], unavailable="the lookup took too long"))
check(n["not_looked_up"] == "the lookup took too long" and "leads" not in n, "no answer is said to be none", n)
r = report([row("X.z", same=[["M.z", "M.lean"]])], ok=False)
check(PU.after_check(Me, "ws-1", ["A.lean"], r) is None and "corpus" not in r, "a check that refused something says nothing here")
(repo / "A.lean").write_text("edited after the check")
n = PU.after_publish(Me, "ws-1", ["A.lean"])
check("1 of 1 Lean files" in n["not_looked_up"], "a file changed since its check: not looked up, said so", n)
PU.after_check(Me, "ws-1", ["A.lean"], report([row("X.y", same=[["M.y", "M.lean"]])], text="v2"))
serve("corpus--b", "b" * 40)
n = PU.after_publish(Me, "ws-1", ["A.lean"])
check("not_looked_up" in n and "leads" not in n, "a check against an older edition does not stand for the served one", n)
(ED.home() / "wanted.json").write_text(json.dumps({"revision": "c" * 40, "edition": "corpus--c"}))
who()
n = PU.after_check(Me, "ws-1", ["A.lean"], report([same], edition="corpus--b"))
check("reuse" not in n, "no merge advice for a stale index")
check(n["from"]["current"] is False and n["from"]["why"], "a stale index says that it is", n)
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
