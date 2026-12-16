"""Experimental users of an inherited declaration (CE-23 #423.7): compiled references from the experimental index,
within-unit chains, and textual leads for anonymous examples and files that do not compile.
    python3 CascadeServer/tests/experimental_users_test.py   (needs the gateway's requirements)
"""
import json, os, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="expusers-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_EXPINDEX="0")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import expindex as EX  # noqa: E402
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


B = "1.0.1+lean4.36.0-test"
EX.UNITS.mkdir(parents=True)
units = {
    "k1": {"ok": True, "url": "u1", "records": [
        {"name": "CE17Lex.Bridges.ans_of_ans_bot_of_struct", "kind": "theorem", "type_refs": ["Form.Pres.Ans"],
         "value_refs": ["Form.Pres.bot_ans"]},
        {"name": "CE17Lex.Named.use", "kind": "theorem", "value_refs": ["CE17Lex.Bridges.ans_of_ans_bot_of_struct"]},
        {"name": "CE17Lex.Named.other", "kind": "theorem", "value_refs": ["Nat.succ"]}]},
    "k2": {"ok": True, "url": "u2", "records": [{"name": "X.unrelated", "kind": "theorem", "value_refs": ["Nat.zero"]}]},
    "k3": {"ok": False, "error": "unknown identifier", "records": []},
    "k4": {"ok": True, "url": "u4", "records": [{"name": "Y.z", "kind": "theorem", "value_refs": ["Nat.zero"]}]},
}
for k, u in units.items():
    (EX.UNITS / f"{k}.json").write_text(json.dumps(u))
EX.POINTERS.parent.mkdir(parents=True, exist_ok=True)
EX.POINTERS.write_text(json.dumps({f"{B} exp:aaa Research/CE17Lex/Named.lean": {"key": "k1"},
                                   f"{B} exp:bbb Research/CE17Lex/Bridges.lean": {"key": "k2"},
                                   f"{B} exp:ccc Research/Old/Broken.lean": {"key": "k3"},
                                   f"{B} exp:ddd Research/Z/Quiet.lean": {"key": "k4"},
                                   f"{B} exp:eee Research/Refused.lean": {"error": "not a research path"},
                                   f"other-build exp:aaa Research/CE17Lex/Named.lean": {"key": "k1"}}))
TEXT = {"Research/CE17Lex/Bridges.lean": "example : True := by exact (Form.Pres.bot_ans h1 h2 h3 hb).elim",
        "Research/Old/Broken.lean": "theorem t := P.bot_ans hs",
        "Research/Z/Quiet.lean": "-- nothing here; bot_answer is a different word",
        "Research/Refused.lean": None}
EX._mentions = lambda s, p, short: (None if TEXT.get(p) is None else
                                    __import__("re").search(rf"(?<![\w.'])(?:[\w']+\.)*{short}(?![\w'])", TEXT[p]) is not None)
r = EX.users(B, "Form.Pres.bot_ans")
names = {(h["name"], h["distance"], h["via"]) for h in r["compiled"]}
check(("CE17Lex.Bridges.ans_of_ans_bot_of_struct", 1, "proof") in names, "a compiled proof-level use is found", r["compiled"])
check(("CE17Lex.Named.use", 2, "through") in names, "a same-unit user of that user is found, at distance 2", r["compiled"])
check(not any(h["name"] == "CE17Lex.Named.other" for h in r["compiled"]), "an unrelated declaration is not")
paths = {t["path"]: t["why"] for t in r["textual"]}
check("Research/CE17Lex/Bridges.lean" in paths and "anonymous example" in paths["Research/CE17Lex/Bridges.lean"],
      "an anonymous example (compiled unit, no declaration refers to it) is a textual lead", r["textual"])
check("Research/Old/Broken.lean" in paths and "not compiled" in paths["Research/Old/Broken.lean"],
      "a unit that does not compile but names it is a textual lead", r["textual"])
check("Research/Z/Quiet.lean" not in paths, "a different word (bot_answer) is not a mention")
check(r["units_searched"] == 5 and r["units_unreadable"] == 1, "every unit of this build is searched; unreadable counted", r)
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
