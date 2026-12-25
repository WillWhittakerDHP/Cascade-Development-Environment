"""What the command-line clients send, against what the server takes: `cascadelab bank` (CascadeLab/cascadelab/bank/everyday.py)
and `cascade-lab` (CascadeServer/client). REST refuses an unknown argument, so a client left behind by a change of a tool
fails for whoever uses it, and nowhere else.

    python3 CascadeServer/tests/client_calls_test.py      (needs the gateway's requirements)
"""
import ast
import contextlib
import importlib.machinery
import importlib.util
import inspect
import io
import json
import os
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="client-calls-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(T / "absent"))
(T / "gw").mkdir()
sys.path[:0] = [str(REPO / "CascadeServer/gateway"), str(REPO / "CascadeLab")]
from cascade_gateway import app as A  # noqa: E402
from cascadelab.bank import everyday as EV  # noqa: E402

passed = failed = 0
BIND = set(A.ATTRIBUTION_ONLY)


def ok(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:600]}]" if not cond else ""))


def wrong(op, given, whole=True):
    """What the server would refuse in a call of `op` with the arguments `given`, by its own signature."""
    if op not in A.REST:
        return f"no operation {op}"
    p = inspect.signature(A.REST[op][0]).parameters
    if any(x.kind == x.VAR_KEYWORD for x in p.values()):
        return None
    more = set(given) - set(p) - BIND
    less = {k for k, x in p.items() if x.default is x.empty} - set(given)
    return (f"takes no {sorted(more)}" if more else "") + (f" needs {sorted(less)}" if whole and less else "") or None


def constants(path, names):
    return {t.id: ast.literal_eval(n.value) for n in ast.parse(path.read_text()).body if isinstance(n, ast.Assign)
            for t in n.targets if isinstance(t, ast.Name) and t.id in names}


# ---- every call written in the two clients
for path in (Path(EV.__file__), REPO / "CascadeServer/client/cascade-lab"):
    n = 0
    for c in ast.walk(ast.parse(path.read_text())):
        if not (isinstance(c, ast.Call) and getattr(c.func, "attr", getattr(c.func, "id", "")) == "call" and c.args and isinstance(c.args[0], ast.Constant)):
            continue
        n += 1
        given = {k.arg for k in c.keywords if k.arg} | (BIND if any(k.arg is None and getattr(k.value, "id", "") == "bind" for k in c.keywords) else set())
        ok(not (w := wrong(c.args[0].value, given)), f"{path.name}:{c.lineno}: {c.args[0].value}", w)
    ok(n > 12, f"{path.name}: its calls were found", n)

# ---- the fixed words are the service's
WORDS = ("OPEN_REASONS", "USES", "PROBLEMS", "WITHDRAWN", "FIELDS", "CASE_KEYS")
bank = constants(REPO / "CascadeServer/bank/cascade_bank_service.py", WORDS)
ok(set(bank) == set(WORDS) and all(getattr(EV, k) == v for k, v in bank.items()), "the words the client takes are the ones the bank takes", bank)

# ---- every command, as its help gives it, on the server's side of the choice
SENT = []


class Server(EV.Remote):
    def call(self, op, **args):
        SENT.append((op, {k: v for k, v in args.items() if v is not None}))
        return {"brief": "", "provenance": {}}


EV.target = lambda: Server("https://example.invalid", "none")
(T / "case.json").write_text('{"original": "A situation."}')
(T / "answers.json").write_text('{"q1": "Five."}')
com = ["--commission", "B9-A01", "--participant", "banker-1"]
COMMANDS = {
    "draw": ["families", "2", *com, "--question", "Q?"], "open": ["C1", *com, "--reason", "comparison"], "find": ["words", *com],
    "add": [str(T / "case.json"), *com, "--developed-for", "Cascade.A"], "note": ["C1", *com, "--use", "teaching", "--reference", "abc"],
    "flag": ["C1", "wording", "--field", "original", *com], "retire": ["C1", "--reason", "duplicate", *com], "exposure": ["C1"], "status": [],
    "seal": [*com, "--claim", "c"], "answers": ["draw-0001", str(T / "answers.json"), *com], "unseal": ["seal-" + "0" * 16, "draw-0001", *com],
    "amend": ["draw-0001", "--question", "q1", "--answer", "Six.", *com]}
ok(set(COMMANDS) == set(EV.EVERYDAY) - {"help"} | {"status"}, "every command is tried", set(COMMANDS) ^ set(EV.EVERYDAY))
for cmd, args in COMMANDS.items():
    SENT.clear()
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        code = EV.main(["bank", cmd, *args])
    w = [wrong(op, a) for op, a in SENT]
    ok(code == 0 and len(SENT) == 1 and not any(w), f"bank {cmd}", (code, w, out.getvalue()))
    if "--commission" in args:
        ok(SENT and "B9-A01" == SENT[0][1].get("commission") and "banker-1" in SENT[0][1].values(), f"bank {cmd}: its commission and participant go with it", SENT)
        SENT.clear()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = EV.main(["bank", cmd, *[x for x in args if x not in com[:2]]])
        ok(code == 3 and not SENT, f"bank {cmd}: without a commission nothing is sent", SENT)

# ---- a check over REST is one check: by default it is accepted with an id, and `cascade-lab check` asks after that id
ok(inspect.signature(A.REST["lean_check"][0]).parameters["poll"].default is True, "lean_check over REST is accepted with an id unless poll=false")
loader = importlib.machinery.SourceFileLoader("cascade_lab_client", str(REPO / "CascadeServer/client/cascade-lab"))
sys.dont_write_bytecode = True
CLI = importlib.util.module_from_spec(importlib.util.spec_from_loader(loader.name, loader))
loader.exec_module(CLI)
asked, replies = [], [{"state": s, "check_id": "k1", "poll_after_seconds": 0} for s in ("queued", "running")] + [{"state": "complete", "check_id": "k1", "report": {"ok": True}}]
CLI.call = lambda op, **args: (asked.append(args), {"ok": True, "result": replies[len(asked) - 1]})[1]
out = io.StringIO()
with contextlib.redirect_stdout(out):
    code = CLI.main(["check", "w", "A.lean"])
ok(code == 0 and [x["check_id"] for x in asked] == [None, "k1", "k1"] and json.loads(out.getvalue())["result"]["state"] == "complete",
   "cascade-lab check follows its one check until it is complete", (code, asked))

# lean_check says what the corpus will refuse: a docstring on a theorem
TEXT = "/-! head -/\n/-- A frame. -/\ndef f := 1\n/-- Says it again. -/\n@[simp] private theorem A.g : f = 1 := rfl\ntheorem h : f = 1 := rfl\n"
A.C.read_file, real = (lambda ws, f: TEXT), A.C.read_file
got = A.glossed_theorems("w", ["CascadeMemory/X.lean", "scratch/X.lean"])
ok(got["theorem_docstrings"]["in"] == {"CascadeMemory/X.lean": ["A.g"]}, "a docstring on a theorem is named, one on a definition is not", got)
TEXT = TEXT.replace("/-- Says it again. -/\n", "")
ok(A.glossed_theorems("w", ["CascadeMemory/X.lean"]) == {}, "and nothing is said of a file without one")
A.C.read_file = real

print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
