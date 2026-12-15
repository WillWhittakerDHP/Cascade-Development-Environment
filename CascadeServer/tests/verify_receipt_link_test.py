"""CE-18 item 7 (#369): a pinned exp: citation acquires the lean_verify receipt published at the same commit, for the
same file digest and build, with only the allowed axioms; never one the caller supplies.
    python3 CascadeServer/tests/verify_receipt_link_test.py   (gateway requirements installed; no server)"""
import hashlib, json, os, sys, tempfile
from pathlib import Path

os.environ["CASCADE_GW_STATE"] = tempfile.mkdtemp()
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import inspect as I  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""))


SRC = b"theorem t : True := trivial\n"
BUILD = "1.0.1+lean4.36.0-1657eb89fad5eb75"
C40 = "exp:" + "a" * 40


def receipt(sha=None, build=BUILD, axioms=("propext",), accepted=True, path="Research/X/Bridges.lean", module="Bridges"):
    return json.dumps({"schema": "CASCADE-LEAN-VERIFY-1", "entry_point": path, "foundation_build": build,
                       "lean": "Lean (version 4.36.0)", "kernels": ["leanchecker"], "verified_at": "2026-12-10T18:00:00Z",
                       "modules": [{"path": path, "module": module, "sha256": sha or hashlib.sha256(SRC).hexdigest(),
                                    "axioms": list(axioms), "replay": {"leanchecker": {"accepted": accepted, "secs": 1}}}]
                       }).encode()


def tree(files):
    return (lambda p: files.get(p)), (lambda: [p for p in files if p.startswith(I.VERIFY_DIR)])


cit = {"decl": "CE17Lex.Bridges.closure_eq", "build": BUILD, "source": C40, "path": "Research/X/Bridges.lean"}
own = I.receipt_name(cit["path"])
check(own == "RECEIPTS/verify/Research__X__Bridges.json", "receipt name follows lean_verify's", own)

r, why = I.match_verify_receipt(cit, *tree({cit["path"]: SRC, own: receipt()}))
check(r and r["receipt_path"] == own and r["sha256"] == hashlib.sha256(SRC).hexdigest() and r["source"] == C40
      and r["axioms"] == ["propext"] and r["foundation_build"] == BUILD, "a published proof's receipt matches", (r, why))
r, why = I.match_verify_receipt({**cit, "build": "1.0.1+lean4.36.0"}, *tree({cit["path"]: SRC, own: receipt()}))
check(r is not None, "a citation naming the build (not its id) matches that build's receipt", why)

r, why = I.match_verify_receipt(cit, *tree({cit["path"]: SRC + b"-- edited\n", own: receipt()}))
check(r is None and "source changed" in why, "changed source: no receipt, and the reason says so", why)
r, why = I.match_verify_receipt({**cit, "build": "1.0.0+lean4.35.0-9c03b66968fedf4a"}, *tree({cit["path"]: SRC, own: receipt()}))
check(r is None and "not 1.0.0+lean4.35.0" in why, "wrong build: no receipt", why)
r, why = I.match_verify_receipt({**cit, "build": "1.0.1+lean4.3"}, *tree({cit["path"]: SRC, own: receipt()}))
check(r is None, "a build-name prefix that is not the whole name does not match", why)
r, why = I.match_verify_receipt(cit, *tree({cit["path"]: SRC}))
check(r is None and "no lean_verify receipt" in why, "missing receipt (or one a failed verify removed): none", why)
r, why = I.match_verify_receipt(cit, *tree({cit["path"]: SRC, own: receipt(axioms=("propext", "Eng.madeUp"))}))
check(r is None and "Eng.madeUp" in why, "a pre-rule receipt with a forbidden axiom never qualifies", why)
r, why = I.match_verify_receipt(cit, *tree({cit["path"]: SRC, own: receipt(accepted=False)}))
check(r is None and "replay" in why, "an unaccepted replay never qualifies", why)
other = I.VERIFY_DIR + "Research__X__Top.json"
r, why = I.match_verify_receipt(cit, *tree({cit["path"]: SRC, other: receipt()}))
check(r and r["receipt_path"] == other, "another receipt at the commit that covers the path (an importer's) matches", why)
r, why = I.match_verify_receipt({**cit, "source": "1.0.1"}, *tree({}))
check(r is None and "not a pinned" in why, "a release citation is not looked up", why)

# attach_verify_receipts: a caller cannot forge one; a lookup failure is a note, never an exception.
I.pinned_git = lambda source, rel: (_ for _ in ()).throw(I.C.NotFound("no such commit"))
out, notes = I.attach_verify_receipts([{**cit, "verify_receipt": {"forged": True}}, {"decl": "Nat.add_comm", "build": "1.0.1"}])
check("verify_receipt" not in out[0] and notes[0]["verify_receipt"] is None and "unavailable" in notes[0]["why"],
      "a caller-supplied verify_receipt is dropped; a failed lookup is a note", (out, notes))
check(out[1] == {"decl": "Nat.add_comm", "build": "1.0.1"} and len(notes) == 1, "release citations pass through untouched", out)
from cascade_gateway import research as R

def example_write(claim, reason=None):
    pass


R.check_card_fields(example_write, {"claim": "all sections"})
try:
    R.check_card_fields(example_write, {"claim": "text", "body": "omitted examples"})
except I.C.GatewayError as e:
    check("body" in str(e) and "omitted examples" not in str(e), "unknown fields refused before conversion")
else:
    check(False, "silently ignored field")
update = {"old": {"decl": "Example.x", "build": BUILD}, "new": cit}
out, notes = I.attach_correction_receipts([update])
check(out == [update] and len(notes) == 1, "only the replacement needs a new lookup")
try:
    I.attach_correction_receipts([{**update, "new": {**cit, "verify_receipt": {"forged": True}}}])
except I.C.GatewayError:
    check(True, "correction refuses supplied evidence")
else:
    check(False, "accepted supplied evidence")
app = (Path(__file__).resolve().parents[1] / "gateway/cascade_gateway/app.py").read_text()
check(app.count("I.attach_verify_receipts") == 3, "research_record, research_revise(lean_add) and research_record_batch attach")
svc = (Path(__file__).resolve().parents[1] / "research/cascade_research_service.py").read_text()
check("verify_receipt is attached by the gateway" in svc, "the service validates an attached verify_receipt")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
