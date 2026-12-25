#!/usr/bin/env python3
"""CascadeLab tests.  `python3 -I tests/run_tests.py` (pure Python), add `--lean` for foundation-backed tests.

Lean-backed tests run against the SELECTED foundation (the source of the active release) and need its built scratch source (`scripts/provision-session.sh`, or `cascadelab up`) and
the Lean of its runtime lock or server build.  Without them they are SKIPPED and reported as unperformed — never passed.
"""
import copy
import hashlib
import stat
import sys as _sys
_sys.dont_write_bytecode = True
import json
import os
import shutil
import subprocess
import sys
import tempfile
import re
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
LEAN = "--lean" in sys.argv
if LEAN:
    sys.argv.remove("--lean")
ONLY = None                                      # `--only ID,ID`: just these instruments (CascadeLab 1.3.0)
RECEIPT = None                                   # `--receipt PATH|-`: write a self-test receipt (CascadeLab 1.4.0)
if "--receipt" in sys.argv:
    i = sys.argv.index("--receipt")
    RECEIPT = sys.argv[i + 1] if i + 1 < len(sys.argv) else "-"
    del sys.argv[i:i + 2]
if "--only" in sys.argv:
    i = sys.argv.index("--only")
    ONLY = [x for x in sys.argv[i + 1].split(",") if x] if i + 1 < len(sys.argv) else []
    del sys.argv[i:i + 2]

from cascadelab import env, foundation  # noqa: E402
from cascadelab.book1 import oracle, schema, scale, transform, compare  # noqa: E402
from cascadelab.finite import relational as fr, history as h, relations as rel  # noqa: E402
from cascadelab.bank import workflow as bank  # noqa: E402

FIX = ROOT / "tests" / "fixtures"
FID = foundation.current()["id"]                 # the native foundation these tests exercise
# A skip is valid only on documented grounds that do not depend on the test's outcome (release rule 1).  Such grounds
# start with INAPPLICABLE; any other skip in a `--lean` run is reported as unperformed, which a receipt counts as failed.
# One exception: a protected test (receipts.PROTECTED_TESTS) on a copy that doesn't hold
# its input skips with PROTECTED INPUT ABSENT, and still needs a passing receipt from where the input lives.
INAPPLICABLE = "INAPPLICABLE: "


SERVER_VARS = ("CASCADE_LAB_URL", "CASCADE_LAB_TOKEN")      # both set: the everyday bank commands use the server's bank


def example_cwd(scratch):
    """The repository root, where the `lab` tool runs; a standalone Lab gets a stand-in root linking CascadeLab here."""
    if (ROOT.parent / "CascadeLab").resolve() == ROOT:
        return ROOT.parent
    (scratch / "root").mkdir()
    (scratch / "root" / "CascadeLab").symlink_to(ROOT)
    return scratch / "root"


def lean_ready():
    return LEAN and env.lean_bin_dir() and env.cascade_exe().exists()


def tiny(cands, constraints=(), reports=(), policy=(), laws=()):
    org = {"n": 3, "sub": [[1, 2], [], []], "mu": [[], [0], [1]], "comp": [], "edges": []}
    return {"nDesc": len(cands), "cands": cands, "org": org, "reports": list(reports), "policy": list(policy),
            "constraints": list(constraints), "laws": list(laws)}


def lean_copy(dst):
    """The selected foundation's Lean with the manifest that lists it, writable whatever the source's modes, unbuilt."""
    shutil.copytree(env.n_root() / "NATIVE" / "LEAN", dst / "NATIVE" / "LEAN", ignore=shutil.ignore_patterns(".lake"),
                    copy_function=shutil.copyfile)
    shutil.copyfile(env.n_root() / "NATIVE_MANIFEST.sha256", dst / "NATIVE_MANIFEST.sha256")
    for d, _, _ in os.walk(dst):
        os.chmod(d, 0o755)
    return dst


class OracleSemantics(unittest.TestCase):
    def test_nondenotation_presupposition(self):
        inp = tiny([[0, None]])
        r = oracle.ask(inp, {"presup": ["denotes", 0], "body": ["attrIs", 0, 0, True]})
        self.assertEqual(r["possible"], ["inapplicable", "no", "yes"])
        r = oracle.ask(inp, {"body": ["attrIs", 0, 0, True]})
        self.assertEqual(r["possible"], ["no", "yes"])

    def test_correlation_constraint(self):
        inp = tiny([[0, 1], [0, 1]], constraints=[["not", ["coref", 0, 1]]])
        self.assertEqual(oracle.ask(inp, {"body": ["coref", 0, 1]})["outcome"], "determined")
        self.assertEqual(oracle.ask(inp, {"body": ["coref", 0, 1]})["possible"], ["no"])

    def test_empty_family_is_an_answer(self):
        inp = tiny([[0]], constraints=["ff"])
        self.assertEqual(oracle.ask(inp, {"body": "tt"})["outcome"], "noAdmissible")

    def test_which_status_per_description(self):
        inp = tiny([[0], [1], [None]], constraints=[["attrIs", 0, 0, True]])
        r = oracle.ask(inp, {"kind": "which", "qual": "tt", "body": ["attrIs", 0, {"v": 0}, True]})
        self.assertEqual([(e["description"], e["possible"]) for e in r["status"]],
                         [(0, ["yes"]), (1, ["no", "yes"]), (2, ["no"])])

    def test_validation_classes(self):
        bad = tiny([[0]]); bad["org"]["sub"][1] = [0]          # cycle 0 -> 1 -> 0
        self.assertEqual(oracle.ask(bad, {"body": "tt"})["decline"], "malformed")
        self.assertEqual(oracle.ask(tiny([[0]]), {"body": ["denotes", 5]})["decline"], "outOfScope")
        self.assertEqual(oracle.ask(tiny([[0]]), {"kind": "which", "qual": "tt", "body": ["denotes", {"v": 1}]})["decline"], "outOfScope")

    def test_cap_is_resource_not_answer(self):
        doc = scale.emit(scale.local(8, nb=8, cpd=3, ncons=0, seed=5))[0]
        r = oracle.ask(doc["input"], doc["queries"][0], max_worlds=10)
        self.assertEqual(r["class"], "resource")


class Transforms(unittest.TestCase):
    def test_oracle_invariance_under_all_transforms(self):
        for seed in range(6):
            doc = scale.emit(scale.small_random(seed))[0]
            base = [oracle.ask(doc["input"], q) for q in doc["queries"]]
            for t in ("relabel_bearers", "relabel_blobs", "reorder", "permute_descriptions"):
                d2, info = getattr(transform, t)(doc, seed + 100)
                for b, q in zip(base, d2["queries"]):
                    r = oracle.ask(d2["input"], q)
                    self.assertEqual((b.get("outcome"), b.get("possible")), (r.get("outcome"), r.get("possible")), (seed, t))

    def test_permuted_which_maps_back(self):
        inp = tiny([[0], [1], [None]], constraints=[["attrIs", 0, 0, True]])
        doc = {"input": inp, "queries": [{"kind": "which", "qual": "tt", "body": ["attrIs", 0, {"v": 0}, True], "name": "w"}]}
        d2, info = transform.permute_descriptions(doc, 3)
        a = oracle.ask(doc["input"], doc["queries"][0])["status"]
        b = oracle.ask(d2["input"], d2["queries"][0])["status"]
        back = transform.expected_which_map(info)
        self.assertEqual(sorted((back[e["description"]], tuple(e["possible"])) for e in b),
                         sorted((e["description"], tuple(e["possible"])) for e in a))

    def test_explicit_maps(self):  # 0.1.1 (T1 friction F2)
        doc = scale.emit(scale.small_random(2))[0]
        bs = transform.bearers(doc)
        m = {bs[0]: bs[1], bs[1]: bs[0]}
        d2, info = transform.relabel_bearers(doc, m)
        self.assertEqual(info["map"][bs[0]], bs[1])
        for q in doc["queries"]:
            a, b = oracle.ask(doc["input"], q), oracle.ask(d2["input"], q)
            self.assertEqual((a.get("outcome"), a.get("possible")), (b.get("outcome"), b.get("possible")))
        with self.assertRaises(ValueError):
            transform.relabel_bearers(doc, {bs[0]: bs[1]})          # not injective: rejected
        with self.assertRaises(ValueError):
            transform.permute_descriptions(doc, {0: 0, 1: 0})

    def test_adverse_control_nonadmissible_change_is_detected(self):
        # Swapping two bearers in the candidate lists ONLY (not in mu) is not a relabeling.
        inp = tiny([[0]], constraints=[])
        doc = {"input": inp, "queries": [{"body": ["constituent", 1, 0], "name": "c"}]}
        d2 = copy.deepcopy(doc); d2["input"]["cands"] = [[1]]
        self.assertNotEqual(oracle.ask(doc["input"], doc["queries"][0])["possible"],
                            oracle.ask(d2["input"], d2["queries"][0])["possible"])


class Schema(unittest.TestCase):
    def test_legacy_conversion_logs_everything(self):
        doc = json.loads((FIX / "legacy_c10_budget.json").read_text())
        out, side, log = schema.convert_legacy(doc)
        self.assertNotIn("budget", out)
        self.assertTrue(any(e["field"] == "budget" for e in log))
        self.assertTrue(side["expect"])
        self.assertEqual(schema.precheck(out), [])
        self.assertTrue(schema.precheck(doc))
        out2, _, log2 = schema.convert_legacy(doc, budget_as_allowance=True)
        self.assertEqual(out2["allowance"], doc["budget"])

    def test_compare_projection_and_disagreement(self):
        n = {"class": "answer", "setting": "polar", "answer": {"outcome": "determined", "answer": "yes"}, "route": "x"}
        o = {"class": "answer", "setting": "polar", "outcome": "underdetermined", "possible": ["no", "yes"]}
        c = compare.compare(n, o)
        self.assertEqual(c["status"], "disagree")
        self.assertIn("route", c["projection"])
        r = {"class": "refusal", "kind": "allDeclined", "tried": []}
        self.assertEqual(compare.compare(r, o)["status"], "not_compared")


class Relational(unittest.TestCase):
    def spec(self, opn, cons, body):
        return {"arity": {"0": [0], "1": [0]}, "const_sort": {"0": 0, "1": 0, "2": 0},
                "family": {"interval": {"dom": {"0": [0, 1, 2]}, "const": {"0": 0, "1": 1, "2": 2}, "known": {},
                                        "open": opn, "constraints": cons}},
                "question": {"presup": "tt", "body": body}}

    def R(self, c, r=0):
        return ["rel", r, [{"c": c}]]

    def test_implication_example(self):
        s = json.loads((ROOT / "examples" / "relational_implication.json").read_text())
        self.assertEqual(fr.field(s)["possible"], ["no"])

    def test_upper_bound_supplied_not_assumed(self):
        s = self.spec([[0, [0]]], [], self.R(1))     # R(1) not open, not known: known false
        self.assertEqual(fr.field(s)["possible"], ["no"])
        s = self.spec([[0, [0]]], [], self.R(0))
        self.assertEqual(fr.field(s)["possible"], ["no", "yes"])

    def test_nondenoting_constant_makes_atom_false(self):
        s = self.spec([[0, [0]]], [], ["rel", 0, [{"c": 7}]])
        self.assertEqual(fr.field(s)["possible"], ["no"])
        self.assertFalse(fr.well_typed(s))             # c7 has no sort: N would refuse as malformed

    def test_quantifier_over_domain(self):
        s = self.spec([[0, [0]], [0, [1]], [0, [2]]], [], ["all", 0, 0, ["rel", 0, [{"x": 0}]]])
        self.assertEqual(fr.field(s)["possible"], ["no", "yes"])
        self.assertEqual(fr.field(s)["witnesses"]["yes"][0][1], [[0, [0]], [0, [1]], [0, [2]]])


class History(unittest.TestCase):
    def test_methods_agree_exhaustively_small(self):
        from itertools import product
        T = list(product((0, 1, None), repeat=2))
        for mv in product(T, repeat=2):
            for keys in product((0, 1), repeat=2):
                S = h.System(2, mv)
                for o in h.OBS:
                    self.assertTrue(h.cross_check(S, list(keys), o)["agree"], (mv, keys, o))

    def test_log_does_not_determine_final_key(self):
        S = h.System(3, [(0, 2, 2)])
        keys = [0, 0, 1]
        self.assertTrue(h.key_classes_agree(S, keys, "trace")[0])
        ok, w = h.key_classes_agree(S, keys, "final_key")
        self.assertFalse(ok)
        self.assertEqual(w["word"], [0])

    def test_listed_encoding_shape(self):
        sp = h.listed_spec_from_runs([[0, 0], [1, 2]], 3, 2, 1)
        self.assertEqual(fr.field(sp)["possible"], ["no", "yes"])


    def test_group_key_and_coarsest_partition(self):
        # fixture: 0 -a-> 1, 1 -a-> 1, 2 -a-> 2 ; obs [0,1,1]; group {0,2} together: a then obs differs
        S = h.System(3, [(1, 1, 2)])
        obs = [0, 1, 0]
        ok, w = h.key_classes_agree(S, obs, "final_key", group=[0, 1, 0])
        self.assertFalse(ok); self.assertEqual(w, {"states": [0, 2], "word": [0]})
        # adverse control: group=None reproduces 0.1.0 behaviour (group by obs itself)
        self.assertEqual(h.key_classes_agree(S, obs, "final_key"), h.key_classes_agree(S, obs, "final_key", group=obs))
        self.assertEqual(h.coarsest_partition(S, obs), ([[0], [1], [2]], 1))
        # independent agreement: refinement blocks == classes of exhaustive word equivalence (|w| <= n^2)
        from itertools import product
        T = list(product((0, 1, 2, None), repeat=3))
        import random
        rng = random.Random(11)
        for _ in range(300):
            S = h.System(3, [rng.choice(T), rng.choice(T)])
            ob = [rng.randrange(2) for _ in range(3)]
            blocks, _r = h.coarsest_partition(S, ob)
            for a in range(3):
                for b in range(3):
                    same = any(a in B and b in B for B in blocks)
                    self.assertEqual(same, h.words_agree(S, ob, a, b, "final_key", 9)[0], (S.moves, ob, a, b))

class Relations(unittest.TestCase):
    def test_two_closures_agree(self):
        import random
        rng = random.Random(1)
        for _ in range(200):
            n = rng.randrange(1, 6)
            R = {(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(0, 8))}
            self.assertEqual(rel.refl_trans_closure_sets(R, range(n)), rel.refl_trans_closure_bits(R, n))

    def test_determined_by(self):
        self.assertEqual(rel.determined_by({1: "a", 2: "a"}, {1: 0, 2: 1}), (False, (1, 2)))


class Bank(unittest.TestCase):
    def test_synthetic_workflow(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"
            bank.init_synthetic(wd)
            pr = {"prereg_id": "P1", "claim": "synthetic", "scope": "test", "candidate_sha256": "b" * 64,
                  "counterexample_criterion": "test", "kind": "evaluation", "batch_id": "SYN-B1", "seed": "s1",
                  "commission": "CL01-TEST", "role": "lead", "participant_id": "lead-1", "purpose": "test",
                  "rule": {"slots": [{"name": "w", "where": {"domains": ["water"]}}, {"name": "f", "where": {"domains": ["fire"]}}]}}
            (Path(td) / "p.json").write_text(json.dumps(pr))
            bank.preregister(wd, Path(td) / "p.json")
            with self.assertRaises(SystemExit):
                bank.preregister(wd, Path(td) / "p.json")      # no replacement of a registration
            r = bank.select(wd, "P1")
            self.assertEqual(r["exit"], 0, r["stderr"])
            pr2 = dict(pr, prereg_id="P2", kind="discovery", batch_id="SYN-B2")
            (Path(td) / "p2.json").write_text(json.dumps(pr2))
            bank.preregister(wd, Path(td) / "p2.json")
            with self.assertRaises(SystemExit):
                bank.select(wd, "P2")                           # discovery refused without label
            o = bank.open_batch(wd, "SYN-B1")
            self.assertEqual(o["exit"], 0)
            self.assertNotIn("Synthetic situation", json.dumps(json.loads((wd / "LEDGER.json").read_text())))
            self.assertEqual(bank.close_batch(wd, "SYN-B1", "completed")["exit"], 0)
            st = bank.status(wd)
            self.assertTrue(st["original_unchanged"] and st["chain_ok"] and st["ok"])
            # mutation of the frozen original is detected
            p = wd / "original" / "cases" / "collection.json"
            p.chmod(0o644); p.write_text(p.read_text() + " ")
            self.assertFalse(bank.status(wd)["original_unchanged"])

    def test_original_sampler_tests(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"
            bank.init_synthetic(wd)
            self.assertEqual(bank.selftest(wd)["exit"], 0)


class BankTarget(unittest.TestCase):
    """CascadeLab 1.20.1: which bank an everyday command acts on. The "server" is a loopback listener that counts the
    requests it gets and refuses them; no test here contacts the real one."""

    def setUp(self):
        import http.server
        import threading
        self.requests = requests = []

        class Refuse(http.server.BaseHTTPRequestHandler):
            def do_POST(self):
                requests.append(self.path)
                self.rfile.read(int(self.headers.get("Content-Length", 0)))
                body = b'{"ok": false, "error": "dummy server"}'
                self.send_response(403)
                self.send_header("Content-Length", str(len(body)))
                self.end_headers()
                self.wfile.write(body)

            def log_message(self, *a):
                pass

        self.srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Refuse)
        self.addCleanup(self.srv.server_close)
        self.addCleanup(self.srv.shutdown)
        threading.Thread(target=self.srv.serve_forever, daemon=True).start()
        td = tempfile.TemporaryDirectory()
        self.addCleanup(td.cleanup)
        self.td = Path(td.name)
        self.wd = self.td / "wd"
        bank.init_synthetic(self.wd, n_cases=30)
        self.e = env.tool_env()
        self.e.pop("CASCADELAB_BANK_WD", None)
        self.e.update(CASCADE_LAB_URL=f"http://127.0.0.1:{self.srv.server_port}", CASCADE_LAB_TOKEN="dummy",
                      no_proxy="*", NO_PROXY="*")               # straight to the listener, never through a proxy

    def cli(self, *args, **extra):
        return subprocess.run([sys.executable, "-I", "-B", str(ROOT / "bin" / "cascadelab"), "bank", *args],
                              capture_output=True, text=True, env={**self.e, **extra}, input="")

    def test_server_variables_alone_use_the_server(self):
        p = self.cli("status")                                  # also shows that the listener sees a request
        self.assertEqual((p.returncode, self.requests), (3, ["/api/v1/bank_status"]), p.stderr)
        self.assertIn("dummy server", p.stderr)

    def test_both_configured_is_refused_before_any_request(self):
        ledger = (self.wd / "LEDGER.json").read_bytes()
        case = self.td / "case.json"
        case.write_text('{"original": "A made-up situation. A question? Observed: x."}')
        for wd in (str(self.wd), ""):                           # empty: `CASCADELAB_BANK_WD=$UNSET cascadelab …`
            for args in (["add", str(case)], ["seal", "--commission", "DEMO", "--claim", "c"],
                         ["find", "synthetic", "--commission", "DEMO"], ["draw", "families", "1"],
                         ["exposure"], ["status"]):
                with self.subTest(wd=bool(wd), command=args[0]):
                    p = self.cli(*args, CASCADELAB_BANK_WD=wd)
                    self.assertEqual((p.returncode, p.stdout), (3, ""), p.stderr)
                    self.assertIn("two banks configured", p.stderr)
        self.assertEqual(self.requests, [])
        self.assertEqual((self.wd / "LEDGER.json").read_bytes(), ledger)

    def test_local_directory_alone_is_used(self):
        for k in SERVER_VARS:
            self.e.pop(k)
        p = self.cli("status", CASCADELAB_BANK_WD=str(self.wd))
        self.assertEqual((p.returncode, self.requests), (0, []), p.stderr)

    def test_the_local_bank_keeps_no_remarks(self):
        """Reasons, uses and problems are words of fixed lists, a case has the fields the service takes, and a leftover word
        is refused, so that what somebody thought of a case has nowhere to go; the ledger is unmoved by a refusal."""
        for k in SERVER_VARS:
            self.e.pop(k)
        self.e["CASCADELAB_BANK_WD"] = str(self.wd)
        i = json.loads((self.wd / "working" / "collection.json").read_text())["cases"][0]["id"]
        said, com = "REMARK what I think of it", ("--commission", "DEMO")
        case = self.td / "case.json"
        case.write_text(json.dumps({"original": "A situation. A question? Observed: x.", "notes": said}))
        before = (self.wd / "LEDGER.json").read_bytes()
        for args in (["open", i, *com, "--reason", said], ["note", i, *com, "--use", said], ["note", i, *com, "--use", "teaching", "--reference", said],
                     ["flag", i, said], ["flag", i, "wording", said], ["retire", i, "--reason", said], ["draw", "families", "1", "--purpose", said],
                     ["find", "synthetic", *com, "--purpose", said], ["add", str(case)], ["amend", "draw-1", said]):
            with self.subTest(args[0]):
                p = self.cli(*args)
                self.assertEqual((p.returncode, p.stdout), (3, ""), p.stderr)
        self.assertEqual((self.wd / "LEDGER.json").read_bytes(), before)
        case.write_text('{"original": "A situation. A question? Observed: x."}')
        answers = self.td / "answers.json"
        answers.write_text('{"q1": "Five."}')
        for args in (["open", i, *com, "--reason", "comparison"], ["note", i, *com, "--use", "teaching", "--reference", "abc123"],
                     ["flag", i, "wording", "--field", "original"], ["find", "synthetic", *com], ["add", str(case), "--developed-for", "Cascade.A"],
                     ["draw", "families", "1", *com, "--request-id", "draw-0001"], ["answers", "draw-0001", str(answers)],
                     ["amend", "draw-0001", "--question", "q1", "--answer", "Six."], ["retire", i, "--reason", "duplicate"]):
            with self.subTest(args[0]):
                p = self.cli(*args)
                self.assertEqual(p.returncode, 0, p.stderr)
        self.assertNotIn("REMARK", "".join(p.read_text(errors="ignore") for p in self.wd.rglob("*") if p.is_file()))

    def test_documented_examples_stay_local_with_the_server_configured(self):
        """The index's bank examples, verbatim, as someone would paste them where the server variables are set."""
        from cascadelab.registry import CAPABILITIES
        shim = self.td / "bin"
        shim.mkdir()
        (shim / "cascadelab").write_text(f"#!/bin/sh\nexec {sys.executable} -I -B {ROOT / 'bin' / 'cascadelab'} \"$@\"\n")
        (shim / "cascadelab").chmod(0o755)
        self.e["PATH"] = str(shim) + os.pathsep + self.e.get("PATH", "")
        examples = {c["id"]: c for c in CAPABILITIES if "cascadelab bank " in (c.get("example") or "")}
        self.assertLessEqual({"bank-living", "bank-shelf", "bank-sealed"}, set(examples))
        for i, c in examples.items():
            with self.subTest(example=i):
                p = subprocess.run(c["example"], shell=True, cwd=self.td, capture_output=True, text=True, env=self.e)
                self.assertEqual(p.returncode, 0, p.stderr[-500:])
                self.assertIn(c["expect"], p.stdout)
        self.assertEqual(self.requests, [])


class LivingBank(unittest.TestCase):
    """CascadeLab 1.1: the living bank keeps IDs, families, wording and exposure while the collection grows."""

    def setUp(self):
        from cascadelab.bank import living, portable
        self.L, self.P = living, portable
        self.td = tempfile.TemporaryDirectory(); self.wd = Path(self.td.name) / "wd"
        bank.init_synthetic(self.wd, n_cases=30)

    def tearDown(self):
        self.td.cleanup()

    def coll(self):
        return {c["id"]: c for c in json.loads((self.wd / "working" / "collection.json").read_text())["cases"]}

    def test_add_sibling_correction_optional_field(self):
        before = self.coll()
        a = self.L.add(self.wd, {"original": "New situation. Question? Observed: X.", "domains": ["d"]}, "t")
        b = self.L.add(self.wd, {"original": "Sibling.", "family": a["family"], "brand_new_field": [1, 2]}, "t")
        c = self.L.add(self.wd, {"original": "Better wording.", "corrects": a["id"]}, "t")
        after = self.coll()
        for k, v in before.items():          # nothing existing is rewritten (only exposure history may grow)
            self.assertEqual({x: y for x, y in v.items() if x not in ("usage_notes", "opened_outside_batches")},
                             {x: y for x, y in after[k].items() if x not in ("usage_notes", "opened_outside_batches")})
        self.assertEqual((b["kind"], b["family"]), ("sibling", a["family"]))
        self.assertEqual((c["kind"], after[c["id"]]["corrects"]), ("correction", a["id"]))
        self.assertNotIn("brand_new_field", after[a["id"]])     # optional fields are not backfilled
        self.assertTrue(after[a["id"]]["opened_outside_batches"])  # authoring is exposure
        with self.assertRaises(SystemExit):
            self.L.add(self.wd, {"original": "x", "id": "FORCED"}, "t")
        with self.assertRaises(SystemExit):
            self.L.add(self.wd, {"original": "x", "family": "no-such-family"}, "t")

    def test_open_records_exact_view_and_excludes_family(self):
        # 1.2.0: the opening's exclusion is scoped to its participant and commission (was global in 1.1.0)
        r = self.L.open_case(self.wd, "SYN-3", "t", "regression", "T")
        shown = json.loads((self.wd / next(e for e in bank._ledger(self.wd)["events"]
                                           if e["event"] == "open_case")["shown_file"]).read_text())
        self.assertEqual(shown["original"], r["case"]["original"])
        fam = self.coll()["SYN-3"]["family"]
        self.assertIn(fam, bank.excluded_for(bank.state(bank._ledger(self.wd)), "t", "T"))
        d = self.L.draw(self.wd, "lb-draw-0001", 3, "t", "T", "test")
        self.assertNotIn(fam, d["provenance"]["families"])

    def test_reopening_an_unchanged_case_keeps_the_stored_view(self):
        # 1.14.1: the shown file is content-named and read-only; a second opening rewrote it (PermissionError for
        # the service account; root, which ignores the mode, hid the defect in these tests)
        self.L.open_case(self.wd, "SYN-3", "t", "regression", "T")
        opens = lambda: [e for e in bank._ledger(self.wd)["events"] if e["event"] == "open_case"]
        f = self.wd / opens()[0]["shown_file"]
        before = (f.stat().st_mtime_ns, f.stat().st_ino, f.stat().st_mode)
        time.sleep(0.01)
        r = self.L.open_case(self.wd, "SYN-3", "u", "rereading", "T")
        self.assertEqual(len(opens()), 2)
        self.assertEqual(opens()[1]["shown_file"], opens()[0]["shown_file"])
        self.assertEqual((f.stat().st_mtime_ns, f.stat().st_ino, f.stat().st_mode), before)
        self.assertEqual(json.loads(f.read_text())["original"], r["case"]["original"])

    def test_retire_flag_note_exposure(self):
        a = self.L.add(self.wd, {"original": "To retire."}, "t")
        c = self.L.add(self.wd, {"original": "Its correction.", "corrects": a["id"]}, "t")
        self.assertEqual(sorted(self.L.retire(self.wd, a["id"], "t", "flawed")["retired"]), sorted([a["id"], c["id"]]))
        self.L.flag(self.wd, "SYN-5", "t", "premise unclear")
        self.L.note_use(self.wd, "SYN-6", "t", "MathTest99", "seen elsewhere")
        ex = self.L.exposure(self.wd, [a["id"], "SYN-5", "SYN-6"])["cases"]
        self.assertFalse(ex[a["id"]]["drawable"]); self.assertEqual(len(ex["SYN-5"]["flags"]), 1)
        self.assertGreaterEqual(ex["SYN-6"]["known_uses"], 1)
        self.L.open_case(self.wd, a["id"], "t", "earlier investigation", "T")  # retired stays openable
        self.assertTrue(bank.verify_chain(bank._ledger(self.wd))["ok"])
        self.assertEqual(bank._run_sampler(self.wd, "validate")["exit"], 0)

    def test_snapshot_carries_added_cases(self):
        self.L.add(self.wd, {"original": "Added after the frozen original."}, "t")
        self.L.retire(self.wd, "SYN-2", "t", "test")
        snap, prot = Path(self.td.name) / "s.json", Path(self.td.name) / "prot"
        self.P.export(self.wd, snap, prot)
        with self.assertRaises(SystemExit):
            self.P.validate_snapshot(snap)                   # added narratives travel only with protected artifacts
        self.assertTrue(self.P.validate_snapshot(snap, protected=prot)["ok"])


class SealedClaims(unittest.TestCase):
    """CascadeLab 1.2.0: the bank holds sealed claims; answers precede the unsealing, by construction and in the
    ledger, through export, restore and reconciliation."""

    def setUp(self):
        from cascadelab.bank import living, portable, sealed
        self.L, self.P, self.S = living, portable, sealed
        self.td = tempfile.TemporaryDirectory(); self.root = Path(self.td.name); self.wd = self.root / "wd"
        bank.init_synthetic(self.wd, n_cases=40)

    def tearDown(self):
        self.td.cleanup()

    def events(self, wd=None, kind=None):
        return [e for e in bank._ledger(wd or self.wd)["events"] if kind is None or e["event"] == kind]

    def sealed_draw(self, rid, seal_id, who="reader-1", com="C-SEAL", wd=None, n=2):
        return self.L.draw(wd or self.wd, rid, n, who, com, "blind reading", seal_id=seal_id)

    def test_seal_returns_no_claim_and_ledger_has_salted_digest_only(self):
        claim = "Every bearer in the report is placed exactly once."
        r = self.S.seal(self.wd, "C-SEAL", claim, "lead-1")
        self.assertNotIn("claim", r)
        self.assertNotIn(claim, json.dumps(r))
        led = (self.wd / "LEDGER.json").read_text()
        self.assertNotIn(claim, led)                                       # never in the ledger
        self.assertNotIn(hashlib.sha256(claim.encode()).hexdigest(), led)  # not even its plain digest
        e = self.events(kind="seal")[0]
        self.assertEqual((e["sealed_by"], e["commission"]), ("lead-1", "C-SEAL"))
        stored = self.wd / e["stored"]
        self.assertEqual(json.loads(stored.read_text())["claim"], claim)
        self.assertEqual(stat.S_IMODE(stored.stat().st_mode) & 0o222, 0)  # read-only
        # a retried seal (same id, same claim) finds the first; a different claim under that id is refused
        sid = self.S.seal_id_for("req-seal-0001")
        self.S.seal(self.wd, "C-SEAL", claim, "lead-1", seal_id=sid)
        self.assertTrue(self.S.seal(self.wd, "C-SEAL", claim, "lead-1", seal_id=sid)["replayed"])
        with self.assertRaises(SystemExit):
            self.S.seal(self.wd, "C-SEAL", "another claim", "lead-1", seal_id=sid)

    def test_sealer_cannot_answer_and_closed_draws_take_no_answers(self):
        """Engineering to-dos, item 2 (adopted with 1.2.0): the sealer has seen the claim, so its answers are not blind;
        answers come before a draw is closed."""
        sid = self.S.seal(self.wd, "C-SEAL", "Claim S.", "lead-1")["seal_id"]
        self.sealed_draw("req-seal-s001", sid, who="reader-1")
        with self.assertRaises(SystemExit) as c:
            self.S.register_answers(self.wd, "req-seal-s001", {"q1": "a"}, "lead-1")
        self.assertIn("sealed the claim", str(c.exception))
        self.S.register_answers(self.wd, "req-seal-s001", {"q1": "a"}, "reader-1")      # a blind reader may
        self.L.draw(self.wd, "req-plain-c01", 1, "reader-2", "C-SEAL", "plain reading")
        bank.close_batch(self.wd, "req-plain-c01", "completed", "reader-2")
        with self.assertRaises(SystemExit) as c:
            self.S.register_answers(self.wd, "req-plain-c01", {"q1": "late"}, "reader-2")
        self.assertIn("was closed", str(c.exception))

    def test_unseal_before_answers_is_refused_then_order_is_recorded(self):
        sid = self.S.seal(self.wd, "C-SEAL", "Claim A.", "lead-1")["seal_id"]
        d = self.sealed_draw("sealed-a-0001", sid)
        self.assertEqual(d["provenance"]["seal_id"], sid)
        pre = json.loads((self.wd / "prereg" / "sealed-a-0001.json").read_text())
        self.assertNotIn("Claim A", json.dumps(pre))                       # the preregistration holds no claim
        with self.assertRaises(SystemExit) as cm:
            self.S.unseal(self.wd, sid, "sealed-a-0001", "lead-1")
        self.assertIn("request_id", str(cm.exception))
        self.assertEqual(self.events(kind="unseal"), [])                   # a refusal records no unsealing
        a = self.S.register_answers(self.wd, "sealed-a-0001", {"q1": "it establishes X"}, "reader-1")
        u = self.S.unseal(self.wd, sid, "sealed-a-0001", "lead-1")
        self.assertEqual(u["claim"], "Claim A.")
        self.assertEqual(self.S.digest(u["nonce"], u["claim"]), u["claim_digest"])   # anyone can check it now
        self.assertLess(a["seq"], u["seq"])
        o = self.S.seal_order(bank._ledger(self.wd), "sealed-a-0001")
        self.assertTrue(o["order"].startswith("ok"), o)
        steps = [x["step"] for x in o["sequence"]]
        self.assertEqual(steps[:4], ["sealed", "draw_registered", "answers_registered", "unsealed (for sealed-a-0001)"])

    def test_answers_are_immutable_and_amendments_append(self):
        sid = self.S.seal(self.wd, "C-SEAL", "Claim B.", "lead-1")["seal_id"]
        self.sealed_draw("sealed-b-0001", sid)
        a = self.S.register_answers(self.wd, "sealed-b-0001", ["one", "two"], "reader-1")
        self.assertTrue(self.S.register_answers(self.wd, "sealed-b-0001", ["one", "two"], "reader-1")["replayed"])
        with self.assertRaises(SystemExit) as cm:
            self.S.register_answers(self.wd, "sealed-b-0001", ["one", "CHANGED"], "reader-1")
        self.assertIn("immutable", str(cm.exception))
        stored = self.wd / self.events(kind="answers")[0]["stored"]
        before = stored.read_bytes()
        m1 = self.S.amend(self.wd, "sealed-b-0001", "second thoughts on q2", "reader-1")
        self.assertFalse(m1["after_unsealing"])
        self.S.unseal(self.wd, sid, "sealed-b-0001", "lead-1")
        m2 = self.S.amend(self.wd, "sealed-b-0001", "after reading the claim", "reader-1")
        self.assertTrue(m2["after_unsealing"])
        self.assertEqual(stored.read_bytes(), before)                     # the answers never change
        self.assertEqual(hashlib.sha256(before).hexdigest(), a["answers_sha256"])
        self.assertEqual(len(self.events(kind="answers")), 1)
        self.assertEqual(len(self.events(kind="amend")), 2)
        with self.assertRaises(SystemExit):                               # nothing to amend without answers
            self.S.amend(self.wd, "no-such-draw", "x", "reader-1")

    def test_every_tied_draw_must_answer_and_a_spent_seal_ties_no_more(self):
        sid = self.S.seal(self.wd, "C-SEAL", "Claim C.", "lead-1")["seal_id"]
        self.sealed_draw("sealed-c-0001", sid, "reader-1")
        self.sealed_draw("sealed-c-0002", sid, "reader-2")
        self.S.register_answers(self.wd, "sealed-c-0001", "r1 answers", "reader-1")
        with self.assertRaises(SystemExit) as cm:
            self.S.unseal(self.wd, sid, "sealed-c-0001", "lead-1")
        self.assertIn("sealed-c-0002", str(cm.exception))
        self.S.register_answers(self.wd, "sealed-c-0002", "r2 answers", "reader-2")
        self.S.unseal(self.wd, sid, "sealed-c-0001", "lead-1")
        with self.assertRaises(SystemExit) as cm:
            self.sealed_draw("sealed-c-0003", sid, "reader-3")
        self.assertIn("seal_id", str(cm.exception))
        with self.assertRaises(SystemExit) as cm:                         # not tied -> refused
            self.S.unseal(self.wd, sid, "no-such-draw", "lead-1")
        self.assertIn("request_id", str(cm.exception))
        other = self.S.seal(self.wd, "C-SEAL", "Claim D.", "lead-1")["seal_id"]
        with self.assertRaises(SystemExit) as cm:                         # a seal belongs to its commission
            self.sealed_draw("sealed-c-0004", other, com="C-OTHER")
        self.assertIn("commission", str(cm.exception))
        with self.assertRaises(SystemExit) as cm:
            self.L.draw(self.wd, "sealed-c-0005", 2, "r", "C-SEAL", "x", seal_id=other, claim="visible claim")
        self.assertIn("claim", str(cm.exception))
        for rid in ("sealed-c-0001", "sealed-c-0002"):
            self.assertTrue(self.S.seal_order(bank._ledger(self.wd), rid)["order"].startswith("ok"))

    def test_order_survives_export_restore_and_validation(self):
        sid = self.S.seal(self.wd, "C-SEAL", "Claim E.", "lead-1")["seal_id"]
        self.sealed_draw("sealed-e-0001", sid)
        self.S.register_answers(self.wd, "sealed-e-0001", {"q": "a"}, "reader-1")
        self.S.unseal(self.wd, sid, "sealed-e-0001", "lead-1")
        self.S.amend(self.wd, "sealed-e-0001", "note", "reader-1")
        want = self.S.seal_order(bank._ledger(self.wd), "sealed-e-0001")
        snap, prot = self.root / "s.json", self.root / "prot"
        self.P.export(self.wd, snap, prot, handoff=True)
        kinds = {x["kind"] for x in json.loads(snap.read_text())["protected"]}
        self.assertTrue({"sealed_claim", "answers", "amendment"} <= kinds)
        self.assertTrue(self.P.validate_snapshot(snap, protected=prot)["ok"])
        nwd = self.root / "restored"
        self.P.restore(snap, nwd, protected=prot)
        got = self.S.seal_order(bank._ledger(nwd), "sealed-e-0001")
        self.assertEqual(got["order"], want["order"])
        self.assertEqual(got["sequence"], want["sequence"])
        self.assertTrue(bank.verify_chain(bank._ledger(nwd))["ok"])
        self.assertEqual(self.S.unseal(nwd, sid, "sealed-e-0001", "lead-2")["claim"], "Claim E.")  # claim restored

    def test_order_survives_reconciliation_and_a_violation_is_reported(self):
        sid = self.S.seal(self.wd, "C-SEAL", "Claim F.", "lead-1")["seal_id"]
        snap, prot = self.root / "base.json", self.root / "prot"
        self.P.export(self.wd, snap, prot)
        bwd = self.root / "branch"
        self.P.restore(snap, bwd, branch="readers", protected=prot)
        # the branch reads blind and answers; main sees nothing of it yet
        self.sealed_draw("sealed-f-branch", sid, "reader-b", wd=bwd)
        self.S.register_answers(bwd, "sealed-f-branch", "branch answers", "reader-b")
        bsnap = self.root / "branch.json"
        self.P.export(bwd, bsnap)
        self.P.reconcile(self.wd, bsnap)
        o = self.S.seal_order(bank._ledger(self.wd), "sealed-f-branch")
        self.assertEqual(o["order"], "answers registered; claim still sealed")
        self.S.unseal(self.wd, sid, "sealed-f-branch", "lead-1")           # answers visible through the reconcile
        o = self.S.seal_order(bank._ledger(self.wd), "sealed-f-branch")
        self.assertTrue(o["order"].startswith("ok"), o)
        self.assertGreater(len(o["sequence"][2]["position"]), 1)          # answers placed at the reconcile
        # an isolated branch that answers only after main unsealed: the ledger says so after reconciliation
        sid2 = self.S.seal(self.wd, "C-SEAL", "Claim G.", "lead-1")["seal_id"]
        snap2, prot2 = self.root / "base2.json", self.root / "prot2"
        self.P.export(self.wd, snap2, prot2)
        b2 = self.root / "branch2"
        self.P.restore(snap2, b2, branch="late", protected=prot2)
        self.sealed_draw("sealed-g-main", sid2, "reader-m")
        self.S.register_answers(self.wd, "sealed-g-main", "main answers", "reader-m")
        self.S.unseal(self.wd, sid2, "sealed-g-main", "lead-1")
        self.sealed_draw("sealed-g-late", sid2, "reader-l", wd=b2)
        self.S.register_answers(b2, "sealed-g-late", "late answers", "reader-l")
        s2 = self.root / "late.json"
        self.P.export(b2, s2)
        self.P.reconcile(self.wd, s2)
        o = self.S.seal_order(bank._ledger(self.wd), "sealed-g-late")
        self.assertTrue(o["order"].startswith("VIOLATED"), o)
        self.assertTrue(self.S.seal_order(bank._ledger(self.wd), "sealed-g-main")["order"].startswith("ok"))


class ReferenceShelf(unittest.TestCase):
    """CascadeLab 1.2.0: bank_find, scoped reference exclusions and exposure kinds."""

    def setUp(self):
        from cascadelab.bank import living, portable, shelf
        self.L, self.P, self.F = living, portable, shelf
        self.td = tempfile.TemporaryDirectory(); self.root = Path(self.td.name); self.wd = self.root / "wd"
        bank.init_synthetic(self.wd, n_cases=40)

    def tearDown(self):
        self.td.cleanup()

    def coll(self):
        return json.loads((self.wd / "working" / "collection.json").read_text())

    def fam(self, cid):
        return next(c["family"] for c in self.coll()["cases"] if c["id"] == cid)

    def rule_excluded(self, rid):
        return set(json.loads((self.wd / "working" / f"rule_{rid}.json").read_text())["evaluation"]["usage_review"]
                   ["excluded_families"])

    def test_owner_rule_scope_participant_and_commission(self):
        f = self.fam("SYN-6")
        self.L.open_case(self.wd, "SYN-6", "p", "reference", "C-1")
        self.L.draw(self.wd, "scope-p-c1", 2, "p", "C-1", "eval")
        self.L.draw(self.wd, "scope-q-c1", 2, "q", "C-1", "eval")
        self.L.draw(self.wd, "scope-p-c2", 2, "p", "C-2", "eval")
        self.assertIn(f, self.rule_excluded("scope-p-c1"))        # the one who looked, in that commission
        self.assertNotIn(f, self.rule_excluded("scope-q-c1"))     # someone else, same commission
        self.assertNotIn(f, self.rule_excluded("scope-p-c2"))     # the one who looked, another commission
        s = bank.state(bank._ledger(self.wd))
        self.assertNotIn(f, s["excluded"])                        # never global
        self.assertTrue(any(e["event"] == "open_case" and e["family"] == f for e in bank._ledger(self.wd)["events"]))
        sel = next(e for e in bank._ledger(self.wd)["events"] if e["event"] == "select" and e["batch"] == "scope-p-c1")
        self.assertIn(f, sel["scoped_excluded_families"])

    def test_authoring_and_outside_use_exclude_nothing(self):
        a = self.L.add(self.wd, {"original": "Authored. Question?"}, "author", )
        self.L.note_use(self.wd, "SYN-8", "p", "C-1", "seen elsewhere")
        s = bank.state(bank._ledger(self.wd))
        self.assertNotIn(a["family"], s["excluded"])                             # 1.2.1: authoring excludes nothing
        self.assertNotIn(a["family"], bank.excluded_for(s, "author", "C-1"))     # not even for its author
        self.assertEqual(self.L.exposure(self.wd, [a["id"]])["cases"][a["id"]]["exposure_by_kind"]["global"], [])
        self.assertNotIn(self.fam("SYN-8"), s["excluded"])                       # 1.2.1: noted, never excluded
        self.assertNotIn(self.fam("SYN-8"), bank.excluded_for(s, "p", "C-1"))   # not even for the one who noted it
        ex = self.L.exposure(self.wd, ["SYN-8"])["cases"]["SYN-8"]
        self.assertEqual(ex["exposure_by_kind"]["noted"][0]["commission"], "C-1")
        self.assertEqual(ex["exposure_by_kind"]["global"], [])

    def test_commission_required_on_open_and_find(self):
        with self.assertRaises(SystemExit) as cm:
            self.L.open_case(self.wd, "SYN-3", "p", "rereading")
        self.assertIn("commission", str(cm.exception))
        with self.assertRaises(SystemExit) as cm:
            self.F.find(self.wd, "synthetic", None, "p", "why")
        self.assertIn("commission", str(cm.exception))
        with self.assertRaises(SystemExit) as cm:
            self.F.find(self.wd, "a an", "C-1", "p", "why")
        self.assertIn("topic", str(cm.exception))

    def test_find_hides_holdouts_and_reserved_and_says_nothing_about_them(self):
        d = self.L.draw(self.wd, "holdout-0001", 3, "lead", "C-H", "evaluation in progress")
        held = set(d["provenance"]["families"])
        held_cases = {c["id"] for c in self.coll()["cases"] if c["family"] in held}
        r = self.F.find(self.wd, "synthetic situation", "C-1", "p", "think with", limit=25)
        got = {x["family"] for x in r["results"]}
        self.assertFalse(got & held)
        raw = json.dumps(r)
        for cid in held_cases:                                   # no ID, family or text of a held family
            self.assertNotIn(f'"{cid}"', raw)
            orig = next(c["original"] for c in self.coll()["cases"] if c["id"] == cid)
            self.assertNotIn(orig + '"', raw)
        self.assertEqual(set(r), {"topic", "terms", "results", "seq", "excluded_from", "next"})  # no hidden counts
        # a topic matching only a held case returns nothing, and says nothing more
        only = sorted(held_cases)[0]
        r2 = self.F.find(self.wd, f"situation {only.split('-')[1]}", "C-1", "p", "probe")
        self.assertNotIn(only, json.dumps(r2))
        bank.close_batch(self.wd, "holdout-0001", "completed", "lead")      # closed -> back on the shelf
        r3 = self.F.find(self.wd, "synthetic situation", "C-1", "p2", "think with", limit=25)
        self.assertTrue({x["family"] for x in r3["results"]} & held)

    def test_find_descriptions_come_from_the_case_alone_and_retired_or_superseded_are_off_the_shelf(self):
        a = self.L.add(self.wd, {"original": "Gutter overflow at the rear. Does it reach the footing? Observed: stain.",
                                 "domains": ["water"]}, "author")
        b = self.L.add(self.wd, {"original": "Gutter overflow, corrected wording. Does it reach the footing?",
                                 "corrects": a["id"]}, "author")
        c = self.L.add(self.wd, {"original": "Gutter retired example. Anything?"}, "author")
        self.L.retire(self.wd, c["id"], "author", "flawed")
        r = self.F.find(self.wd, "gutter footing", "C-1", "p", "reference")
        ids = [x["case_id"] for x in r["results"]]
        self.assertEqual(ids, [b["id"]])
        self.assertEqual(r["results"][0]["description"], "Gutter overflow, corrected wording.")

    def test_find_is_recorded_and_its_results_count_as_looked_at(self):
        r = self.F.find(self.wd, "synthetic situation", "C-1", "p", "reference", limit=3)
        fams = {x["family"] for x in r["results"]}
        e = [x for x in bank._ledger(self.wd)["events"] if x["event"] == "find"][-1]
        self.assertEqual((e["participant_id"], e["commission"]), ("p", "C-1"))
        self.assertNotIn("synthetic situation", json.dumps(e) + (self.wd / e["shown_file"]).read_text())      # what was asked for is not kept
        self.assertEqual(bank.sha_bytes((self.wd / e["shown_file"]).read_bytes()), e["shown_sha256"])
        s = bank.state(bank._ledger(self.wd))
        self.assertEqual(s["scoped"][("p", "C-1")], fams)
        self.assertFalse(fams & s["excluded"])
        r0 = self.F.find(self.wd, "zzzunmatched", "C-1", "p", "nothing")      # an empty search is recorded too
        self.assertEqual(r0["results"], [])
        self.assertEqual([x["event"] for x in bank._ledger(self.wd)["events"]][-1], "find")

    def test_exposure_distinguishes_reference_evaluation_and_global(self):
        self.L.open_case(self.wd, "SYN-1", "p", "reference", "C-1")
        self.L.note_use(self.wd, "SYN-2", "p", "C-1", "outside")
        d = self.L.draw(self.wd, "expo-0001", 2, "q", "C-2", "eval")
        drawn = d["provenance"]["selected_case_ids"][0]
        ex = self.L.exposure(self.wd, ["SYN-1", "SYN-2", drawn])["cases"]
        self.assertEqual(ex["SYN-1"]["exposure_by_kind"]["reference"][0]["commission"], "C-1")
        self.assertEqual(ex["SYN-1"]["exposure_by_kind"]["evaluation"], [])
        self.assertEqual(ex["SYN-2"]["exposure_by_kind"]["noted"][0]["how"], "outside use (excludes nothing)")
        self.assertEqual(ex["SYN-2"]["exposure_by_kind"]["global"], [])
        self.assertEqual(ex[drawn]["exposure_by_kind"]["evaluation"][0]["batch"], "expo-0001")
        self.assertEqual(ex[drawn]["exposure_by_kind"]["evaluation"][0]["commission"], "C-2")

    def test_scoped_exclusion_survives_restore_and_reconcile(self):
        snap, prot = self.root / "s.json", self.root / "prot"
        self.P.export(self.wd, snap, prot)
        bwd = self.root / "branch"
        self.P.restore(snap, bwd, branch="ref", protected=prot)
        self.L.open_case(bwd, "SYN-9", "p", "reference", "C-1")
        f = self.fam("SYN-9")
        bs = self.root / "b.json"
        self.P.export(bwd, bs)
        self.P.reconcile(self.wd, bs)
        s = bank.state(bank._ledger(self.wd))
        self.assertIn(f, bank.excluded_for(s, "p", "C-1"))
        self.assertNotIn(f, bank.excluded_for(s, "q", "C-1"))
        self.assertNotIn(f, bank.excluded_for(s, "p", "C-2"))
        hs, hp = self.root / "h.json", self.root / "hp"
        self.P.export(self.wd, hs, hp, handoff=True)
        nwd = self.root / "next"
        self.P.restore(hs, nwd, protected=hp)
        self.assertEqual(bank.state(bank._ledger(nwd))["scoped"], s["scoped"])


class Casebooks(unittest.TestCase):
    """CascadeLab 1.13.0: casebooks over the one bank; casebook draws by the casebook sampler;
    random reading that is not an examination; authoring that records its origin."""

    def setUp(self):
        from cascadelab.bank import living, shelf, casebooks
        self.L, self.F, self.CB = living, shelf, casebooks
        self.td = tempfile.TemporaryDirectory(); self.root = Path(self.td.name); self.wd = self.root / "wd"
        bank.init_synthetic(self.wd, n_cases=40)
        self.CB.define(self.wd, "measurement", "curator", "conversation", "Measurement and inquiry",
                       "Readings, instruments and the questions they can and cannot settle.",
                       sketches=["A reading that two mechanisms could produce."])
        self.members = [f"syn-family-{i}" for i in range(0, 20, 2)]          # 10 of the 20 families
        self.CB.assign(self.wd, "measurement", [{"family": f, "note": f"why {f} belongs"} for f in self.members],
                       "curator", "conversation")

    def tearDown(self):
        self.td.cleanup()

    def events(self, kind):
        return [e for e in bank._ledger(self.wd)["events"] if e["event"] == kind]

    def coll(self):
        return json.loads((self.wd / "working" / "collection.json").read_text())

    def test_catalogue_is_metadata_only(self):
        c = self.CB.catalogue(self.wd)
        raw = json.dumps(c)
        self.assertEqual([b["id"] for b in c["casebooks"]], ["(whole bank)", "measurement"])
        m = c["casebooks"][1]
        self.assertEqual((m["families"], m["current_families"]), (10, 10))
        self.assertEqual(m["sketches"], ["A reading that two mechanisms could produce."])
        self.assertNotIn("Synthetic situation", raw)                      # no case text
        self.assertNotIn("syn-family-", raw)                              # no family names
        self.assertNotIn("why syn", raw)                                  # no member notes
        self.assertEqual(self.events("find") + self.events("open_case"), [])  # reading it records nothing

    def test_casebook_draw_stays_in_the_casebook_and_is_reconstructible(self):
        d = self.L.draw(self.wd, "cb-draw-0001", 3, "lead", "C-1", "explore measurement", casebook="measurement")
        fams = set(d["provenance"]["families"])
        self.assertTrue(fams <= set(self.members))
        self.assertEqual(d["provenance"]["casebook"], "measurement")
        sel = next(e for e in self.events("select") if e["batch"] == "cb-draw-0001")
        self.assertEqual(sel["casebook"], "measurement")
        self.assertEqual(sel["sampler_sha256"], bank.BANK_CASEBOOK_SAMPLER_SHA256)
        rule = json.loads((self.wd / "working" / "rule_cb-draw-0001.json").read_text())
        self.assertEqual(rule["population"]["families"], sorted(self.members))      # the draw carries its population
        snap = self.wd / self.events("casebook")[-1]["stored"]                       # and the definition it came from
        self.assertEqual(bank.sha_bytes(snap.read_bytes()), rule["population"]["definition_sha256"])
        b = next(x for x in self.coll()["batches"] if x["id"] == "cb-draw-0001")
        self.assertEqual(b["algorithm"], "sha256-family-matching-v5-casebook-claim-specific")
        self.assertEqual(bank._run_sampler(self.wd, "validate")["exit"], 0)          # the original still validates
        self.assertEqual(bank.close_batch(self.wd, "cb-draw-0001", "completed", "lead")["exit"], 0)
        s = bank.state(bank._ledger(self.wd))
        self.assertTrue(fams <= bank.draw_excluded_for(s, "C-1"))                  # used in its line of work, as any
        self.assertFalse(fams & bank.draw_excluded_for(s, "C-2"))                  # draw (1.17.0), not elsewhere
        self.assertTrue(bank.verify_chain(bank._ledger(self.wd))["ok"])

    def test_broad_draws_are_unchanged(self):
        d = self.L.draw(self.wd, "broad-0001", 3, "lead", "C-1", "whole bank")
        self.assertIsNone(d["provenance"]["casebook"])
        b = next(x for x in self.coll()["batches"] if x["id"] == "broad-0001")
        self.assertEqual(b["algorithm"], "sha256-family-matching-v4-claim-specific")
        self.assertNotIn("sampler_sha256", next(e for e in self.events("select") if e["batch"] == "broad-0001"))

    def test_casebook_change_does_not_alter_an_earlier_draw(self):
        self.L.draw(self.wd, "cb-draw-0002", 2, "lead", "C-1", "before", casebook="measurement")
        self.CB.unassign(self.wd, "measurement", self.members[:5], "curator", "conversation", "on reflection")
        rule = json.loads((self.wd / "working" / "rule_cb-draw-0002.json").read_text())
        self.assertEqual(rule["population"]["families"], sorted(self.members))
        self.assertEqual(len(self.CB.current(self.wd)[0]["casebooks"]["measurement"]["members"]), 5)
        self.assertEqual(bank._run_sampler(self.wd, "validate")["exit"], 0)

    def test_random_reading_is_not_an_examination(self):
        r = self.F.find(self.wd, None, "C-1", "p", "something to think with", limit=4, casebook="measurement",
                        read=True, nonce="n1")
        fams = [x["family"] for x in r["results"]]
        self.assertEqual(len(fams), 4)
        self.assertEqual(len(set(fams)), 4)                                  # one case per family
        self.assertTrue(set(fams) <= set(self.members))
        self.assertTrue(all(x["original"].startswith("Synthetic situation") for x in r["results"]))
        self.assertTrue(all(x["casebooks"][0]["note"].startswith("why ") for x in r["results"]))
        s = bank.state(bank._ledger(self.wd))
        self.assertFalse(set(fams) & s["excluded"])                          # nothing spent for anyone
        self.assertEqual(s["scoped"][("p", "C-1")], set(fams))              # only the reader, in that commission
        again = self.F.find(self.wd, None, "C-1", "p", "again", limit=4, casebook="measurement", nonce="n1")
        self.assertEqual([x["family"] for x in again["results"]], fams)     # the nonce makes a retry repeatable
        whole = self.F.find(self.wd, None, "C-1", "p", "whole bank", limit=3, nonce="w1")   # whole bank, at random
        self.assertEqual((whole["mode"], len(whole["results"])), ("random", 3))
        with self.assertRaises(SystemExit):
            self.F.find(self.wd, None, "C-1", "p", "offset belongs to surveys", offset=3)

    def test_survey_positions_never_shift_while_the_bank_changes(self):
        from cascadelab.bank import surveys as SV
        SV.start(self.wd, "survey-one", "lead", "conversation")
        start_families = {c["family"] for c in self.coll()["cases"]}
        seen, after_hold, held, off, k = [], [], set(), 0, 0
        while off is not None:
            r = self.F.find(self.wd, None, "C-1", f"reader-{k}", "survey", limit=4, survey="survey-one", offset=off)
            seen += sorted({x["family"] for x in r["results"]})
            if held:
                after_hold += [x["family"] for x in r["results"]]
            off, k = r["next_offset"], k + 1
            if k == 2:                                  # authoring proceeds alongside the survey
                for i in range(5):
                    self.L.add(self.wd, {"original": f"Added during survey {i}. Q?"}, "author")
            if k == 3:                                  # an examination holds some families
                held = set(self.L.draw(self.wd, "hold-00001", 3, "lead", "C-H", "examination")["provenance"]["families"])
        self.assertEqual(len(seen), len(set(seen)))                       # nothing read twice
        self.assertFalse(set(after_hold) & held)                          # once held, deferred: never shown
        st = SV.status(self.wd, "survey-one")
        self.assertEqual(st["added_since"], 5)
        bank.close_batch(self.wd, "hold-00001", "completed", "lead")      # released: remaining picks them up
        r = self.F.find(self.wd, None, "C-1", "mop-up", "survey", limit=25, survey="survey-one", remaining=True)
        seen += sorted({x["family"] for x in r["results"]})
        self.assertEqual(set(seen), start_families)                       # every starting family, exactly once
        self.assertEqual(len(seen), len(set(seen)))
        ext = SV.extend(self.wd, "survey-one", "lead", "conversation")
        self.assertEqual((ext["appended"], ext["first_new_offset"]), (5, len(start_families)))
        r = self.F.find(self.wd, None, "C-1", "late", "survey", limit=25, survey="survey-one", offset=len(start_families))
        self.assertEqual(len({x["family"] for x in r["results"]}), 5)    # the additions, at the end
        self.assertEqual(SV.status(self.wd, "survey-one")["uncovered"], 0)

    def test_survey_shows_every_variant(self):
        from cascadelab.bank import surveys as SV
        SV.start(self.wd, "survey-two", "lead", "conversation", casebook="measurement")
        r = self.F.find(self.wd, None, "C-1", "p", "variants", limit=25, survey="survey-two", read=True)
        by = {}
        for x in r["results"]:
            by.setdefault(x["family"], []).append(x["case_id"])
        coll = self.coll()["cases"]
        for f, ids in by.items():
            self.assertEqual(sorted(ids), sorted(c["id"] for c in coll if c["family"] == f))
        self.assertEqual(set(by), set(self.members))
        one = self.F.find(self.wd, None, "C-1", "q", "one each", limit=3, casebook="measurement", nonce="v1")
        self.assertTrue(all(x["family_variants"] == 2 for x in one["results"]))   # the count says there is more

    def test_invalid_placement_creates_nothing_and_a_retry_never_duplicates(self):
        n0 = len(self.coll()["cases"])
        with self.assertRaises(SystemExit):
            self.L.add(self.wd, {"original": "Two gauges. Q?"}, "a", casebooks={"measurement": "n" * 2000},
                       request_id="add-req-0001")
        self.assertEqual(len(self.coll()["cases"]), n0)                  # refused before anything was saved
        real = self.CB.assign
        calls = {"n": 0}

        def flaky(*a, **k):                                              # the placement step fails once
            calls["n"] += 1
            if calls["n"] == 1:
                raise SystemExit("simulated interruption")
            return real(*a, **k)
        self.CB.assign = flaky
        try:
            with self.assertRaises(SystemExit):
                self.L.add(self.wd, {"original": "Two gauges. Q?"}, "a", casebooks={"measurement": "why"},
                           request_id="add-req-0002")
            again = self.L.add(self.wd, {"original": "Two gauges. Q?"}, "a", casebooks={"measurement": "why"},
                               request_id="add-req-0002")
        finally:
            self.CB.assign = real
        self.assertEqual(len(self.coll()["cases"]), n0 + 1)              # one case, not two
        self.assertTrue(again["completed_earlier_attempt"])
        self.assertIn(again["family"], self.CB.members(self.wd, "measurement")[0])
        opens = [e for e in self.events("open_case") if e["case_id"] == again["id"]]
        self.assertEqual(len(opens), 1)                                  # one authoring record

    def test_stratification_skips_values_the_selection_would_exclude(self):
        for i in range(4):                                               # a domain made only of authored cases
            self.L.add(self.wd, {"original": f"Metrology {i}. Q?", "domains": ["metrology"]}, "lead",
                       commission="C-A", claim_record="2026-12-08-x-claim")
        for k in range(4):                                               # (each draw spends 3 of ~20 families)
            d = self.L.draw(self.wd, f"strat-{k:04d}", 3, f"critic-{k}", "C-B", "examine",
                            claim_record="2026-12-08-x-claim")
            self.assertNotIn("metrology", json.dumps(d["provenance"]["strategy"]))
        self.assertEqual([e for e in self.events("select") if e.get("exit") != 0], [])   # no refused selections

    def test_notes_never_reach_a_reader_packet(self):
        d = self.L.draw(self.wd, "cb-draw-0003", 3, "lead", "C-1", "packet", casebook="measurement")
        self.assertNotIn("why syn", json.dumps(d["packet"]))
        self.assertNotIn("Measurement and inquiry", json.dumps(d["packet"]))

    def test_authored_cases_carry_their_origin_and_cannot_test_their_own_claim(self):
        a = self.L.add(self.wd, {"original": "Two meters disagree on one wall. Which reading answers the question?",
                                 "domains": ["water"]}, "lead", commission="C-A",
                       developed_for="question-relative uncertainty", claim_record="2026-12-08-moisture-claim",
                       casebooks={"measurement": "a reading that cannot settle the question asked"})
        self.assertEqual(a["casebooks"], ["measurement"])
        f = a["family"]
        self.assertNotIn("developed_for", json.dumps(self.coll()["cases"][-1]))     # origin is in the ledger only
        s = bank.state(bank._ledger(self.wd))
        self.assertIn(f, bank.authored_for(s, claim_record="2026-12-08-moisture-claim"))
        self.assertIn(f, bank.authored_for(s, participant_id="lead", commission="C-A"))
        self.assertNotIn(f, bank.authored_for(s, participant_id="lead", commission="C-B"))
        n = len(self.CB.members(self.wd, "measurement")[0])
        d1 = self.L.draw(self.wd, "auth-same-claim", n - 1, "critic", "C-B", "test the claim", casebook="measurement",
                         claim_record="2026-12-08-moisture-claim")
        self.assertNotIn(f, d1["provenance"]["families"])
        sel = next(e for e in self.events("select") if e["batch"] == "auth-same-claim")
        self.assertEqual(sel["authored_excluded_families"], [f])

    def test_a_case_developed_for_several_claims_is_evidence_for_none(self):
        a = self.L.add(self.wd, {"original": "Two gauges disagree. Question?"}, "lead", commission="C-A",
                       developed_for=["2026-12-08-x-claim", "2026-12-08-y-claim"])
        self.assertTrue(a["developed_for_recorded"])
        s = bank.state(bank._ledger(self.wd))
        self.assertTrue(all(a["family"] in bank.authored_for(s, claim_record=c) for c in ("2026-12-08-x-claim", "2026-12-08-y-claim")))
        self.assertNotIn(a["family"], bank.authored_for(s, claim_record="2026-12-08-z-claim"))
        with self.assertRaises(SystemExit):
            self.L.add(self.wd, {"original": "Another. Question?"}, "lead", developed_for=[])

    def test_authored_origin_is_shown_when_drawn_elsewhere(self):
        a = self.L.add(self.wd, {"original": "An authored case. Question?", "domains": ["air"]}, "lead",
                       commission="C-A", developed_for="a claim", casebooks=["measurement"])
        fams = set(self.CB.members(self.wd, "measurement")[0])
        d = self.L.draw(self.wd, "auth-elsewhere", len(fams), "critic", "C-B", "all of it", casebook="measurement")
        self.assertIn(a["family"], d["provenance"]["families"])
        o = [x for x in d["provenance"]["authored_in_bank"] if x["family"] == a["family"]]
        self.assertEqual((o[0]["commission"], o[0]["developed_for"]), ("C-A", "a claim"))
        self.assertTrue(d["provenance"]["authored_note"])

    def test_a_crash_before_the_add_case_event_never_duplicates_on_retry(self):
        import os, subprocess
        n0 = len(self.coll()["cases"])
        code = ("import sys; sys.path.insert(0, %r); from cascadelab.bank import living as L; "
                "L.add(%r, {'original': 'Crash case. Q?'}, 'a', commission='C-A', developed_for='a claim', "
                "request_id='add-crash-01')") % (str(Path(bank.__file__).resolve().parents[2]), str(self.wd))
        env = dict(os.environ, CASCADELAB_TEST_CRASH_AFTER_SAMPLER="add_case")
        p = subprocess.run([sys.executable, "-I", "-B", "-c", code], env=env, capture_output=True, text=True)
        self.assertEqual(p.returncode, 77, p.stderr[-500:])                # died between creation and its event
        self.assertEqual(len(self.coll()["cases"]), n0 + 1)
        again = self.L.add(self.wd, {"original": "Crash case. Q?"}, "a", commission="C-A", developed_for="a claim",
                           request_id="add-crash-01")
        self.assertEqual(len(self.coll()["cases"]), n0 + 1)                # the retry completed it; no second case
        self.assertTrue(again["completed_earlier_attempt"])
        s = bank.state(bank._ledger(self.wd))
        self.assertEqual(s["authored"][again["family"]][0]["developed_for"], "a claim")   # origin recorded

    def test_population_documents_are_readable_and_historical(self):     # 1.14.1
        import os
        orig = self.wd / "original"
        os.chmod(orig, 0o755)
        (orig / "docs").mkdir()
        (orig / "docs" / "POPULATION_GUIDE.md").write_text("# Guide\n" + "line\n" * 20000)
        (orig / "FREEZE_NOTES.txt").write_text("frozen 18 Nov\n")
        (orig / "blob.bin").write_bytes(b"\xff\xfe\x00")
        (orig / "link.md").symlink_to(orig / "FREEZE_NOTES.txt")
        c = self.CB.catalogue(self.wd)["population_documents"]
        self.assertEqual(c["status"], "historical")
        self.assertIn("docs/POPULATION_GUIDE.md", c["members"])
        self.assertNotIn("cases/collection.json", c["members"])         # the population is read through find
        self.assertNotIn("link.md", c["members"])                       # symlinks are not followed
        d = self.CB.documents(self.wd)
        self.assertEqual(d["source"]["archive_sha256"], bank._ledger(self.wd)["archive_sha256"])
        self.assertIn("not current operating guidance", d["note"])
        row = {r["path"]: r for r in d["members"]}
        self.assertFalse(row["blob.bin"]["text"])
        r = self.CB.document(self.wd, "FREEZE_NOTES.txt")
        self.assertEqual((r["text"], r["next_start_line"]), ("frozen 18 Nov\n", None))
        self.assertEqual(r["sha256"], row["FREEZE_NOTES.txt"]["sha256"])
        g = self.CB.document(self.wd, "docs/POPULATION_GUIDE.md")
        self.assertLessEqual(len(g["text"]), self.CB.DOC_CHARS)
        g2 = self.CB.document(self.wd, "docs/POPULATION_GUIDE.md", g["next_start_line"])
        self.assertEqual(g2["from_line"], g["to_line"] + 1)
        (orig / "wide.txt").write_text("x" * (self.CB.DOC_CHARS + 5) + "\nend\n")
        w = self.CB.document(self.wd, "wide.txt")
        self.assertEqual((len(w["text"]), w["truncated_line"], w["next_start_line"]), (self.CB.DOC_CHARS, 1, 2))
        for bad in ("cases/collection.json", "../LEDGER.json", "link.md", "blob.bin", "nope.md"):
            with self.assertRaises(SystemExit):
                self.CB.document(self.wd, bad)
        self.assertEqual(self.events("find") + self.events("open_case"), [])  # reading them records nothing

    def test_casebooks_survive_export_and_restore(self):
        from cascadelab.bank import portable, surveys as SV
        SV.start(self.wd, "survey-export", "lead", "conversation")
        self.L.draw(self.wd, "cb-draw-0004", 2, "lead", "C-1", "before export", casebook="measurement")
        snap, prot = self.root / "s.json", self.root / "prot"
        portable.export(self.wd, snap, prot, handoff=True)       # as the backup drill's restore would
        rwd = self.root / "restored"
        portable.restore(snap, rwd, protected=prot)
        self.assertEqual(self.CB.current(rwd)[1], self.CB.current(self.wd)[1])
        self.assertEqual(bank.close_batch(rwd, "cb-draw-0004", "completed", "lead")["exit"], 0)
        self.assertEqual(self.CB.catalogue(rwd)["casebooks"][1]["families"], 10)
        self.assertEqual(SV.status(rwd, "survey-export")["order_sha256"], SV.status(self.wd, "survey-export")["order_sha256"])
        self.F.find(rwd, None, "C-1", "p", "after restore", limit=3, survey="survey-export")

    def test_refusals(self):
        with self.assertRaises(SystemExit):
            self.L.draw(self.wd, "cb-none-0001", 2, "lead", "C-1", "x", casebook="no-such-book")
        with self.assertRaises(SystemExit):
            self.CB.define(self.wd, "Bad ID", "c", "conversation", "t", "d")
        with self.assertRaises(SystemExit):
            self.CB.assign(self.wd, "measurement", [{"family": "no-such-family"}], "c", "conversation")
        with self.assertRaises(SystemExit):
            self.L.add(self.wd, {"original": "x"}, "a", casebooks=["no-such-book"])
        self.assertEqual(len([c for c in self.coll()["cases"] if c["original"] == "x"]), 0)  # refused before saving



class CasebookGuardsAndPooling(unittest.TestCase):
    """CascadeLab 1.15.0: a revision must name the revision it replaces;
    casebooks can be retired (merged_into); whole-bank draws pool small fields into one 'other fields' slot;
    bank_add reports domain values outside the vocabulary."""

    def setUp(self):
        from cascadelab.bank import living, casebooks
        self.L, self.CB = living, casebooks
        self.td = tempfile.TemporaryDirectory(); self.wd = Path(self.td.name) / "wd"
        bank.init_synthetic(self.wd, n_cases=40)
        self.CB.define(self.wd, "measurement", "curator", "conversation", "Measurement", "Readings.")
        self.CB.define(self.wd, "states", "curator", "conversation", "States", "What a state is.")
        self.CB.assign(self.wd, "measurement", [{"family": "syn-family-0"}], "curator", "conversation")
        self.CB.assign(self.wd, "states", [{"family": "syn-family-1"}], "curator", "conversation")

    def tearDown(self):
        self.td.cleanup()

    def book(self, cid):
        return next(b for b in self.CB.catalogue(self.wd)["casebooks"] if b["id"] == cid)

    def test_revision_needs_the_current_revision(self):
        rev = self.book("measurement")["revision"]
        with self.assertRaisesRegex(SystemExit, "expected_revision"):        # names none: refused, nothing changes
            self.CB.define(self.wd, "measurement", "b", "C", description="Someone else's words.")
        with self.assertRaisesRegex(SystemExit, "expected_revision"):        # names a stale one: refused
            self.CB.define(self.wd, "measurement", "b", "C", description="x", expected_revision="000000000000")
        self.assertEqual(self.book("measurement")["description"], "Readings.")
        r = self.CB.define(self.wd, "measurement", "a", "C", description="Readings, revised.", expected_revision=rev)
        self.assertNotEqual(r["revision"], rev)
        self.assertEqual(self.book("measurement")["revision"], r["revision"])
        with self.assertRaisesRegex(SystemExit, "now at revision"):          # the second writer saw the old one
            self.CB.define(self.wd, "measurement", "b", "C", description="Overwrite.", expected_revision=rev)
        with self.assertRaisesRegex(SystemExit, "no casebook"):              # creating takes no revision
            self.CB.define(self.wd, "fresh", "a", "C", "T", "D", expected_revision=rev)
        # assigning members does not change the revision (it describes the casebook, not its membership)
        self.CB.assign(self.wd, "measurement", [{"family": "syn-family-2"}], "a", "C")
        self.assertEqual(self.book("measurement")["revision"], r["revision"])

    def test_retire_merged_into(self):
        rev = self.book("states")["revision"]
        with self.assertRaisesRegex(SystemExit, "expected_revision"):
            self.CB.retire(self.wd, "states", "a", "C", "merged")
        with self.assertRaisesRegex(SystemExit, "no casebook"):
            self.CB.retire(self.wd, "states", "a", "C", "merged", merged_into="nowhere", expected_revision=rev)
        r = self.CB.retire(self.wd, "states", "a", "C", "merged into measurement", merged_into="measurement",
                           expected_revision=rev)
        self.assertEqual((r["action"], r["merged_into"], r["members_at_retirement"]), ("retire", "measurement", 1))
        c = self.CB.catalogue(self.wd)
        self.assertNotIn("states", [b["id"] for b in c["casebooks"]])
        self.assertEqual([(x["id"], x["merged_into"]) for x in c["retired"]], [("states", "measurement")])
        for call in (lambda: self.CB.members(self.wd, "states"),
                     lambda: self.CB.assign(self.wd, "states", [{"family": "syn-family-3"}], "a", "C"),
                     lambda: self.CB.unassign(self.wd, "states", ["syn-family-1"], "a", "C", "why"),
                     lambda: self.CB.define(self.wd, "states", "a", "C", description="back", expected_revision=rev),
                     lambda: self.CB.define(self.wd, "states", "a", "C", "Again", "Reuse the id"),
                     lambda: self.CB.check_placement(self.wd, ["states"]),
                     lambda: self.L.draw(self.wd, "retired-draw-01", 1, "lead", "C", "p", casebook="states")):
            with self.assertRaisesRegex(SystemExit, "retired"):
                call()
        self.assertEqual(self.CB.membership(self.wd, ["syn-family-1"]), {})
        # the definition in force before retirement is still in its snapshot
        ev = [e for e in bank._ledger(self.wd)["events"] if e["event"] == "casebook"]
        before = json.loads((self.wd / ev[-2]["stored"]).read_text())
        self.assertIn("syn-family-1", before["casebooks"]["states"]["members"])

    def add_small_fields(self):
        for d in ("metrology", "metrology", "archives", "archives"):
            self.L.add(self.wd, {"original": f"A {d} situation. Question?", "domains": [d]}, "author", "C-auth")

    def test_pooling_rule(self):
        self.add_small_fields()
        r = bank.rule_template(self.wd, families=4, seed="q", pool_below=5)
        self.assertEqual(r["pooling"]["pooled_values"], ["archives", "metrology"])
        self.assertEqual((r["pooling"]["pooled_families"], r["pooling"]["own_slot_values"]), (4, 3))
        wheres = sorted(tuple(s["where"]["domains"]) for s in r["slots"])
        self.assertIn(("archives", "metrology"), wheres)                   # all four values: the pool takes one
        self.assertTrue(any(s["name"].endswith("other-fields") for s in r["slots"]))
        self.assertEqual(r, bank.rule_template(self.wd, families=4, seed="q", pool_below=5))   # deterministic
        unpooled = bank.rule_template(self.wd, families=5, seed="q", pool_below=5)   # pooling would leave 4 < 5
        self.assertEqual(unpooled["pooling"]["pooled_values"], [])
        self.assertIn("not_applied", unpooled["pooling"])
        self.assertEqual(len({tuple(s["where"]["domains"]) for s in unpooled["slots"]}), 5)
        self.assertNotIn("pooling", bank.rule_template(self.wd, families=4, seed="q"))        # off unless asked

    def test_whole_bank_draw_records_pooling_and_casebook_draw_pools_too(self):
        self.add_small_fields()
        old = self.L.POOL_BELOW
        self.L.POOL_BELOW = 5
        try:
            d = self.L.draw(self.wd, "pool-draw-0001", 4, "lead", "C-1", "whole bank")
        finally:
            self.L.POOL_BELOW = old
        p = d["provenance"]
        self.assertEqual(p["pooling"]["pooled_values"], ["archives", "metrology"])
        self.assertIn("pooled into one 'other fields' slot", p["strategy"])
        rule = json.loads((self.wd / "working" / "rule_pool-draw-0001.json").read_text())
        self.assertEqual(rule["pooling"], p["pooling"])                    # the rule alone reproduces the draw
        self.assertEqual(len(set(p["families"])), 4)
        self.CB.assign(self.wd, "measurement", [{"family": f"syn-family-{i}"} for i in range(10, 16)], "c", "C")
        c = self.L.draw(self.wd, "pool-draw-0002", 2, "lead", "C-2", "casebook", casebook="measurement")
        # 1.16.0: casebook draws pool too; every field of this small casebook is under 20, so
        # pooling would leave too few values and the rule records that it was not applied
        self.assertIn("not_applied", c["provenance"]["pooling"])

    def test_add_reports_domains_outside_the_vocabulary(self):
        a = self.L.add(self.wd, {"original": "Ink and parchment. Q?", "domains": ["historical-inquiry", "archives"]},
                       "author", "C-auth")
        self.assertEqual(a["domains_outside_vocabulary"], ["historical-inquiry"])
        b = self.L.add(self.wd, {"original": "A pipette chain. Q?", "domains": ["metrology"]}, "author", "C-auth")
        self.assertNotIn("domains_outside_vocabulary", b)


class SettingsAndSplits(unittest.TestCase):
    """CascadeLab 1.16.0: a case's setting (residential or other) follows from its domains unless
    it states one, and a draw may name a setting; a split (#327) moves a variant into a family of its own that
    carries all of the old family's exposure."""

    def setUp(self):
        from cascadelab.bank import living, casebooks
        self.L, self.CB = living, casebooks
        self.td = tempfile.TemporaryDirectory(); self.wd = Path(self.td.name) / "wd"
        bank.init_synthetic(self.wd, n_cases=40)       # domains: fire (a house trade), water and air (not)

    def tearDown(self):
        self.td.cleanup()

    def test_setting_of(self):
        so = self.L.setting_of
        self.assertEqual(so({"domains": ["plumbing", "fire"]}), "residential")
        self.assertEqual(so({"domains": ["plumbing", "health"]}), "other")
        self.assertEqual(so({"domains": ["metrology"]}), "other")
        self.assertIsNone(so({"original": "no labels"}))
        self.assertEqual(so({"domains": ["HVAC"], "setting": "other"}), "other")      # a stated setting decides
        with self.assertRaisesRegex(SystemExit, "setting"):
            self.L.add(self.wd, {"original": "x. Q?", "domains": ["fire"], "setting": "office"}, "a", "C")

    def test_draw_within_a_setting(self):
        cases = self.L._cases(self.wd)
        res = self.L.families_in_setting(cases, "residential")
        oth = self.L.families_in_setting(cases, "other")
        self.assertTrue(res and oth)
        d = self.L.draw(self.wd, "setting-draw-01", 2, "lead", "C-1", "residential only", setting="residential")
        self.assertTrue(set(d["provenance"]["families"]) <= res)
        self.assertEqual(d["provenance"]["setting"], "residential")
        rule = json.loads((self.wd / "working" / "rule_setting-draw-01.json").read_text())
        self.assertEqual((rule["population"]["setting"], set(rule["population"]["families"])), ("residential", res))
        self.assertNotIn("casebook", rule["population"])
        e = self.L.draw(self.wd, "setting-draw-02", 2, "lead", "C-1", "other only", setting="other")
        self.assertTrue(set(e["provenance"]["families"]) <= oth)
        # within a casebook: the intersection
        self.CB.define(self.wd, "mixed", "c", "C", "Mixed", "Both settings.")
        self.CB.assign(self.wd, "mixed", [{"family": f"syn-family-{i}"} for i in range(20)], "c", "C")
        f = self.L.draw(self.wd, "setting-draw-03", 1, "lead", "C-2", "other in mixed", casebook="mixed",
                        setting="other")
        rule = json.loads((self.wd / "working" / "rule_setting-draw-03.json").read_text())
        self.assertEqual(rule["population"]["casebook"], "mixed")
        self.assertTrue(set(rule["population"]["families"]) <= oth)
        self.assertTrue(set(f["provenance"]["families"]) <= oth)
        with self.assertRaisesRegex(SystemExit, "setting"):
            self.L.draw(self.wd, "setting-draw-04", 1, "lead", "C-1", "p", setting="office")
        sp = next(b for b in self.CB.catalogue(self.wd)["casebooks"] if b["id"] == "(whole bank)")["spread"]
        self.assertEqual(set(sp["setting"]), {"residential", "other"})
        self.assertEqual(sp["setting"]["residential"], len(res))

    def split_target(self):
        cases = self.L._cases(self.wd)
        fam = "syn-family-7"
        cid = sorted(c["id"] for c in cases.values() if c["family"] == fam)[0]
        return fam, cid

    def test_split_carries_exposure(self):
        fam, cid = self.split_target()
        self.L.open_case(self.wd, cid, "reader", "reference", commission="C-read")     # scoped exposure
        r = self.L.add(self.wd, {"original": "The variant, on its own. Q?", "domains": ["fire"], "split_of": cid},
                       "author", "C-auth", request_id="split-req-0001")
        new_fam = r["family"]
        self.assertNotEqual(new_fam, fam)
        self.assertEqual((r["kind"], r["split_of"], r["family_from"]), ("split", cid, fam))
        cases = self.L._cases(self.wd)
        self.assertEqual(cases[cid]["use"], "retired")
        self.assertNotIn("split_of", cases[r["id"]])             # recorded in the ledger, not in the case
        s = bank.state(bank._ledger(self.wd))
        self.assertIn((fam, new_fam), s["splits"])
        self.assertIn(new_fam, bank.excluded_for(s, "reader", "C-read"))     # the reader's exclusion carries over
        self.assertNotIn(new_fam, bank.excluded_for(s, "someone", "C-read"))
        rows = bank.rule_template(self.wd, families=1, seed="x", participant_id="reader", commission="C-read")
        self.assertLessEqual(1, rows["lab_rule_template"]["eligible_families"])
        x = self.L.exposure(self.wd, [r["id"]])["cases"][r["id"]]
        self.assertEqual(x["carries_exposure_of_families"], [fam])
        # a retry of the same request completes nothing twice
        again = self.L.add(self.wd, {"original": "The variant, on its own. Q?", "domains": ["fire"], "split_of": cid},
                           "author", "C-auth", request_id="split-req-0001")
        self.assertEqual((again["id"], again["family"], again.get("completed_earlier_attempt")), (r["id"], new_fam, True))
        self.assertEqual(sum(1 for e in bank._ledger(self.wd)["events"] if e["event"] == "retire"), 1)

    def test_split_of_a_drawn_family_stays_excluded(self):
        d = self.L.draw(self.wd, "split-draw-01", 1, "lead", "C-1", "spend one family")
        fam = d["provenance"]["families"][0]
        cases = self.L._cases(self.wd)
        cid = next(c["id"] for c in cases.values() if c["family"] == fam)
        r = self.L.add(self.wd, {"original": "Moved variant. Q?", "domains": ["air"], "split_of": cid}, "a", "C-auth")
        s = bank.state(bank._ledger(self.wd))
        self.assertIn(r["family"], bank.draw_excluded_for(s, "C-2"))   # the draw is open: held for everyone
        from cascadelab.bank import shelf
        shelved, _ = shelf.eligible_families(self.wd, bank._ledger(self.wd))
        self.assertNotIn(r["family"], shelved)                    # held off the shelf with its unclosed draw
        sp = self.L.add(self.wd, {"original": "Split again. Q?", "domains": ["air"], "split_of": r["id"]}, "a", "C-auth")
        s = bank.state(bank._ledger(self.wd))
        self.assertIn(sp["family"], bank.draw_excluded_for(s, "C-2"))  # transitively
        self.assertEqual(bank.close_batch(self.wd, "split-draw-01", "completed", "lead")["exit"], 0)
        s = bank.state(bank._ledger(self.wd))
        self.assertIn(sp["family"], bank.draw_excluded_for(s, "C-1"))  # closed: still used in its line of work
        self.assertNotIn(sp["family"], bank.draw_excluded_for(s, "C-2"))
        self.assertEqual(self.L.exposure(self.wd, [sp["id"]])["cases"][sp["id"]]["carries_exposure_of_families"],
                         [r["family"], fam])

    def test_split_refusals(self):
        fam, cid = self.split_target()
        for case, msg in (({"original": "x. Q?", "split_of": cid, "family": fam}, "omit"),
                          ({"original": "x. Q?", "split_of": "NOPE-1"}, "no case"),
                          ({"original": "x. Q?", "split_of": 7}, "split_of")):
            with self.assertRaisesRegex(SystemExit, msg):
                self.L.add(self.wd, case, "a", "C")
        self.L.add(self.wd, {"original": "corrected. Q?", "corrects": cid}, "a", "C")
        with self.assertRaisesRegex(SystemExit, "corrected"):
            self.L.add(self.wd, {"original": "x. Q?", "split_of": cid}, "a", "C")
        self.L.retire(self.wd, cid, "a", "withdrawn")
        other = sorted(c["id"] for c in self.L._cases(self.wd).values() if c["family"] == fam and c.get("corrects"))[0]
        with self.assertRaisesRegex(SystemExit, "retired"):
            self.L.add(self.wd, {"original": "x. Q?", "split_of": other}, "a", "C")


class DrawsMarkNotSpend(unittest.TestCase):
    """CascadeLab 1.17.0 (a used case is marked, not disabled). A drawn family is excluded from
    later draws only in the same line of work, for the same claim record, or while its draw is open."""

    def setUp(self):
        from cascadelab.bank import living
        self.L = living
        self.td = tempfile.TemporaryDirectory(); self.wd = Path(self.td.name) / "wd"
        bank.init_synthetic(self.wd, n_cases=40)

    def tearDown(self):
        self.td.cleanup()

    def drawn(self, rid, commission, line=None, claim_record=None, close=True):
        d = self.L.draw(self.wd, rid, 2, "lead", commission, "test", commission_line=line, claim_record=claim_record)
        if close:
            self.assertEqual(bank.close_batch(self.wd, rid, "completed", "lead")["exit"], 0)
        return set(d["provenance"]["families"])

    def s(self):
        return bank.fill_draw_claims(self.wd, bank.state(bank._ledger(self.wd)))

    def test_other_commissions_may_draw_again_and_see_the_earlier_use(self):
        fams = self.drawn("mark-0001", "C-1")
        s = self.s()
        self.assertFalse(fams & s["excluded"])                               # nothing is spent for everyone
        self.assertTrue(fams <= bank.excluded_for(s, "anyone", "C-1"))       # its own commission: still used
        self.assertFalse(fams & bank.excluded_for(s, "lead", "C-2"))         # another commission: drawable
        rule = bank.rule_template(self.wd, families=1, label="domains", seed="x", participant_id="lead",
                                  commission="C-2")
        self.assertEqual(rule["lab_rule_template"]["eligible_families"],
                         bank.rule_template(self.wd, families=1, label="domains", seed="x", participant_id="other",
                                            commission="C-9")["lab_rule_template"]["eligible_families"])
        self.drawn("mark-0002", "C-2")
        sel = next(e for e in bank._ledger(self.wd)["events"] if e["event"] == "select" and e["batch"] == "mark-0002")
        self.assertEqual(set(sel["earlier_drawn_families_drawable"]), fams)  # provenance records the earlier use
        rule = json.loads((self.wd / "working" / "rule_mark-0002.json").read_text())
        self.assertFalse(fams & set(rule["evaluation"]["usage_review"]["excluded_families"]))   # and they were eligible
        self.assertIn("left drawable", rule["evaluation"]["usage_review"]["basis"])
        x = self.L.exposure(self.wd, sorted(fams)[:1])
        self.assertIn("not spent", x["exposure_kinds"]["evaluation"])

    def test_open_draw_is_held_for_everyone(self):
        fams = self.drawn("mark-0003", "C-1", close=False)
        self.assertTrue(fams <= bank.draw_excluded_for(self.s(), "C-2"))
        self.assertEqual(bank._run_sampler(self.wd, "validate")["exit"], 0)

    def test_line_of_work_both_ways(self):
        fams = self.drawn("mark-0004", "C-1")
        self.assertTrue(fams <= bank.draw_excluded_for(self.s(), "C-3", ["C-3", "C-1"]))    # C-3 continues C-1
        later = self.drawn("mark-0005", "C-4", ["C-4", "C-1"])
        self.assertTrue(later <= bank.draw_excluded_for(self.s(), "C-1"))                   # and back to C-1
        self.assertFalse(later & bank.draw_excluded_for(self.s(), "C-3", ["C-3", "C-1"]))   # siblings: independent
        pre = next(e for e in bank._ledger(self.wd)["events"] if e["event"] == "preregister"
                   and e["prereg_id"] == "mark-0005")
        self.assertEqual(pre["commission_line"], ["C-4", "C-1"])
        with self.assertRaisesRegex(SystemExit, "commission_line"):
            self.L.draw(self.wd, "mark-0006", 1, "lead", "C-5", "x", commission_line=["C-1"])

    def test_same_claim_record_across_commissions(self):
        rec = "2026-12-09-some-claim"
        fams = self.drawn("mark-0007", "C-1", claim_record=rec)
        self.assertTrue(fams <= bank.draw_excluded_for(self.s(), "C-8", claim_record=rec))
        self.assertFalse(fams & bank.draw_excluded_for(self.s(), "C-8", claim_record="2026-12-09-other"))
        s = bank.state(bank._ledger(self.wd))                     # a pre-1.17.0 event without the claim record:
        s["draws"]["mark-0007"]["claim_record"] = None             # read from the stored preregistration
        self.assertTrue(fams <= bank.draw_excluded_for(bank.fill_draw_claims(self.wd, s), "C-8", claim_record=rec))
        s = bank.state(bank._ledger(self.wd))                     # unreadable: fail closed, never released
        s["draws"]["mark-0007"].update(claim_record=None, stored="prereg/missing.json")
        self.assertTrue(fams <= bank.draw_excluded_for(bank.fill_draw_claims(self.wd, s), "C-9"))


class ClaimsFollowTheLean(unittest.TestCase):
    """CascadeLab 1.20.0: a claim is a Lean declaration at a digest, compared through a resolver; a
    seal binds it privately; applications are recorded against it and read under the shelf's rules. Synthetic bank."""
    D = "a" * 32
    OLD, NEW, OTHER = f"Old.name@{D}", f"New.name@{D}", f"New.other@{'b' * 32}"

    class Moves:
        """Old.name is now New.name; Lost.* cannot be followed."""
        at = {"Old.name": "New.name", "New.name": "New.name", "Merged.away": "New.name", "New.other": "New.other"}
        digests = {"statement": "a" * 32, "closure": "c", "gloss": "g"}

        def resolve(self, name, digests=None):
            n = self.at.get(name)
            return {"status": "identity", "now": {"name": n, "statement": "same", "digests": dict(self.digests)}} if n \
                else {"status": "unresolved", "why": "not in the table"}

        def same(self, a, b):
            x, y = self.at.get(a["name"]), self.at.get(b["name"])
            return x == y if x and y else None

    def setUp(self):
        from cascadelab.bank import applications, claims, living, sealed
        self.A, self.C, self.L, self.S = applications, claims, living, sealed
        self.td = tempfile.TemporaryDirectory(); self.wd = Path(self.td.name) / "wd"
        bank.init_synthetic(self.wd, n_cases=60)
        self.C.use(self.Moves())

    def tearDown(self):
        self.C.use(None); self.td.cleanup()

    def s(self):
        return bank.fill_draw_claims(self.wd, bank.state(bank._ledger(self.wd)))

    def drawn(self, rid, commission="C-1", participant="lead", close=True, **k):
        d = self.L.draw(self.wd, rid, 2, participant, commission, "test", **k)
        if close:
            self.assertEqual(bank.close_batch(self.wd, rid, "completed", participant)["exit"], 0)
        return set(d["provenance"]["families"]), d

    def event(self, kind, **match):
        return next(e for e in bank._ledger(self.wd)["events"]
                    if e["event"] == kind and all(e.get(k) == v for k, v in match.items()))

    def test_an_unsettled_match_never_releases_a_family(self):
        same = self.C.may_be_same
        self.assertTrue(same(self.OLD, self.NEW))
        self.assertFalse(same(self.OLD, self.OTHER))
        self.assertTrue(same(self.OLD, f"Lost.x@{self.D}"))                # cannot be followed
        self.assertTrue(same(self.OLD, "abcd2345"))                        # a card beside a declaration
        self.assertFalse(same("abcd2345", "wxyz6789"))
        self.C.cards(["2026-12-08-a-claim", "abcd2345"])
        self.assertTrue(same("abcd2345", "2026-12-08-a-claim"))            # one card, before and after its key
        self.assertFalse(same(None, self.OLD))
        self.C.use(None)
        self.assertTrue(same(self.OLD, self.OTHER))                        # no table: fail closed

    def test_a_rename_restores_no_independence_in_another_commission(self):
        fams, _ = self.drawn("claim-0001", claim_record=self.OLD)
        self.assertTrue(fams <= bank.draw_excluded_for(self.s(), "C-2", claim_record=self.NEW))
        self.assertFalse(fams & bank.draw_excluded_for(self.s(), "C-2", claim_record=self.OTHER))
        witness = self.L.add(self.wd, {"original": "A situation the witness was built from. Q?"}, "author",
                             commission="C-1", claim_record=self.OLD)["family"]
        self.assertIn(witness, bank.authored_for(self.s(), f"Merged.away@{self.D}", "critic", "C-9"))
        self.assertNotIn(witness, bank.authored_for(self.s(), self.OTHER, "critic", "C-9"))
        self.drawn("claim-0002", "C-2", claim_record=self.NEW)
        e = self.event("select", batch="claim-0002")
        self.assertTrue(fams <= set(e["draw_excluded_families"]))
        self.assertEqual(e["authored_excluded_families"], [witness])

    def test_a_draw_that_names_no_claim_says_independence_is_not_certified(self):
        fams, d = self.drawn("claim-0003")
        self.assertIn("not certified", d["provenance"]["claim_identity"])
        _, d = self.drawn("claim-0004", "C-2", claim_record=self.NEW)
        self.assertNotIn("claim_identity", d["provenance"])
        self.assertEqual(set(self.event("select", batch="claim-0004")["drawable_without_claim_identity"]), fams)

    def test_a_seal_binds_its_identity_and_shows_it_to_no_one(self):
        fams, _ = self.drawn("claim-0005", claim_record=self.OLD)
        r = self.S.seal(self.wd, "C-2", "every such case has one", "lead", claim_record=self.NEW)
        self.assertNotIn("New.name", json.dumps([r, bank._ledger(self.wd)["events"]]))
        with self.assertRaisesRegex(SystemExit, "claim_record: omit"):
            self.L.draw(self.wd, "claim-bad1", 2, "banker-1", "C-2", "blind", seal_id=r["seal_id"], claim_record=self.OTHER)
        mine, d = self.drawn("claim-0006", "C-2", "banker-1", close=False, seal_id=r["seal_id"])
        self.assertFalse(mine & fams)                                      # left out through the private identity
        self.assertTrue(fams <= set(self.event("select", batch="claim-0006")["draw_excluded_families"]))
        self.assertNotIn("New.name", json.dumps([d, bank._ledger(self.wd)["events"]]))
        s = bank.state(bank._ledger(self.wd))
        e = self.event("select", batch="claim-0006")
        rule = {"evaluation": {"usage_review": {"basis": "b", "excluded_families": sorted(fams)}}}
        shown, r2, _ = bank.sealed_view(s, "claim-0006", [e], rule)        # its own exclusions are withheld
        self.assertFalse(set(shown[0]) & set(bank.CLAIM_DERIVED))
        self.assertEqual(r2["evaluation"]["usage_review"]["excluded_families"], "withheld")
        rule["evaluation"]["usage_review"]["excluded_families"] = sorted(fams | mine)
        _, r2, note = bank.sealed_view(s, "claim-0005", [], rule)          # another draw's omit only its families
        self.assertEqual(set(r2["evaluation"]["usage_review"]["excluded_families"]), fams)
        self.assertIn("whether 2 families", note)
        self.assertTrue(mine <= bank.draw_excluded_for(self.s(), "C-7", claim_record=self.OLD))
        with self.assertRaisesRegex(SystemExit, "no answers are registered"):
            self.S.unseal(self.wd, r["seal_id"], "claim-0006", "banker-1")
        self.S.register_answers(self.wd, "claim-0006", "answers", "banker-1")
        u = self.S.unseal(self.wd, r["seal_id"], "claim-0006", "banker-1")
        self.assertEqual((u["claim_record"], u["claim_now"]["now"]["name"]), (self.NEW, "New.name"))
        s = bank.state(bank._ledger(self.wd))
        self.assertEqual(bank.sealed_view(s, "claim-0006", [e], rule), ([e], rule, None))
        self.assertIsNone(bank.sealed_view(s, "claim-0005", [], rule)[2])

    def test_a_sealed_identity_that_cannot_be_read_fails_closed(self):
        r = self.S.seal(self.wd, "C-2", "claim", "lead", claim_record=self.NEW)
        mine, _ = self.drawn("claim-0007", "C-2", "banker-1", seal_id=r["seal_id"])
        self.assertFalse(mine & bank.draw_excluded_for(self.s(), "C-7", claim_record=self.OTHER))
        f = self.wd / "sealed" / f"{r['seal_id']}.json"
        f.chmod(0o600); f.unlink()
        self.assertTrue(mine <= bank.draw_excluded_for(self.s(), "C-7", claim_record=self.OTHER))
        with self.assertRaisesRegex(SystemExit, "cannot be read here"):
            self.L.draw(self.wd, "claim-0008", 2, "banker-1", "C-2", "blind", seal_id=r["seal_id"])

    def case(self, family):
        return next(c["id"] for c in json.loads(bank._coll(self.wd).read_text())["cases"] if c["family"] == family)

    def test_applications_are_recorded_read_and_accounted(self):
        f = self.L.add(self.wd, {"original": "A gauge read once. Q?"}, "author")["family"]
        cid = self.case(f)
        decls = [{"declaration": self.OLD, "premises": [{"premise": "one source", "evidence": "the log says so"},
                                                        {"premise": "nothing else changed"}]}]
        with self.assertRaisesRegex(SystemExit, "open it first"):
            self.A.record(self.wd, cid, decls, "lead", "C-1")
        self.L.open_case(self.wd, cid, "lead", "apply", "C-1")
        r = self.A.record(self.wd, cid, decls, "lead", "C-1", relation="built-from", request_id="app-1",
                          digests={self.OLD: dict(self.Moves.digests)})
        self.assertEqual((r["supplied"], r["outstanding"]), (1, 1))
        self.assertTrue(self.A.record(self.wd, cid, decls, "lead", "C-1", request_id="app-1")["replayed"])
        # used to build the result: no independent evidence for it, elsewhere and under its later name
        self.assertIn(f, bank.authored_for(self.s(), self.NEW, "critic", "C-9"))
        self.assertNotIn(f, bank.authored_for(self.s(), self.OTHER, "critic", "C-9"))
        n = len(bank._ledger(self.wd)["events"])
        self.assertEqual(self.A.read(self.wd, "C-5", "reader", declaration=self.NEW, count_only=True)["applications"], 1)
        self.assertEqual(len(bank._ledger(self.wd)["events"]), n)          # a count shows and records nothing
        got = self.A.read(self.wd, "C-5", "reader", "to compare", declaration=self.NEW)
        d = got["applications"][0]["declarations"][0]
        self.assertEqual((d["declaration"], d["now"]["now"]["name"], d["standing"]), (self.OLD, "New.name", "current"))
        self.assertIn(f, bank.excluded_for(self.s(), "reader", "C-5"))     # shown, so recorded as exposure
        self.assertNotIn(f, bank.excluded_for(self.s(), "reader", "C-6"))
        moved = self.Moves(); moved.digests = dict(self.Moves.digests, gloss="reworded")
        self.C.use(moved)
        got = self.A.read(self.wd, "C-5", "reader", "again", case_id=cid)
        self.assertIn("changed since: its gloss", got["applications"][0]["declarations"][0]["standing"])

    def test_a_conclusion_states_its_scope_and_names_its_draws(self):
        fams, _ = self.drawn("claim-0011")
        clean, _ = self.drawn("claim-0012")
        cid = self.case(sorted(fams)[0])
        decls = [{"declaration": self.OLD, "premises": []}]
        rec = lambda **k: self.A.record(self.wd, cid, decls, "lead", "C-1", **k)
        for k, why in (({"conclusion": "c"}, "states the scope"), ({"scope": "s"}, "belong to a conclusion"),
                       ({"evidence": ["claim-0011"]}, "belong to a conclusion"),
                       ({"conclusion": "c", "scope": "s", "evidence": "claim-0011"}, "request ids")):
            with self.assertRaisesRegex(SystemExit, why):
                rec(**k)
        said = [{"request_id": "claim-0011", "holds_applied_family": True}, {"request_id": "claim-0012", "holds_applied_family": False}]
        k = dict(conclusion="They have one source.", scope="gauges", evidence=["claim-0011", "claim-0012"], request_id="app-2")
        r = rec(**k)
        self.assertEqual((r["evidence"], rec(**k)["evidence"]), (said, said))
        self.assertNotIn("They have one source.", json.dumps(bank._ledger(self.wd)["events"]))
        with self.assertRaisesRegex(SystemExit, "has read no present application"):
            self.A.cited(self.wd, r["application_id"], "C-5", "critic")
        a = self.A.read(self.wd, "C-5", "critic", "to review", case_id=cid)["applications"][0]
        self.assertEqual((a["scope"], a["evidence"]), ("gauges", said))
        self.assertEqual(self.A.cited(self.wd, r["application_id"], "C-5", "critic")["declarations"][0]["declaration"], self.OLD)
        rec(replaces=r["application_id"])
        with self.assertRaisesRegex(SystemExit, "has read no present application"):
            self.A.cited(self.wd, r["application_id"], "C-5", "critic")

    def test_applications_are_withheld_from_a_blind_reader_and_while_a_draw_is_open(self):
        r = self.S.seal(self.wd, "C-2", "claim", "lead", claim_record=self.OTHER)
        mine, _ = self.drawn("claim-0009", "C-2", "banker-1", close=False, seal_id=r["seal_id"])
        cid = self.case(sorted(mine)[0])
        decls = [{"declaration": self.OLD, "premises": []}]
        with self.assertRaisesRegex(SystemExit, "draw still open"):
            self.A.record(self.wd, cid, decls, "banker-1", "C-2")
        self.assertEqual(bank.close_batch(self.wd, "claim-0009", "completed", "banker-1")["exit"], 0)
        self.L.open_case(self.wd, cid, "other", "apply", "C-3")
        self.A.record(self.wd, cid, decls, "other", "C-3")
        blind = self.A.read(self.wd, "C-2", "banker-1", "look", declaration=self.NEW)
        self.assertEqual((blind["applications"], blind["more"]), ([], 0))
        self.assertIn("withheld", blind["withheld"])
        self.assertEqual(len(self.A.read(self.wd, "C-4", "reader", "look", declaration=self.NEW)["applications"]), 1)

    def test_families_that_share_a_source_are_counted_as_one(self):
        with self.assertRaisesRegex(SystemExit, "shares_with"):
            self.L.add(self.wd, {"original": "x", "shares_with": "Not A Label"}, "author")
        fams = [self.L.add(self.wd, {"original": f"House {i}. Q?", "domains": [f"d{i}"], "shares_with": "ul-test-house-2012"},
                           "author")["family"] for i in range(2)]
        cases = self.L._cases(self.wd)
        groups, n = self.L.shared_sources(cases, set(fams) | {"elsewhere"})
        self.assertEqual((groups, n), ([{"shares_with": "ul-test-house-2012", "families": sorted(fams)}], 2))
        self.L.add(self.wd, {"original": "House 0, corrected. Q?", "corrects": self.case(fams[0])}, "author")
        self.assertEqual(self.L.shared_sources(self.L._cases(self.wd), set(fams)), ([], 2))    # the label was dropped
        _, d = self.drawn("claim-0010")
        self.assertEqual(d["provenance"]["independent_sources"], 2)


class LedgerCompat110(unittest.TestCase):
    """A ledger written by CascadeLab 1.1.0 (tests/fixtures/bank_1_1_0, made by make_fixture.py under 1.1.0) loads
    unchanged under 1.2.x and validates and restores. From 1.2.1 its openings are scoped to their reader and
    commission and its authoring and outside use exclude nothing; its evaluation draw stays global (1.17.0: it is
    excluded from every draw because it was never closed; closed, it would be excluded only in its line of work)."""
    FX = FIX / "bank_1_1_0"

    def test_loads_unchanged_with_exclusions_intact(self):
        from cascadelab.bank import portable, living
        exp = json.loads((self.FX / "expected.json").read_text())   # what 1.1.0 derived
        # 1.2.1: authoring and outside uses exclude nothing, and a 1.1.0 opening is scoped to its reader
        # and commission (nothing, if it recorded no commission). Only the evaluation draw stays global, and from
        # 1.17.0 through the scoped draw rule: the draw is still open, so it is held for everyone.
        self.assertEqual(sorted(exp["draw_families"]), ["syn-family-14", "syn-family-2", "syn-family-9"])
        exp["excluded_families"] = []
        scoped = {("author-1", "case-authoring"): {"syn-family-15"}, ("reader-1", "OLD-C"): {"syn-family-3"}}
        snap_raw = (self.FX / "snapshot.json").read_bytes()
        S = json.loads(snap_raw)
        self.assertTrue(bank.verify_chain(S["ledger"])["ok"])
        self.assertEqual(bank.head(S["ledger"]), exp["head"])
        s = bank.state(S["ledger"])                                       # no migration: the events as written
        self.assertEqual(sorted(s["excluded"]), exp["excluded_families"])
        self.assertEqual(s["scoped"], scoped)                             # 1.1.0 openings, scoped from 1.2.1
        self.assertEqual(sorted(bank.draw_excluded_for(s, "NEW-C")), sorted(exp["draw_families"]))   # open: everyone
        self.assertTrue(portable.validate_snapshot(self.FX / "snapshot.json", protected=self.FX / "protected")["ok"])
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"
            r = portable.restore(self.FX / "snapshot.json", wd, protected=self.FX / "protected")
            self.assertIn("writable main", r["authority"])
            L = bank._ledger(wd)
            n = len(S["ledger"]["events"])
            self.assertEqual(L["events"][:n], S["ledger"]["events"])     # byte-for-byte the same events
            self.assertEqual(sorted(bank.state(L)["excluded"]), exp["excluded_families"])
            # evaluation draws stay global: a new participant in a new commission is still kept away from them
            living.draw(wd, "compat-draw-0001", 2, "someone-new", "NEW-C", "after upgrade")
            rule = json.loads((wd / "working" / "rule_compat-draw-0001.json").read_text())
            self.assertTrue(set(exp["draw_families"]) <= set(rule["evaluation"]["usage_review"]["excluded_families"]))
            self.assertTrue(bank.verify_chain(bank._ledger(wd))["ok"])
            self.assertEqual(bank._run_sampler(wd, "validate")["exit"], 0)
            snap2 = Path(td) / "again.json"
            portable.export(wd, snap2, Path(td) / "prot2")
            self.assertTrue(portable.validate_snapshot(snap2, protected=Path(td) / "prot2")["ok"])
            self.assertIn(exp["head"], {e["hash"] for e in bank._ledger(wd)["events"]})   # old head still anchors
            self.assertTrue(bank.verify_chain(bank._ledger(wd), trust=exp["head"])["ok"])


class LabSource(unittest.TestCase):
    def test_mutation_detection(self):
        with tempfile.TemporaryDirectory() as td:
            dst = Path(td) / "lab"
            shutil.copytree(ROOT, dst, ignore=shutil.ignore_patterns("work", "__pycache__", "INPUTS"))
            env.write_lab_manifest(dst)
            self.assertTrue(env.verify_lab(dst)["ok"])
            f = dst / "cascadelab" / "book1" / "oracle.py"
            f.write_text(f.read_text() + "\n# mutated\n")
            r = env.verify_lab(dst)
            self.assertFalse(r["ok"])
            self.assertIn("cascadelab/book1/oracle.py", r["changed"])

    def test_version_file_and_index_match_the_code(self):     # 1.3.0: VERSION and CAPABILITIES.md had drifted
        from cascadelab import VERSION
        from cascadelab.registry import CAPABILITIES, render
        self.assertEqual((ROOT / "VERSION").read_text().strip(), f"CascadeLab {VERSION}")
        if foundation.resolver():
            v = foundation.resolver().load(foundation.repo())["cascade"]
            active_source = v["releases"][v["active_release"]]["source"]
        else:
            active_source = FID
        if FID != active_source:
            self.skipTest(INAPPLICABLE + "the committed CAPABILITIES.md describes the active release's foundation; "
                          f"{FID} is selected explicitly")
        ids = [c["id"] for c in CAPABILITIES]
        self.assertEqual(len(ids), len(set(ids)), "instrument ids must be unique")
        self.assertEqual((ROOT / "CAPABILITIES.md").read_text(), render() + "\n",
                         "CAPABILITIES.md is stale: regenerate with `cascadelab capabilities > CascadeLab/CAPABILITIES.md`")

    def test_custody_fields(self):                           # 1.5.0
        from cascadelab.registry import CAPABILITIES
        man = Path(foundation.current()["archive_path"]).parent / "NATIVE_MANIFEST.sha256"
        listed = {l.split(None, 1)[1].strip().removeprefix("./") for l in man.read_text().splitlines() if l.strip()} \
            if man.is_file() else None
        for c in CAPABILITIES:
            with self.subTest(instrument=c["id"]):
                for k in ("files", "trust", "cites"):
                    self.assertIn(k, c)
                self.assertFalse({"origin", "research"} & set(c), "an entry says what the instrument is, not how it came")
                self.assertTrue((ROOT / c["files"][0]).is_file())
                self.assertTrue(c["trust"].strip().endswith(".") and len(c["trust"]) > 40)
                self.assertTrue(all(d.count(".") >= 1 for d in c["cites"]["declarations"]))
                if c["cites"]["declarations"]:
                    self.assertTrue(c["cites"]["modules"], "declarations without their modules")
                if listed is not None:
                    missing = [m for m in c["cites"]["modules"] if m not in listed]
                    self.assertEqual(missing, [], "cited modules not in the selected foundation's manifest")

    def test_registry_examples_run(self):
        """Every index example, verbatim, from the repository root (the `lab` tool's working directory), with
        `cascadelab` on PATH.  One subTest per instrument, so one failure never hides the others (1.3.0)."""
        from cascadelab.registry import CAPABILITIES
        with tempfile.TemporaryDirectory() as td:
            cwd = example_cwd(Path(td))
            shim = Path(td) / "bin"
            shim.mkdir()
            (shim / "cascadelab").write_text(f"#!/bin/sh\nexec {sys.executable} -I -B {ROOT / 'bin' / 'cascadelab'} \"$@\"\n")
            (shim / "cascadelab").chmod(0o755)
            e = env.tool_env()
            for k in SERVER_VARS:                             # 1.20.1: no example can reach the server's bank
                e.pop(k, None)
            e["PATH"] = str(shim) + os.pathsep + e.get("PATH", "")
            for c in CAPABILITIES:
                if ONLY is not None and c["id"] not in ONLY:
                    continue
                with self.subTest(instrument=c["id"]):
                    if c.get("required_in") == "ci-release" and os.environ.get("CASCADE_VERIFY_TIER") != "release":
                        self.skipTest(INAPPLICABLE + "required only in CI's release tier")
                    if not c.get("example"):
                        self.skipTest(INAPPLICABLE + "the index gives no runnable example for this entry")
                    absent = [f for f in c.get("repository", []) if not (ROOT.parent / f).is_file()]
                    if absent:                               # 1.19.0: an instrument whose substance is the repository's
                        self.skipTest(INAPPLICABLE + f"this Lab is not in a repository checkout that holds {absent[0]}")
                    if c["needs"] == "lean" and not lean_ready():
                        self.skipTest("Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
                    p = subprocess.run(c["example"], shell=True, cwd=cwd, capture_output=True, text=True, env=e)
                    self.assertEqual(p.returncode, 0, (c["id"], p.stdout[-500:], p.stderr[-500:]))
                    self.assertIn(c["expect"], p.stdout, (c["id"], p.stdout[-500:], p.stderr[-500:]))


INCIDENTAL = ("environment",)                     # fields a full-answer comparison ignores (paths, build, digests)


def full_answer(d):
    return {k: v for k, v in d.items() if k not in INCIDENTAL}


@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class OracleFullAnswer(unittest.TestCase):
    """CascadeLab 1.7.1: the oracle's complete answers, under N's parse authority, for hand-checked
    fixtures. Comparison covers everything but the incidental `file` path (and the exit status is compared too)."""

    def test_full_answers(self):
        d = FIX / "oracle"
        for spec in sorted(d.glob("*.json")):
            if spec.name.endswith(".expected.json"):
                continue
            with self.subTest(fixture=spec.stem):
                p = subprocess.run([sys.executable, "-I", "-B", str(ROOT / "bin" / "cascadelab"), "oracle", str(spec)],
                                   capture_output=True, text=True, env=env.tool_env())
                got = {"exit": p.returncode,
                       "lines": [{k: v for k, v in json.loads(l).items() if k != "file"} for l in p.stdout.splitlines() if l.strip()]}
                self.assertEqual(got, json.loads(spec.with_name(spec.stem + ".expected.json").read_text()))


class RelationalFuzz(unittest.TestCase):
    """relational-fuzz (CascadeLab 1.9.0, issue #216): the generator and comparison without Lean; N's full answer on
    the fixture seeds and the planted adverse controls with Lean."""
    FIX = ROOT / "tests" / "fixtures" / "relational_fuzz" / "seeds_0_40.expected.json"

    def test_generator_and_enumeration_reproduce_the_fixture(self):
        from cascadelab import relational_fuzz as F
        exp = json.loads(self.FIX.read_text())
        out, rc = F.run(0, 40, no_lean=True)
        self.assertEqual(rc, 0)
        for k in ("schema", "seeds", "generator", "specs_sha256", "python_sha256", "python"):
            self.assertEqual(out[k], exp[k], k)

    def test_generator_never_repeats_an_open_tuple(self):
        """No seed repeats an open tuple, which would crash the batch."""
        from cascadelab.finite import relational as fr, relational_gen as G
        for s in range(3000):
            fr.validate_spec(G.gen(s))

    def test_comparison_reports_each_kind_of_disagreement(self):
        from cascadelab import relational_fuzz as F
        wt = {"well_typed": True, "field": ["determined", ["yes"]]}
        ill = {"well_typed": False, "field": ["determined", ["yes"]]}
        ans = {"answer": {"outcome": "determined", "answer": "yes"}, "route": "relational/listed"}
        inv = {"refusal": {"refused": "invalid"}}
        self.assertEqual(F.compare(wt, ans), ("agree/relational/listed", None))
        self.assertEqual(F.compare(ill, inv)[1], None)
        self.assertEqual(F.compare(wt, inv)[1]["why"], "validation disagreement")         # N refused a typed spec
        self.assertEqual(F.compare(ill, ans)[1]["why"], "answer on an ill-typed spec")
        self.assertEqual(F.compare(dict(wt, field=["determined", ["no"]]), ans)[1]["why"], "answer disagreement")
        self.assertEqual(F.compare(wt, None), ("missing", None))
        self.assertIsNotNone(F.compare(wt, ans, planted=True)[1])                       # planted: typed
        self.assertIsNotNone(F.compare(ill, inv, planted=True)[1])                      # planted: ill-typed
        dec = {"refusal": {"refused": "declined"}}
        self.assertIsNone(F.compare(wt, dec)[1])                                         # counted, not compared
        self.assertEqual(F.compare(ill, dec)[1]["why"], "validation disagreement")       # ill-typed: N must say invalid

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    def test_n_full_answer_on_fixture_seeds(self):
        from cascadelab import relational_fuzz as F
        exp = json.loads(self.FIX.read_text())
        out, rc = F.run(0, 40)
        self.assertEqual(rc, 0, out.get("bad"))
        out.pop("n")
        self.assertEqual(out, {k: v for k, v in exp.items() if not k.startswith("_")})

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    def test_planted_expectations_are_reported(self):
        from cascadelab import relational_fuzz as F
        from cascadelab.finite.relational_gen import gen
        from cascadelab.finite import relational as fr
        typed = next(s for s in range(40) if fr.well_typed(gen(s)))
        ill = next(s for s in range(40) if not fr.well_typed(gen(s)))
        for seed in (typed, ill):
            with self.subTest(seed=seed):
                out, rc = F.run(0, 40, plant=seed)
                self.assertEqual(rc, 1)
                self.assertEqual([b["seed"] for b in out["bad"]], [seed])


BOUND_101 = (INAPPLICABLE + "1.0.1-bound fixture (names 1.0.1's declarations); applies only with Cascade 1.0.1 selected")


class DirPositionDuplicates(unittest.TestCase):
    """dir position (B2) and dir duplicates (B3), CascadeLab 1.10.0: the logic without Lean on made-up indexes; full
    answers and adverse controls on Cascade 1.0.1 with Lean."""
    FIXD = ROOT / "tests" / "fixtures" / "dir_b2_b3"

    class _Ix:
        def __init__(self, decls, modules, native=True, id="toy"):
            self.decls, self.modules, self.native, self.id = decls, modules, native, id

    def toy(self):
        mods = {"A": {"imports": [], "layer": "theory"}, "B": {"imports": ["A"], "layer": "theory"},
                "C": {"imports": ["B"], "layer": "technical"}, "D": {"imports": [], "layer": "technical"}}
        decls = {"A.x": {"name": "A.x", "module": "A", "line": 3}, "C.y": {"name": "C.y", "module": "C", "line": 9},
                 "C.z": {"name": "C.z", "module": "C", "line": 4},
                 "_private.D.0.D.p": {"name": "_private.D.0.D.p", "module": "D", "line": 2}}
        return self._Ix(decls, mods)

    def test_position_statuses_without_lean(self):
        from cascadelab.directory import position as pos
        calls = []

        def fake_rules(g):
            calls.append(g)
            if "BROKEN" in g:
                raise pos.RulesUnchecked("book_partition.py exit 1")
            v = ["R6 cycle"] if any("C" in g.get(m, []) for m in ("A", "B")) else []
            return v, len(v), {m: "combined" for m in g}
        old = pos._run_rules
        pos._run_rules, ixs = fake_rules, [self.toy()]
        pos._baseline.cache_clear()
        try:
            self.assertEqual(pos.position("A.x", "C", ixs)["status"], ["available"])
            self.assertFalse(pos.position("A.x", "C", ixs)["if_imported"]["checked"])     # nothing to add
            self.assertEqual(pos.position("A.x", "D", ixs)["status"], ["importable"])
            down = pos.position("C.y", "A", ixs)
            self.assertEqual(down["status"], ["downstream", "circular", "boundary"])
            self.assertEqual(down["if_imported"]["rules_broken"], ["R6 cycle"])
            self.assertIn("would close a cycle", down["facts"][0])
            self.assertIn("later-in-module", pos.position("C.y", "C", ixs, at="C.z")["status"])
            self.assertNotIn("later-in-module", pos.position("C.z", "C", ixs, at="C.y")["status"])
            self.assertIn("private", pos.position("_private.D.0.D.p", "A", ixs)["status"])
            self.assertEqual(pos.position("Nope", "A", ixs)["status"], "not found")
            self.assertEqual(pos.position("A.x", "Nope", ixs)["status"], "not found")
            self.assertEqual(down["if_imported"]["violations_total"], {"before": 0, "after": 1})
            bad = self.toy()
            bad.modules["BROKEN"] = {"imports": []}
            r = pos.position("A.x", "D", [bad])                        # a failing rule script: unchecked, not passed
            self.assertEqual((r["status"], r["if_imported"]["checked"]), (["importable"], False))
            self.assertIn("unchecked, not passed", r["if_imported"]["why"])
        finally:
            pos._run_rules = old
            pos._baseline.cache_clear()

    def test_duplicates_tiers_and_markdown_without_lean(self):
        from cascadelab.directory import duplicates as dup
        self.assertEqual(sorted(map(sorted, dup._components([("a", "b"), ("b", "c"), ("x", "y")]))),
                         [["a", "b", "c"], ["x", "y"]])
        self.assertEqual(dup._mode({"kind": "opaque", "prop": True}), "statement")
        self.assertEqual(dup._mode({"kind": "def", "prop": False}), "definition")
        ix = self._Ix({n: {"name": n, "kind": "def", "prop": False, "typeHash": "h", "module": "M"} for n in "pqr"},
                      {"M": {}})
        pairs, stats = dup.candidates(ix, max_group=2)                                  # a group of 3 > 2: listed
        self.assertEqual((pairs, stats["skipped_large_groups"][0]["size"]), ([], 3))
        self.assertEqual(len(dup.candidates(ix, max_group=3)[0]), 3)
        r = {"assembly": "toy", "source": {"foundation": "toy"}, "candidates": {"pairs": 1, "groups": 0,
             "skipped_large_groups": []}, "note": dup.NOTE,
             "tier1_exact": {"statement_groups": [{"declarations": ["a", "b"], "modules": ["M"], "books": ["None"]}],
                             "definition_groups": [], "pairs": [{"a": "a", "b": "b", "mode": "statement",
                                                                  "same_proof": False}]},
             "tier2_verified": [], "tier2_groups": [], "tier3_heuristic": [], "controls": [], "undecided": [],
             "missing": [], "same_signature_only_definitions": 0, "limits": [],
             "named_pairs": [{"a": "u", "b": "v", "mode": "statement", "verdict": "different",
                              "rename_tried": [["F", "G"]]}]}
        md = dup.markdown(r)
        self.assertIn("`u` / `v` (statement): different; renaming tried: F=G", md)
        self.assertNotIn("books: None", md)
        self.assertNotIn("identical proofs", md)

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    @unittest.skipUnless(FID == "1.0.1", BOUND_101)
    def test_position_full_answers_on_1_0_1(self):
        from cascadelab.directory import position as pos, query as q
        ixs = q.open_indexes(None, False)
        for c in json.loads((self.FIXD / "position_1.0.1.expected.json").read_text())["cases"]:
            with self.subTest(target=c["target"], from_=c["from"]):
                r = pos.position(c["target"], c["from"], ixs, c["at"])
                if "expect" in c:
                    got = {k: v for k, v in r.items() if k not in ("note", "target", "from")}
                    self.assertEqual(got, c["expect"])
                else:
                    self.assertEqual(r["status"], c["expect_status"])

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    @unittest.skipUnless(FID == "1.0.1", BOUND_101)
    def test_duplicates_full_answer_on_named_pairs_1_0_1(self):
        from cascadelab.directory import duplicates as dup, query as q
        exp = json.loads((self.FIXD / "duplicates_named_1.0.1.expected.json").read_text())
        r = dup.report(q.open_indexes(None, False), [(p["a"], p["b"]) for p in exp["pairs"]], exp["renames"],
                       named_only=True)
        got = [{k: p[k] for k in ("a", "b", "mode", "verdict", "same_proof") if k in p} for p in r["named_pairs"]]
        self.assertEqual(got, exp["pairs"])
        t = exp["tiers"]
        self.assertEqual([g["declarations"] for g in r["tier1_exact"]["statement_groups"]], t["statement_groups"])
        self.assertEqual([g["declarations"] for g in r["tier1_exact"]["definition_groups"]], t["definition_groups"])
        self.assertEqual([g["declarations"] for g in r["tier2_groups"]], t["tier2_groups"])
        self.assertEqual([[p["a"], p["b"], p["verdict"]] for p in r["controls"]], t["controls"])
        self.assertEqual([[p["a"], p["b"]] for p in r["missing"]], t["missing"])
        self.assertEqual(r["tier3_heuristic"], [])                     # the named renaming made nothing equal

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    @unittest.skipUnless(FID == "1.0.1", BOUND_101)
    def test_duplicates_named_renaming_is_tier_3_on_1_0_1(self):
        """Tier 3's positive path: the law-supply lemma of the atom-supplier semantics and its Inquiry counterpart
        are the same statement once InputA, its candOf and addCandidate are named as Input's."""
        from cascadelab.directory import duplicates as dup, query as q
        a, b = "Cascade.Reference.InputA.candOf_addCandidate_sup", "Inquiry.candOf_addCandidate_sup"
        ren = ["Cascade.Reference.InputA=Cascade.Input", "Cascade.Reference.InputA.candOf=Cascade.Input.candOf",
               "Cascade.Reference.InputA.addCandidate=Inquiry.addCandidate"]
        ixs = q.open_indexes(None, False)
        r = dup.report(ixs, [(a, b)], ren, named_only=True)
        self.assertEqual([(p["a"], p["b"], p["verdict"]) for p in r["named_pairs"]], [(a, b, "renamed")])
        self.assertEqual(r["tier3_heuristic"][0]["renaming"], [x.split("=") for x in ren])
        r2 = dup.report(ixs, [(a, b)], ren[:2], named_only=True)                         # one renaming short
        self.assertEqual(r2["named_pairs"][0]["verdict"], "different")

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    def test_duplicates_exhausted_budget_is_undecided_not_a_crash(self):
        """Exhausting the budget raises a runtime exception (here maximum recursion depth; elsewhere heartbeats), which
        `try … catch` re-throws: before the archivist's review of 1.10.0 it aborted the whole Lean run and the report."""
        from cascadelab.directory import duplicates as dup, query as q
        ix = dup._native(q.open_indexes(None, False))
        src = ("def labBudgetA : Nat := (List.replicate 20000 0).length\n"
               "def labBudgetB : Nat := 19999\n")
        pair = {"a": "labBudgetA", "b": "labBudgetB", "mode": "definition"}
        self.assertEqual(dup.decide([pair], ix, budget=1, extra_source=src)[0]["verdict"], "undecided")
        with self.assertRaises(SystemExit):
            dup.decide([pair], ix, budget=0, extra_source=src)


class DeclTraceCoverage(unittest.TestCase):
    """CascadeLab 1.12.0 (issue #245): DeclTrace records private declarations and looks through matchers. Full
    answers on Cascade 1.0.1."""

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    @unittest.skipUnless(FID == "1.0.1", BOUND_101)
    def test_private_declarations_and_matchers_on_1_0_1(self):
        from cascadelab.directory import query as q
        ixs = q.open_indexes(None, False)
        priv = "_private.Cascade.FinHigraph.0.Cascade.FinHigraph.foldr_max_witness"
        ix = next(j for j in ixs if j.native)
        d = ix.decls[priv]
        self.assertEqual((d.get("private"), d.get("user_name"), d["aux"]),
                         (True, "Cascade.FinHigraph.foldr_max_witness", False))
        ub = q.used_by(priv, ixs)
        self.assertEqual([x["name"] for x in ub["used_by"]], ["Cascade.FinHigraph.walkLen_of_rankF"])
        self.assertEqual(q.resolve("Cascade.FinHigraph.foldr_max_witness", ixs)[0][0][1]["name"], priv)
        u = q.uses("Cascade.DescriptionCount.choice_count_interval", ixs)
        self.assertEqual(u["value_refs"], ["Cascade.DescriptionCount.cntR", "Cascade.DescriptionCount.cntR_congr",
                                           "Cascade.DescriptionCount.cntR_mono", "Cascade.DescriptionCount.cntR_succ"])
        everywhere = [r for x in ix.decls.values() for r in (x["type_refs"] + (x["value_refs"] or []))]
        self.assertFalse([r for r in everywhere if r.startswith("private:")], "no private: references remain")
        self.assertFalse([r for r in everywhere if re.search(r"\.match_\d+(_\d+)?$", r)][:5],
                         "no matcher appears as a reference")


class DirCompare(unittest.TestCase):
    """dir compare (B4, Mode A), CascadeLab 1.11.0: the file split and report shape without Lean; full answers, the
    adverse independence control and a missing original on Cascade 1.0.1 with Lean, in one Lean run."""
    FIXC = ROOT / "tests" / "fixtures" / "dir_compare" / "candidates_1.0.1.expected.json"

    def test_split_and_markdown_without_lean(self):
        from cascadelab.directory import compare as cmp
        imps, body = cmp._split("-- c\nimport A.B\n\nimport C\nnamespace X\nimport D\nend X\n")
        self.assertEqual(imps, ["A.B", "C"])
        self.assertIn("import D", body)                                 # only the leading imports are hoisted
        md = cmp.markdown({"status": "candidate does not elaborate", "elaboration": {"ok": False}})
        self.assertIn("candidate does not elaborate", md)
        self.assertTrue(cmp.LIB_ROOTS and "Audit" in cmp.LIB_ROOTS)

    @unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
    @unittest.skipUnless(FID == "1.0.1", BOUND_101)
    def test_full_answers_and_adverse_control_on_1_0_1(self):
        from cascadelab.directory import compare as cmp, query as q
        exp = json.loads(self.FIXC.read_text())
        jobs = [(c["original"], c["candidate"], c["equiv"]) for c in exp["cases"]]
        reps = cmp.compare_many(jobs, ROOT.parent / exp["file"], q.open_indexes(None, False))
        for c, r in zip(exp["cases"], reps):
            e = c["expect"]
            with self.subTest(original=c["original"], candidate=c["candidate"]):
                self.assertEqual(r["status"], e["status"])
                if e["status"] != "compared":
                    continue
                self.assertTrue(r["elaboration"]["ok"])
                self.assertFalse(r["admission"]["sorry"])
                self.assertEqual(r["relationship"]["class"], e["class"])
                if "note_contains" in e:
                    self.assertIn(e["note_contains"], r["relationship"]["note"])
                if "locals" in e:
                    self.assertEqual(r["candidate_local_declarations"], e["locals"])
                self.assertNotIn("incomplete", r)
                self.assertEqual((r["axiom_delta"]["added"], r["axiom_delta"]["removed"]),
                                 (e["axioms_added"], e["axioms_removed"]))
                if "refs_added" in e:
                    self.assertEqual(r["reference_delta"]["added"], e["refs_added"])
                got = {x["reference"]: x["status"] for x in r["position_effects"]["references"]}
                for ref, st in e["positions"].items():
                    self.assertEqual(got.get(ref), st, ref)
                self.assertTrue(r["independence"]["predicted"] and r["downstream"]["predicted"])
                self.assertEqual(r["independence"]["would_violate"], e["would_violate"])
                self.assertEqual("obligations" in r, e["obligations"])
                if e["obligations"]:
                    self.assertIn("not established", r["obligations"]["interchangeable"])
                self.assertIn("Mode B", cmp.markdown(r))


class ExistingMathematics(unittest.TestCase):
    """CascadeLab 1.19.0: `cascadelab existing` is CascadeMemory/consolidation/existing.py of the same checkout,
    unchanged.  The Lab adds no lookup of its own, so the full-answer check is identity with the script: the same
    bytes on both streams and the same exit status, whatever the committed index holds when it is refreshed.  The
    script's own behaviour is tested beside it (CascadeMemory/consolidation/tests/existing_test.py)."""
    CONS = ROOT.parent / "CascadeMemory" / "consolidation"
    KNOWN = "Cascade.Observation.Resolves"           # a definition of the adopted foundation; the index example
    IN_REPOSITORY = unittest.skipUnless((CONS / "existing.py").is_file(), INAPPLICABLE + "this Lab is not in a "
                                        "repository checkout that holds CascadeMemory/consolidation/existing.py")

    @staticmethod
    def run_py(target, *args, cwd=None):
        p = subprocess.run([sys.executable, "-I", "-B", str(target), *args], capture_output=True, text=True, cwd=cwd)
        return p.returncode, p.stdout, p.stderr

    def lab(self, *args, lab=ROOT, cwd=None):
        return self.run_py(lab / "bin" / "cascadelab", *args, cwd=cwd)

    def stand_in(self, td, with_script):
        """A checkout holding this Lab's code and, if asked, the consolidation scripts, but never their index."""
        root = Path(td) / "checkout"
        shutil.copytree(ROOT / "cascadelab", root / "CascadeLab" / "cascadelab", ignore=shutil.ignore_patterns("__pycache__"))
        shutil.copytree(ROOT / "bin", root / "CascadeLab" / "bin")
        if with_script:
            (root / "CascadeMemory" / "consolidation").mkdir(parents=True)
            for f in self.CONS.iterdir():
                if f.suffix == ".py" or f.name == "settings.json":
                    shutil.copy(f, root / "CascadeMemory" / "consolidation" / f.name)
        return root

    @IN_REPOSITORY
    def test_every_answer_is_the_scripts_own(self):
        code, out, err = self.lab("existing", "name", self.KNOWN)
        self.assertEqual((code, err), (0, ""))
        d = json.loads(out)
        self.assertEqual((d["asked"], d["matched"]), (self.KNOWN, "exact"))
        self.assertTrue({"tree", "revision", "foundation", "generated_at"} <= set(d["index"]))   # every answer says which index
        self.assertEqual(d["declarations"][0]["name"], self.KNOWN)
        self.assertTrue({"copies", "families", "digest", "file"} <= set(d["declarations"][0]))
        fams = [f["id"] for x in d["declarations"] for f in x["families"]]
        asks = [["name", self.KNOWN], ["name", self.KNOWN, "--callers"], ["name", "Resolves", "--limit", "2"],
                ["coverage"], ["residuals", "--limit", "1"], ["family", "no-family-has-this-id"], ["no-such-subcommand"],
                ["-h"], []] + [["family", i] for i in fams[:1]]
        with tempfile.TemporaryDirectory() as td:            # from another directory: the checkout is the Lab's own
            for a in asks:
                with self.subTest(args=a):
                    self.assertEqual(self.lab("existing", *a, cwd=td), self.run_py(self.CONS / "existing.py", *a, cwd=td))
            a = ["--index", td, "name", self.KNOWN]          # a leading option is the script's, not the Lab's …
            want = self.run_py(self.CONS / "existing.py", *a)
            self.assertEqual(self.lab("existing", *a), want)
            self.assertEqual(self.lab("--foundation", FID, "existing", *a), want)        # … after a Lab option too
        self.assertEqual(self.lab("existing", "family", "no-family-has-this-id")[0], 4)  # the script's status, not 0

    @IN_REPOSITORY
    def test_adverse_unknown_name_is_none_and_says_what_that_means(self):
        code, out, err = self.lab("existing", "name", "CascadeLab.Adverse.NoSuchDeclaration")
        d = json.loads(out)
        self.assertEqual((code, d["matched"], d["declarations"]), (0, "none", []))    # the script answers; exit 0 is its
        self.assertNotIn("deleted", d)
        self.assertIn("not in the index", d["note"])          # an absence in the index, stated as that and no more
        self.assertTrue(d["index"]["revision"] and d["index"]["generated_at"])

    @IN_REPOSITORY
    def test_adverse_checkout_without_the_index_refuses(self):
        """No index is the script's refusal, with a nonzero status, never `"matched": "none"`.  (Today the script
        exits 1 with the reason on standard error; the test fixes what must hold in any form of that refusal.)"""
        with tempfile.TemporaryDirectory() as td:
            root = self.stand_in(td, with_script=True)
            for a in (["name", self.KNOWN], ["coverage"]):
                with self.subTest(args=a):
                    code, out, err = self.lab("existing", *a, lab=root / "CascadeLab", cwd=td)
                    self.assertNotEqual(code, 0)
                    self.assertNotIn('"matched"', out)
                    self.assertIn("no index", out + err)
                    self.assertIn(str(root / "CascadeMemory" / "consolidation" / "index"), out + err)   # its own checkout's
                    self.assertEqual((code, out, err),
                                     self.run_py(root / "CascadeMemory" / "consolidation" / "existing.py", *a, cwd=td))
            code, out, err = self.lab("existing", "--index", td, "name", self.KNOWN)   # an empty directory named as one
            self.assertTrue(code != 0 and '"matched"' not in out and "no index" in out + err, (code, out, err))

    def test_adverse_lab_without_the_script_is_unavailable(self):
        """A Lab copy outside a repository checkout cannot ask: it says so (exit 2) and gives no answer."""
        with tempfile.TemporaryDirectory() as td:
            root = self.stand_in(td, with_script=False)
            for a in (["name", self.KNOWN], ["coverage"], []):
                code, out, err = self.lab("existing", *a, lab=root / "CascadeLab", cwd=td)
                d = json.loads(out)
                self.assertEqual((code, d["error"]), (2, "unavailable"), a)
                self.assertNotIn("matched", d)
                self.assertIn("CascadeMemory/consolidation/existing.py", d["why"])


class SQLExperiments(unittest.TestCase):
    """`cascadelab sql`. Full-answer fixtures for the worked examples, the mathematically meaningful values
    stated by hand (so the fixtures are not the only check), and adverse controls."""
    EX = ROOT / "examples" / "sql"
    FX = ROOT / "tests" / "fixtures" / "sql"

    @classmethod
    def setUpClass(cls):
        from cascadelab.sql import core, explore
        cls.core, cls.explore = core, explore

    def _summary(self, name, situation=None):
        r = self.core.run_path(self.EX / f"{name}.json", self.EX / f"{situation}.json" if situation else None)
        s = self.core.summary(r)
        return r, s

    def _write(self, d, spec, files=None):
        d = Path(d)
        (d / "exp.json").write_text(json.dumps(spec))
        for k, v in (files or {}).items():
            (d / k).write_text(v)
        return d / "exp.json"

    def test_full_answer_fixtures(self):
        for name in ("halves_insert", "halves_delete", "leftjoin", "cells"):
            r, s = self._summary(name)
            s.pop("result", None)
            self.assertEqual(json.loads(json.dumps(s)), json.loads((self.FX / f"{name}.expected.json").read_text()), name)
            self.assertEqual(r["exit"], 0, name)
        for name, sit in (("halves_delete", "diagonal"), ("halves_delete", "crossed"),
                          ("leftjoin", "leftjoin_identification_fails")):
            r, s = self._summary(name, sit)
            s["observations"] = ({k: v.get("counts") for k, v in r["observations"].items()} if name == "halves_delete" else None)
            self.assertEqual(json.loads(json.dumps(s)), json.loads((self.FX / f"{name}__{sit}.expected.json").read_text()), sit)

    def test_mathematical_values_by_hand(self):
        # deletion from the full rectangle (one-point interface): reread halves keep the projections, not the pairs
        r, s = self._summary("halves_delete")
        self.assertEqual(s["compare"]["inside whole~halves-reread"], {"initial": "agree", "delete[0,0]": "agree"})
        self.assertEqual(s["compare"]["pairs whole~halves-reread"], {"initial": "agree", "delete[0,0]": "disagree"})
        whole = r["observations"]["delete[0,0]"]["pairs"]["whole"]["rows"]
        joined = r["observations"]["delete[0,0]"]["pairs"]["halves-reread"]["rows"]
        self.assertEqual((len(whole), len(joined)), (3, 4))
        self.assertEqual(r["steps"]["halves-reread"][0]["source_tables_read"], ["G"])
        self.assertEqual(r["steps"]["counted-delta"][0]["available"]["supplied_from_source"], ["removed"])
        # diagonal and crossed: equal counted summaries before, different true summaries after deleting (0,0)
        cnt = lambda res, lab, n: [[c[1] for c in row] for row in res["observations"][lab]["counts"][n]["rows"]]  # noqa: E731
        D, _ = self._summary("halves_delete", "diagonal")
        C, _ = self._summary("halves_delete", "crossed")
        self.assertEqual(cnt(D, "initial", "whole"), cnt(C, "initial", "whole"))
        self.assertEqual(cnt(D, "delete[0,0]", "whole"), [[1, 1]])
        self.assertEqual(cnt(C, "delete[0,0]", "whole"), [[0, 1], [1, 1]])
        self.assertEqual(cnt(D, "delete[0,0]", "counted-requested"), cnt(C, "delete[0,0]", "counted-requested"))
        self.assertEqual(cnt(C, "delete[0,0]", "counted-delta"), [[0, 1], [1, 1]])
        # explorations
        e = self.explore.explore_path(self.EX / "halves_insert.json")["targets"]["pairs whole~halves"]
        self.assertEqual(e["situations_selected"], 10)              # the rectangles of {0,1}x{0,1}, the empty one included
        self.assertEqual((e["first_separation"]["situation"], e["first_separation"]["word"]),
                         ({"G": [[0, 0]]}, ["insert[1,1]"]))
        e = self.explore.explore_path(self.EX / "halves_delete.json")["targets"]
        self.assertIsNone(e["counts whole~counted-delta"]["first_separation"])
        self.assertIn("exhaustive", e["counts whole~counted-delta"]["claim"])
        f = e["counts whole~counted-requested"]["first_separation"]
        self.assertEqual((f["length"], f["situation"], f["word"]), (1, {"G": [[0, 0]]}, ["delete[0,1]"]))
        f = e["pairs whole~halves-reread"]["first_separation"]
        self.assertEqual((f["length"], f["word"]), (1, ["delete[0,0]"]))
        self.assertEqual(len(f["situation"]["G"]), 4)
        # left join: agree under the identification, assumption_failed when it fails, raw disagreement kept
        r, s = self._summary("leftjoin", "leftjoin_identification_fails")
        x = r["interpretations"]["unmatched = side values not realized"]["at"]["initial"]
        self.assertEqual((x["verdict"], x["raw"]), ("assumption_failed", "disagree"))
        # cells
        r, s = self._summary("cells")
        self.assertEqual(s["compare"]["duplicates as sets"]["initial"], "agree")
        self.assertEqual(s["compare"]["duplicates as bags"]["initial"], "disagree")
        self.assertEqual(s["compare"]["1 vs 1.0 typed"]["initial"], "disagree")
        self.assertEqual(s["compare"]["1 vs 1.0 sql-distinct"]["initial"], "agree")
        self.assertEqual(s["compare"]["unordered sequence"]["initial"], "not_compared")
        self.assertEqual(r["exit"], 0)                              # not_compared without an expectation never fails a run

    BASE = {"schema": "CASCADELAB-SQL-1", "universe": {"X": [0, 1]},
            "situation": {"relations": {"G": {"sorts": ["X"], "rows": [[0]]}}}}

    def _base(self, **kw):
        x = json.loads(json.dumps(self.BASE))
        x.update(kw)
        return x

    def test_information_access_enforced(self):
        with tempfile.TemporaryDirectory() as d:
            rz = {"r": {"ddl": "CREATE TABLE t(x INTEGER) STRICT;", "load": [{"table": "t", "from": "G", "columns": [0]}]}}
            obs = {"t": {"sql": {"r": "SELECT x FROM t"}}}
            for receives, outcome in (("payload", "rolled_back"), ("source", "committed")):
                spec = self._base(realizations=rz, observations=obs, steps=[{"id": "s", "realizations": {"r": {
                    "sql": "INSERT INTO t SELECT c0 + 1 FROM source.\"G\";", "receives": receives}}}])
                r = self.core.run_path(self._write(d, spec))
                st = r["steps"]["r"][0]
                self.assertEqual(st["outcome"], outcome, receives)
                self.assertEqual(st["source_tables_read"], [] if receives == "payload" else ["G"])
            for bad in ("ATTACH DATABASE 'x.db' AS y;", "BEGIN;", "PRAGMA foreign_keys = OFF;"):
                spec = self._base(realizations=rz, observations=obs, steps=[{"id": "s", "realizations": {"r": {
                    "sql": bad, "receives": "retained"}}}])
                st = self.core.run_path(self._write(d, spec))["steps"]["r"][0]
                self.assertEqual(st["outcome"], "rolled_back", bad)
            spec = self._base(realizations=rz, observations=obs, steps=[{"id": "s", "payload": {"v": 5}, "realizations": {
                "r": {"sql": "INSERT INTO t VALUES (:v);", "receives": "retained"}}}])
            st = self.core.run_path(self._write(d, spec))["steps"]["r"][0]
            self.assertEqual((st["outcome"], st["error"]["class"]), ("rolled_back", "binding"))   # retained: no payload

    def test_failed_statement_rolls_the_step_back(self):
        with tempfile.TemporaryDirectory() as d:
            spec = self._base(realizations={"r": {"ddl": "CREATE TABLE t(x INTEGER PRIMARY KEY) STRICT;",
                                                  "load": [{"table": "t", "from": "G", "columns": [0]}]}},
                              observations={"t": {"sql": {"r": "SELECT x FROM t"}}},
                              steps=[{"id": "s", "realizations": {"r": {"sql": "INSERT INTO t VALUES (1); INSERT INTO t VALUES (0);",
                                                                       "receives": "retained"}}}])
            r = self.core.run_path(self._write(d, spec))
            st = r["steps"]["r"][0]
            self.assertEqual((st["outcome"], st["error"]["class"], st["error"]["statement"]), ("rolled_back", "constraint", 1))
            self.assertEqual(st["statements"][0]["rowcount"], 1)
            self.assertEqual(r["observations"]["s"]["t"]["r"]["rows"], [[["integer", 0]]])

    def test_custom_code_inputs_and_digest(self):
        code = ("import json, os\nSEEN = {}\n"
                "def _save():\n    open(os.path.join(os.path.dirname(__file__), 'seen.json'), 'w').write(json.dumps(SEEN))\n"
                "def enc(sit):\n    SEEN['enc'] = sorted(sit)\n    return {'t': [[r[0]] for r in sit['relations']['G']]}\n"
                "def upd(conn, inputs):\n    SEEN['upd'] = inputs\n    conn.execute('INSERT INTO t VALUES (7)')\n"
                "def dec(*args):\n    SEEN['dec'] = [len(args), args[0]]\n    _save()\n    return [[c[1] for c in r] for r in args[0]]\n"
                "def ref(sit):\n    return [[0], [7]]\n")
        with tempfile.TemporaryDirectory() as d:
            spec = self._base(realizations={"r": {"ddl": "CREATE TABLE t(x INTEGER) STRICT;", "load": [{"custom": "code.py:enc"}]}},
                              steps=[{"id": "s", "payload": {"v": 1}, "realizations": {"r": {"custom": "code.py:upd", "receives": "retained"}}}],
                              observations={"t": {"sql": {"r": "SELECT x FROM t ORDER BY x"}}},
                              interpretations={"i": {"observation": "t", "realization": "r", "at": ["s"],
                                                     "decode": {"custom": "code.py:dec", "as": "set"}, "reference": {"custom": "code.py:ref"}}})
            p = self._write(d, spec, {"code.py": code})
            r = self.core.run_path(p)
            seen = json.loads((Path(d) / "seen.json").read_text())
            self.assertEqual(seen["enc"], ["maps", "relations"])          # the encoding receives the situation
            self.assertEqual((seen["upd"]["payload"], seen["upd"]["source"]), (None, None))   # retained: both withheld
            self.assertEqual(seen["dec"][0], 1)                          # the decoder gets one argument: the rows
            self.assertEqual(seen["dec"][1], [[["integer", 0]], [["integer", 7]]])
            self.assertEqual(r["interpretations"]["i"]["at"]["s"]["verdict"], "agree")
            self.assertFalse(r["determinism"]["controlled"])            # custom code not declared deterministic
            self.assertEqual(r["determinism"]["custom_code"][0]["sha256"], hashlib.sha256(code.encode()).hexdigest())
            self.assertIn("not confined", r["policy"]["information_access"])

    def test_planted_separating_word_and_controls(self):
        with tempfile.TemporaryDirectory() as d:
            rz = {n: {"ddl": "CREATE TABLE t(n INTEGER NOT NULL) STRICT; INSERT INTO t VALUES (0);"} for n in ("a", "b")}
            steps = [{"id": "inc", "realizations": {"a": {"sql": "UPDATE t SET n = n + 1;", "receives": "retained"},
                                                    "b": {"sql": "UPDATE t SET n = CASE WHEN n = 1 THEN n + 2 ELSE n + 1 END;",
                                                          "receives": "retained"}}},
                     {"id": "noop", "realizations": {"a": "skip", "b": "skip"}}]
            spec = {"schema": "CASCADELAB-SQL-1", "realizations": rz, "steps": steps,
                    "observations": {"n": {"sql": {"a": "SELECT n FROM t", "b": "SELECT n FROM t"}}},
                    "compare": {"n": {"observation": "n", "realizations": ["a", "b"], "structure": "bag", "equality": "typed"}},
                    "explore": {"max_len": 3}}
            e = self.explore.explore_path(self._write(d, spec))["targets"]["n"]["first_separation"]
            self.assertEqual((e["length"], e["word"]), (2, ["inc", "inc"]))
            spec["steps"][0]["realizations"]["a"]["sql"] = "UPDATE t SET n = n + 1 + (random() % 1);"
            with self.assertRaises(self.explore.Refused):
                self.explore.explore_path(self._write(d, spec))
            spec["explore"]["ceiling"] = 3
            spec["steps"][0]["realizations"]["a"]["sql"] = "UPDATE t SET n = n + 1;"
            with self.assertRaises(self.explore.Refused):
                self.explore.explore_path(self._write(d, spec))

    def test_ordering_and_unperformed_expectation(self):
        with tempfile.TemporaryDirectory() as d:
            rz = {n: {"ddl": "CREATE TABLE t(v INTEGER) STRICT; INSERT INTO t VALUES (2), (1);"} for n in ("a", "b")}
            spec = {"schema": "CASCADELAB-SQL-1", "realizations": rz,
                    "observations": {"o": {"sql": {"a": "SELECT v FROM t ORDER BY v DESC", "b": "SELECT v FROM t ORDER BY v DESC"},
                                           "order": [[0, "asc"]]}},
                    "compare": {"c": {"observation": "o", "realizations": ["a", "b"], "structure": "sequence",
                                      "equality": "typed", "expect": "agree"}}}
            r = self.core.run_path(self._write(d, spec))
            self.assertEqual(r["compare"]["c"]["at"]["initial"]["verdict"], "not_compared")   # declared basis not honoured
            self.assertEqual(r["exit"], 2)                                                     # an expected comparison unperformed

    def test_replay_and_diff(self):
        with tempfile.TemporaryDirectory() as d:
            res = Path(d) / "r.json"
            res.write_text(json.dumps(self.core.run_path(self.EX / "halves_delete.json")))
            out, code = self.core.replay(res)
            self.assertEqual((code, out["identical"]), (0, True))
            tampered = json.loads(res.read_text())
            tampered["experiment"]["sha256"] = "0" * 64
            res.write_text(json.dumps(tampered))
            out, code = self.core.replay(res)
            self.assertEqual((code, out["replayed"]), (2, False))
            a, b = Path(d) / "a.json", Path(d) / "b.json"
            a.write_text(json.dumps(self.core.run_path(self.EX / "halves_delete.json", self.EX / "diagonal.json")))
            b.write_text(json.dumps(self.core.run_path(self.EX / "halves_delete.json", self.EX / "crossed.json")))
            dd = self.core.diff(a, b)
            self.assertEqual(dd["experiment_parts"]["situation"], "differs")
            self.assertIn("compare/counts whole~counted-requested@delete[0,0]", dd["differing_verdicts"])


class ToyBoxAndTrials(unittest.TestCase):
    """The Toy Box (`cascadelab toy`) and implementation trials (`cascadelab trial`), on the acceptance trial:
    the diagonal and crossed families, a counts-only shortcut that fails, its narrowing, witnesses, staleness."""
    EX = ROOT / "examples" / "toybox"
    TR = ROOT / "trials"

    @classmethod
    def setUpClass(cls):
        from cascadelab import toybox, trial, outcomes
        cls.toy, cls.trial, cls.out = toybox, trial, outcomes

    def _copy(self, name):
        d = Path(tempfile.mkdtemp()) / "CascadeLab"
        shutil.copytree(ROOT / "examples", d / "examples")
        shutil.copytree(self.TR / name, d / "trials" / name, ignore=shutil.ignore_patterns("runs", "witnesses"))
        return d / "trials" / name

    def test_determine_present_and_after_deletion(self):
        r = self.toy.determine(self.EX / "counts_after_delete.json")
        self.assertEqual(sorted(r["evidence"]["consistent_situations"]), [[[0, 0], [1, 1]], [[0, 1], [1, 0]]])
        now = r["targets"]["counts by x now"]
        self.assertEqual((now["kind"], now["value"]), ("determination", [[0, 1], [1, 1]]))
        after = r["targets"]["counts by x after deleting (0,0)"]
        self.assertEqual(after["kind"], "alternatives")
        self.assertEqual(sorted(map(self.out.canon, after["values"])),
                         sorted(map(self.out.canon, [[[1, 1]], [[0, 1], [1, 1]]])))
        self.assertEqual({self.out.canon(w["situation"]) for w in after["witnesses"]},
                         {self.out.canon([[0, 0], [1, 1]]), self.out.canon([[0, 1], [1, 0]])})

    def test_find_witness_obstruction_and_stopped(self):
        w = self.toy.determine(self.EX / "find_consistent.json")["find"]
        self.assertEqual(w["kind"], "witness")
        o = self.toy.determine(self.EX / "find_impossible.json")["find"]
        self.assertEqual(o["kind"], "obstruction")
        self.assertTrue(self.out.certified(o))
        st = self.toy.determine(self.EX / "find_impossible.json", budget=5)["find"]
        self.assertEqual((st["kind"], st["searched"]), ("stopped", 5))
        self.assertNotIn("certificate", st)

    def test_judge_kinds(self):
        J = self.out.judge
        self.assertEqual(J({"by": "equal"}, {"kind": "stopped", "reason": "budget"},
                           {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": 4, "domain": 4}}
                           )["verdict"], "inconclusive")
        self.assertEqual(J({"by": "kind"}, {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": 3,
                                                                                   "domain": 4}},
                           {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": 4, "domain": 4}}
                           )["verdict"], "not_comparable")
        chk = lambda inp, w: len(w) == 2
        self.assertEqual(J({"by": "check"}, {"kind": "witness", "value": [1, 2]}, None, chk)["verdict"], "pass")
        self.assertEqual(J({"by": "check"}, {"kind": "witness", "value": [3, 4]}, None, chk)["verdict"], "pass")
        self.assertEqual(J({"by": "check"}, {"kind": "witness", "value": [3]}, None, chk)["verdict"], "fail")
        self.assertEqual(J({"by": "equal"}, {"kind": "alternatives", "values": [1, 2]},
                           {"kind": "alternatives", "values": [2, 1]})["verdict"], "pass")
        self.assertEqual(J({"by": "equal"}, {"kind": "error", "why": "x"}, {"kind": "determination", "value": 1}
                           )["verdict"], "error")

    def test_acceptance_trial(self):
        d = self._copy("counts-under-deletion")
        r = {(x["alternative"], x["workload"]): x for x in self.trial.run(str(d), save_run=True)["runs"]}
        for alt in ("sql-rows@1", "fn-rows@1"):
            for w in ("diagonal", "crossed", "rectangle", "absent-pair-delete"):
                self.assertEqual(r[(alt, w)]["verdict"], "pass", (alt, w))
        self.assertNotIn(("counts-only@1", "crossed"), r)             # retired: not run unless named
        self.assertEqual(r[("counts-only@2", "crossed")]["verdict"], "not_applicable")
        self.assertEqual(r[("counts-only@2", "rectangle")]["verdict"], "pass")
        old = self.trial.run(str(d), alt="counts-only@1", workload="crossed")["runs"][0]
        self.assertEqual(old["verdict"], "fail")
        self.assertEqual(old["first_divergence"]["checkpoint"], "op1")
        self.assertEqual(old["first_divergence"]["got"]["value"], [[1, 1]])
        self.assertEqual(old["first_divergence"]["reference"]["value"], [[0, 1], [1, 1]])
        w = self.trial.witness(next((d / "runs").glob("*counts-only@1__crossed.json")))
        self.assertEqual((w["workload"]["initial"], w["workload"]["ops"]), ([[0, 1]], [["delete", 0, 0]]))
        self.assertIn("statement", w["disputed_promise"])
        # replay of the old version still works and gives the same outcomes
        rep, code = self.trial.replay(next((d / "runs").glob("*counts-only@1__crossed.json")))
        self.assertTrue(rep["same_outcomes"])
        self.assertEqual(code, 0)
        # a changed demand cannot inherit a pass: every run made against the old text goes stale
        t = json.loads((d / "TRIAL.json").read_text())
        t["demands"]["counts-after-deletions"]["statement"] += " Also insertions."
        (d / "TRIAL.json").write_text(json.dumps(t))
        st = {(x["alternative"], x["workload"]): x for x in self.trial.status(str(d))["status"]}
        self.assertEqual(st[("fn-rows@1", "crossed")]["verdict"], "stale")
        self.assertEqual(st[("fn-rows@1", "crossed")]["changed"], ["demand"])
        # counts-after-present-deletions extends the changed demand, so its verdicts go stale too
        self.assertEqual(st[("counts-only@2", "rectangle")]["verdict"], "stale")
        rep, code = self.trial.replay(next((d / "runs").glob("*fn-rows@1__crossed.json")))
        self.assertFalse(rep["replayed"])
        self.assertNotEqual(rep["demand_then"], rep["demand_now"])
        self.assertEqual(code, 1)

    def test_not_applicable_names_the_first_violation(self):
        d = self._copy("counts-under-deletion")
        (d / "workloads" / "two.json").write_text(json.dumps({
            "schema": "CASCADELAB-TRIAL-WORKLOAD-1", "initial": [[0, 0]],
            "ops": [["delete", 0, 0], ["delete", 0, 0], ["delete", 5, 5]]}))
        t = json.loads((d / "TRIAL.json").read_text())
        t["workloads"].append("workloads/two.json")
        (d / "TRIAL.json").write_text(json.dumps(t))
        r = self.trial.run(str(d), alt="counts-only@2", workload="two", save_run=False)["runs"][0]
        self.assertEqual(r["verdict"], "not_applicable")
        self.assertIn("operation 2 ", r["why"])

    def test_branch_retire_and_grounds(self):
        d = self._copy("counts-under-deletion")
        b = self.trial.branch(str(d), "fn-rows@1")
        self.assertEqual((b["created"], b["inherits"]), ("fn-rows@2", "fn-rows@1"))
        st = {(x["alternative"], x["workload"]): x["verdict"] for x in self.trial.status(str(d))["status"]}
        self.assertEqual(st[("fn-rows@2", "crossed")], "unrun")
        # a version is retired by a file of the trial that records its failure, and by nothing else
        ok = self.trial.run(str(d), alt="fn-rows@2", workload="crossed")["runs"][0]
        self.assertEqual(ok["verdict"], "pass")
        passed = next((d / "runs").glob("*fn-rows@2__crossed.json"))
        note = d / "note.json"; note.write_text(json.dumps({"why": "MARKER-7f3a"}))
        other = d / "witnesses" / "counts-only@1__crossed.json"
        for bad in ("MARKER-7f3a because it was slow", "", None, passed, note, d / "README.md", other):
            with self.subTest(failing=str(bad)), self.assertRaises(self.trial.TrialError):
                self.trial.retire(str(d), "fn-rows@2", bad)
        with self.assertRaises(self.trial.TrialError):       # one version's failure retires that version, not its rivals
            self.trial.retire(str(d), "counts-only", other)
        (d / "alternatives" / "fn-rows" / "v2.py").write_text(
            (d / "alternatives" / "counts-only" / "v1.py").read_text())
        self.trial.run(str(d), alt="fn-rows@2", workload="crossed")
        failed = sorted((d / "runs").glob("*fn-rows@2__crossed.json"))[-1]
        r = self.trial.retire(str(d), "fn-rows@2", failed)
        self.assertEqual(r["failing"], f"runs/{failed.name}")
        self.assertNotIn("fn-rows@2", {x["alternative"] for x in self.trial.run(str(d), save_run=False)["runs"]})
        self.assertNotIn("MARKER-7f3a", json.dumps(self.trial.show(str(d))))
        g = self.trial.grounds(str(d))["grounds"][0]
        self.assertEqual(g["state"], "current", g)
        (d / "grounds" / "CountsDelete.lean").write_text((d / "grounds" / "CountsDelete.lean").read_text() + "\n-- x\n")
        g = self.trial.grounds(str(d))["grounds"][0]
        self.assertEqual((g["state"], g["changed"]), ("changed", ["sha256"]))
        self.assertEqual(g["review"]["affected"], ["counts-only@2"])

    def test_distinct_witnesses_and_interrupted_search(self):
        d = self._copy("relation-from-counts")
        r = {(x["alternative"], x["workload"]): x for x in self.trial.run(str(d))["runs"]}
        for alt in ("search-forward@1", "search-backward@1"):
            self.assertEqual(r[(alt, "balanced")]["verdict"], "pass")
            self.assertEqual(r[(alt, "impossible")]["verdict"], "pass")
            self.assertEqual(r[(alt, "interrupted")]["verdict"], "inconclusive")
        got = {self.out.canon(json.loads(next((d / "runs").glob(f"*{a}__balanced.json")).read_text())
                              ["checkpoints"][0]["got"]["value"]) for a in ("search-forward@1", "search-backward@1")}
        self.assertEqual(len(got), 2)                                 # two different acceptable witnesses
        stopped = json.loads(next((d / "runs").glob("*search-forward@1__interrupted.json")).read_text())
        self.assertEqual(stopped["checkpoints"][0]["got"]["kind"], "stopped")

    def test_review_guards(self):
        """Code review of 1.18.0: overrides are not current verdicts; certificates must cover the reference's
        domain; a check that raises is an error; inconsistent evidence determines nothing; names are not paths."""
        d = self._copy("relation-from-counts")
        self.trial.run(str(d), alt="search-forward@1", workload="balanced")
        self.trial.run(str(d), alt="search-forward@1", workload="balanced", limits={"budget": 1})
        st = {(x["alternative"], x["workload"]): x for x in self.trial.status(str(d))["status"]}
        self.assertEqual(st[("search-forward@1", "balanced")]["verdict"], "pass")   # the budget-1 run is a variant
        bad = {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": 0, "domain": 0}}
        ref = {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": 16, "domain": 16}}
        self.assertEqual(self.out.judge({"by": "check"}, bad, ref)["verdict"], "not_comparable")
        small = {"kind": "obstruction", "certificate": {"exhaustive": True, "searched": 4, "domain": 4}}
        self.assertEqual(self.out.judge({"by": "check"}, small, ref)["verdict"], "not_comparable")
        boom = lambda i, w: w[0][0]
        self.assertEqual(self.out.judge({"by": "check"}, {"kind": "witness", "value": [1]}, None, boom)["verdict"],
                         "error")
        tmp = Path(tempfile.mkdtemp())
        (tmp / "s.json").write_text(json.dumps({"schema": "CASCADELAB-TOY-DETERMINE-1", "sorts": [[0, 1], [0, 1]],
                                                "observed": [[5, 5]], "evidence": {"rows": True},
                                                "targets": {"t": {"counts_by": 0}}}))
        r = self.toy.determine(tmp / "s.json")
        self.assertEqual((r["exit"], r["targets"]["t"]["kind"]), (1, "error"))
        for bad_name in ("../x", "a/b", ".hidden"):
            with self.assertRaises(self.trial.TrialError):
                self.trial.new(bad_name, where=tmp)
            with self.assertRaises(self.toy.ToyError):
                self.toy.keep([tmp / "s.json"], bad_name, where=tmp)

    def test_keep_holds_a_runs_files_and_nothing_about_them(self):
        tmp = Path(tempfile.mkdtemp())
        bad = tmp / "packet.json"
        bad.write_text('{"schema": "CASCADELAB-READER-PACKET-1"}')
        with self.assertRaises(self.toy.ToyError):
            self.toy.keep([bad], "x", where=tmp)
        good = tmp / "r.json"
        good.write_text(json.dumps({"observed": [1]}))
        self.toy.keep([good], "k", where=tmp)
        self.assertTrue(self.toy.show(tmp / "k")["behaviour_intact"])
        kept = json.loads((tmp / "k" / "KEPT.json").read_text())
        self.assertEqual([p.name for p in (tmp / "k").iterdir()], ["KEPT.json"])
        self.assertEqual((set(kept), set(kept["behaviour"])),
                         ({"schema", "name", "kept_at", "behaviour", "behaviour_sha256"}, {"files", "environment"}))
        for name in ("reading.md", "reading.txt", "reading", "reading.json"):
            (tmp / name).write_text("MARKER-7f3a: what the run means")
            with self.subTest(file=name), self.assertRaises(self.toy.ToyError):
                self.toy.keep([tmp / name], "m", where=tmp)
        self.assertFalse((tmp / "m").exists())

    def test_no_command_takes_a_remark(self):
        """`toy` and `trial` take names, files and numbers: every option that takes text is listed here."""
        cli = [sys.executable, "-I", "-B", str(ROOT / "bin" / "cascadelab")]
        known = {"toy": {"--budget", "--compare", "--name", "--dir", "--out"},
                 "trial": {"--alt", "--workload", "--timeout", "--limits", "--as", "--demand", "--failing",
                           "--accept", "--dir", "--out"}}
        for cmd, names in known.items():
            text = subprocess.run(cli + [cmd, "--help"], capture_output=True, text=True).stdout
            valued = set(re.findall(r"(--[a-z-]+) [A-Z{]", text))
            self.assertLessEqual(valued, names, cmd)
            for gone in ("--claim", "--interpretation", "--text", "--note", "--reason", "--cmd", "--by"):
                p = subprocess.run(cli + [cmd, "show", "x", gone, "MARKER-7f3a"], capture_output=True, text=True)
                self.assertEqual((p.returncode, "unrecognized arguments" in p.stderr), (2, True), (cmd, gone))

    def test_committed_trial_evidence_is_current(self):
        """The maintained trials' saved runs are current for their files: nothing in them is stale or unrun."""
        for cap in ("counts-under-deletion", "relation-from-counts"):
            for row in self.trial.status(str(self.TR / cap))["status"]:
                self.assertNotIn(row["verdict"], ("stale", "unrun"), (cap, row))


class Observability(unittest.TestCase):
    """CascadeLab 1.6.0: exact linear observability."""
    OBS = FIX / "observability"

    def run_cli(self, spec, *extra):
        p = subprocess.run([sys.executable, "-I", "-B", str(ROOT / "bin" / "cascadelab"), "observability", str(spec), *extra],
                           capture_output=True, text=True, cwd=ROOT.parent)
        return p.returncode, (json.loads(p.stdout) if p.stdout.strip().startswith("{") else p.stdout)

    def test_full_answer_fixtures(self):
        """Every fixture's complete answer (hand-checked) is reproduced; only
        incidental fields (environment: Lab, build, tested digest, spec path) are ignored."""
        for spec in sorted(self.OBS.glob("*.json")):
            if spec.name.endswith(".expected.json"):
                continue
            with self.subTest(fixture=spec.stem):
                rc, out = self.run_cli(spec)
                self.assertEqual(rc, 0, out)
                self.assertIn("environment", out)
                expected = json.loads(spec.with_name(spec.stem + ".expected.json").read_text())
                self.assertEqual(full_answer(out), expected)

    def test_adverse_control_jordan_pbh_diagnostic_is_not_trusted(self):
        """A Jordan target: the row-space PBH condition holds at every eigenvalue, yet no history resolves the
        target. An instrument that answered from that condition would say 'recoverable'; this one must not."""
        from cascadelab.finite import observability as ob
        spec = json.loads((self.OBS / "jordan_adverse.json").read_text())
        t = ob.analyze(spec)["target_recoverable"]
        self.assertTrue(t["pbh_rowspace_diagnostic"]["holds"])
        self.assertIs(t["answer"], False)
        self.assertEqual(t["routes"]["witness"]["witness"], [0, 1, 0])           # a refuting witness exists
        self.assertIsNone(t["recovery_map"])
        for h in range(1, 7):                                                     # every horizon (jordan_not_recoverable)
            self.assertIs(ob.analyze({**spec, "horizon": h})["target_recoverable"]["answer"], False)

    def test_routes_agree_on_random_rational_systems(self):
        """Seeded sample: the rank, invariant-subspace, exact PBH and witness routes never disagree, and a recovery
        map, when given, satisfies R·O = F exactly."""
        import random
        from fractions import Fraction as Fr
        from cascadelab.finite import observability as ob
        rng = random.Random(20261205)
        for t in range(300):
            n, p = rng.randint(1, 4), rng.randint(1, 2)
            spec = {"A": [[rng.choice([0, 0, 0, 1, -1, 2, -2, 3]) for _ in range(n)] for _ in range(n)],
                    "C": [[rng.choice([0, 0, 1, -1, 2]) for _ in range(n)] for _ in range(p)],
                    "F": [[rng.choice([0, 0, 1, -1]) for _ in range(n)]], "witness_bound": 1}
            r = ob.analyze(spec)
            with self.subTest(i=t):
                self.assertTrue(r["state_observable"]["agree"], spec)
                self.assertTrue(r["target_recoverable"]["agree"], spec)
                R = r["target_recoverable"]["recovery_map"]
                if R:
                    O = ob.obs_matrix([[Fr(v) for v in row] for row in spec["A"]],
                                      [[Fr(v) for v in row] for row in spec["C"]], n)
                    RO = [sum(Fr(R[0][i]) * O[i][j] for i in range(len(O))) for j in range(n)]
                    self.assertEqual(RO, [Fr(v) for v in spec["F"][0]])
                # A failing answer carries a certificate; check it independently of the instrument
                O = ob.obs_matrix([[Fr(v) for v in row] for row in spec["A"]],
                                  [[Fr(v) for v in row] for row in spec["C"]], n)
                for key, F in (("state_observable", None), ("target_recoverable", spec["F"])):
                    q = r[key]
                    cert = q.get("failing_certificate")
                    if q["answer"] is False:
                        v = [Fr(x) for x in cert["state_difference"]]
                        self.assertTrue(all(sum(row[j] * v[j] for j in range(n)) == 0 for row in O), spec)
                        fv = v if F is None else [sum(Fr(f[j]) * v[j] for j in range(n)) for f in F]
                        self.assertTrue(any(x != 0 for x in fv), spec)
                        self.assertEqual([Fr(x) for x in cert["target_difference"]], fv)
                    else:
                        self.assertIsNone(cert)

    def test_exact_modes_and_invalid_specs(self):
        from cascadelab.finite import observability as ob
        r = ob.analyze(json.loads((self.OBS / "irrational_mode.json").read_text()))
        self.assertEqual(r["state_observable"]["routes"]["pbh"]["unobservable_modes"], ["x^2 - 2"])
        with tempfile.TemporaryDirectory() as td:
            for bad in ({"A": [[1, 2]], "C": [[1, 0]]}, {"A": [[1.5]], "C": [[1]]}, {"A": [[1]], "C": [[1]], "horizon": 0},
                        {"A": [[1]], "C": [[1]], "B": [[1]]}):
                f = Path(td) / "bad.json"
                f.write_text(json.dumps(bad))
                rc, out = self.run_cli(f)
                self.assertEqual(rc, 4, (bad, out))


@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class NChecksRelease(unittest.TestCase):
    """`nchecks` is required in CI's release tier, where the foundation is compiled
    fresh (a built tree, so the docs and order checks can run). The release tier exports CASCADE_VERIFY_TIER=release;
    elsewhere this test is inapplicable, and receipts from those runs leave `nchecks` to the release tier."""

    def test_release_tier_readme_checks_pass_and_controls_fail(self):
        if os.environ.get("CASCADE_VERIFY_TIER") != "release":
            self.skipTest(INAPPLICABLE + "required only in CI's release tier")
        from cascadelab import nchecks
        s = nchecks.run_all()
        self.assertNotIn("status", s, json.dumps(s, default=str)[:2000])             # it is there only when nothing ran
        self.assertFalse(s["failed"], json.dumps(s["failed"], default=str)[:2000])


class NChecksLists(unittest.TestCase):
    """1.7.3: nchecks takes its tests and controls from the foundation's README (1.0.1's README names a
    test and six controls that N's does not)."""
    README = ("lake env lean tests/A.lean        # a\nlake env lean tests/B.lean\n"
              "for c in X Y \\\n         Z; do\n  ! lake env lean controls/$c.lean   # must fail\ndone\n")

    def test_a_source_that_is_the_lean_alone_runs_no_check_and_says_why(self):
        from unittest.mock import patch
        from cascadelab import nchecks
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, CASCADELAB_N=str(lean_copy(Path(td) / "N"))):
            os.environ.pop("CASCADE_VERIFY_TIER", None)                      # in the release tier the archive is unpacked
            s = nchecks.run_all()
        self.assertEqual((s["status"], s["total"]), ("unavailable", 0))

    def test_what_the_archive_ships_beside_its_lean_is_unpacked_for_the_release_tier(self):
        from cascadelab import nchecks
        if not Path(foundation.current()["archive_path"]).is_file():         # a research checkout does not have it
            self.skipTest(INAPPLICABLE + "the foundation's archive is not in this checkout")
        with tempfile.TemporaryDirectory() as td:
            nchecks.unpack_beside(td)
            self.assertTrue(nchecks.compatibility(Path(td))["compatible"])
            t, c = nchecks.readme_checks(Path(td))                           # the selected foundation's own README
            self.assertIn("tests/CaseBank.lean", t)
            self.assertIn("ConflictingIdentifier", c)
            if FID == "1.0.1":
                self.assertIn("tests/CtorIdxGenuine.lean", t)
                self.assertEqual(len([x for x in c if x.startswith("CtorIdx")]), 6)
            self.assertTrue((Path(td) / "NATIVE" / "LEAN").is_symlink())

    def test_lists_follow_the_readme_and_refuse_when_absent(self):
        from cascadelab import nchecks
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "NATIVE").mkdir()
            (Path(td) / "NATIVE" / "README.md").write_text(self.README)
            t, c = nchecks.readme_checks(td)
            self.assertEqual(t, ["tests/A.lean", "tests/B.lean"] + nchecks.LAB_EXTRA_TESTS)
            self.assertEqual(c, ["X", "Y", "Z"])
            (Path(td) / "NATIVE" / "README.md").write_text("no checks here\n")
            with self.assertRaises(ValueError):
                nchecks.readme_checks(td)


class ContractReview(unittest.TestCase):
    """CascadeLab 1.7.0: a release move with a changed cited module or declaration flags exactly the
    instruments that cite it; a passing self-test never clears the flag; freshness shows both properties apart."""

    def snaps(self):
        from cascadelab import contracts as K
        from cascadelab.registry import CAPABILITIES
        fid = "1.0.1"
        names = sorted({d for c in CAPABILITIES for d in c["cites"]["declarations"]})
        decls = {n: {"typeHash": f"h-{n}", "module": n.rsplit(".", 1)[0], "type_refs": [], "value_refs": []} for n in names}
        decls["Cascade.Helper.deep"] = {"typeHash": "h-deep", "module": "Cascade.Helper", "type_refs": [], "value_refs": []}
        decls["Cascade.Language.sat"]["value_refs"] = ["Cascade.Helper.deep"]       # a cone dependency
        mods = {m: "0" * 64 for c in CAPABILITIES for m in c["cites"]["modules"]}
        mods["LEAN/Cascade/Helper.lean"] = "0" * 64
        old = K.snapshot(CAPABILITIES, decls, mods, "OLD+lean", fid)
        return K, CAPABILITIES, decls, mods, old, fid

    def citing(self, caps, module=None, decl=None):
        return {c["id"] for c in caps
                if ((module and module in c["cites"]["modules"]) or (decl and decl in c["cites"]["declarations"]))}

    def test_changed_cited_module_flags_exactly_its_instruments(self):
        K, caps, decls, mods, old, fid = self.snaps()
        m2 = dict(mods); m2["LEAN/Cascade/Semantics.lean"] = "1" * 64
        r = K.compare(old, K.snapshot(caps, decls, m2, "NEW+lean", fid), caps)
        flagged = {i for i, x in r["instruments"].items() if x["state"] == "review needed"}
        self.assertEqual(flagged, self.citing(caps, module="LEAN/Cascade/Semantics.lean"))
        self.assertTrue(flagged)                                                  # oracle, book1-diff

    def test_fake_declaration_change_and_cone(self):
        import copy
        K, caps, decls, mods, old, fid = self.snaps()
        d2 = copy.deepcopy(decls); d2["Cascade.Language.Question.verdict"]["typeHash"] = "changed"
        r = K.compare(old, K.snapshot(caps, d2, mods, "NEW+lean", fid), caps)
        flagged = {i for i, x in r["instruments"].items() if x["state"] == "review needed"}
        self.assertEqual(flagged, self.citing(caps, decl="Cascade.Language.Question.verdict"))
        d3 = copy.deepcopy(decls); d3["Cascade.Helper.deep"]["typeHash"] = "changed"   # only reachable through sat
        r = K.compare(old, K.snapshot(caps, d3, mods, "NEW+lean", fid), caps)
        flagged = {i for i, x in r["instruments"].items() if x["state"] == "review needed"}
        self.assertEqual(flagged, self.citing(caps, decl="Cascade.Language.sat"))
        self.assertTrue(K.is_aux("Form.Pres.mem_ext.match_1_8") and K.is_aux("X.proof_2") and K.is_aux("_private.X"))
        self.assertFalse(K.is_aux("Cascade.Standin.witnessSpec_join"))
        m3 = dict(mods); m3["LEAN/Cascade/Helper.lean"] = "2" * 64                       # cone body only: advisory
        r = K.compare(old, K.snapshot(caps, decls, m3, "NEW+lean", fid), caps)
        self.assertFalse([i for i, x in r["instruments"].items() if x["state"] == "review needed"])
        self.assertIn("LEAN/Cascade/Helper.lean", r["instruments"]["relational-enum"]["advisory_cone_modules_changed"])

    @unittest.skipUnless(foundation.resolver(), INAPPLICABLE + "standalone Lab: no repository registry")
    def test_freshness_shows_execution_current_and_contract_review_needed(self):
        from cascadelab import receipts as R
        K, caps, decls, mods, old, fid = self.snaps()
        active = R.active_build()[0]
        m2 = dict(mods); m2["LEAN/Cascade/Semantics.lean"] = "1" * 64
        review = K.compare(old, K.snapshot(caps, decls, m2, active, fid), caps)
        with tempfile.TemporaryDirectory() as td:
            K.review_path(review["old"], review["new"], td).write_text(json.dumps(review))
            rec = {"schema": R.SCHEMA, "created_at": "2026-12-05T10:00:00Z", "lab": "t",
                   "build": {"registered": active, "exact": None, "foundation": fid},
                   "instruments": {"oracle": {"outcome": "pass", "tested_digest": R.tested_digest(
                       next(c for c in caps if c["id"] == "oracle"))["digest"]}}}
            (Path(td) / "r.json").write_text(json.dumps(rec))
            st = K.states(caps, root=td, active=active)
            row = R.freshness(caps, ["oracle"], [Path(td) / "r.json"], st)["instruments"]["oracle"]
            self.assertEqual(row["execution"], "current")                 # the self-test passed …
            self.assertEqual(row["contract"]["state"], "review needed")   # … and that clears nothing
            self.assertIn("outstanding contract question", row["use"])
            K.clear(review, "oracle", "meaning-unchanged", "transcription re-read against the new Semantics.lean", "test")
            K.review_path(review["old"], review["new"], td).write_text(json.dumps(review))
            self.assertEqual(K.states(caps, root=td, active=active)["oracle"]["state"], "clear (judged)")
            with self.assertRaises(ValueError):
                K.clear(review, "history", "meaning-unchanged", "x", "y")          # never flagged: nothing to clear


class Receipts(unittest.TestCase):
    """CascadeLab 1.4.0: tested digests, release-rule outcomes, freshness from receipts only."""

    def lab_copy(self, td):
        dst = Path(td) / "lab"
        shutil.copytree(ROOT, dst, ignore=shutil.ignore_patterns("work", "__pycache__", "INPUTS", "receipts"))
        return dst

    def test_digest_covers_own_files_and_imported_shared_code_only(self):
        from cascadelab import receipts as R
        from cascadelab.registry import CAPABILITIES
        cap = {c["id"]: c for c in CAPABILITIES}
        files = R.closure(cap["book1-diff"]["files"])
        for f in ("cascadelab/book1/oracle.py", "cascadelab/native.py", "cascadelab/env.py", "cascadelab/cli.py"):
            self.assertIn(f, files)                      # transitive and shared entry code
        self.assertNotIn("cascadelab/bank/workflow.py", files)   # cli.py's lazy imports are not followed
        with tempfile.TemporaryDirectory() as td:
            lab = self.lab_copy(td)
            before = {i: R.tested_digest(c, lab)["digest"] for i, c in cap.items()}
            (lab / "cascadelab/book1/oracle.py").write_text((lab / "cascadelab/book1/oracle.py").read_text() + "\n# edit\n")
            after = {i: R.tested_digest(c, lab)["digest"] for i, c in cap.items()}
            changed = {i for i in cap if before[i] != after[i]}
            self.assertIn("oracle", changed); self.assertIn("book1-diff", changed); self.assertIn("gen", changed)
            self.assertNotIn("history", changed); self.assertNotIn("bank-sealed", changed)
            (lab / "cascadelab/env.py").write_text((lab / "cascadelab/env.py").read_text() + "\n# shared edit\n")
            again = {i: R.tested_digest(c, lab)["digest"] for i, c in cap.items()}
            for i in ("ask", "dir", "bank-gen9", "verify-n"):            # every instrument importing env.py
                self.assertNotEqual(after[i], again[i], i)
            self.assertEqual(after["history"], again["history"])        # history imports no shared module

    def test_skip_grounds_and_combination(self):
        from cascadelab import receipts as R
        self.assertEqual(R.classify_skip(INAPPLICABLE + "another foundation is selected"), "skip")
        self.assertEqual(R.classify_skip("Lean/N unavailable: UNPERFORMED"), "fail")   # unable to run is a failure
        t = "run_tests.CL03Ledger.test_real_bank_initial_state_unresolved_and_exploratory"
        self.assertEqual(R.classify_skip(R.PROTECTED_ABSENT + "no companion", t), "skip")
        self.assertEqual(R.classify_skip(R.PROTECTED_ABSENT + "no companion", "run_tests.X.test_y"), "fail")
        self.assertEqual(R.combine(["pass", "skip"]), "pass")
        self.assertEqual(R.combine(["pass", "fail", "skip"]), "fail")
        self.assertEqual(R.combine(["skip"]), "skip")

    def receipt(self, d, build, outcome, inst="oracle", digest=None, foundation_id="1.0.1", t="2026-12-05T10:00:00Z",
                tests=None):
        from cascadelab import receipts as R
        from cascadelab.registry import CAPABILITIES
        cap = {c["id"]: c for c in CAPABILITIES}
        r = {"schema": R.SCHEMA, "created_at": t, "lab": "test",
             "build": {"registered": build, "exact": None, "foundation": foundation_id},
             "instruments": {inst: {"outcome": outcome, "tested_digest": digest or R.tested_digest(cap[inst])["digest"],
                                    **({"tests": tests} if tests is not None else {})}}}
        p = Path(d) / f"{build}-{inst}-{t.replace(':', '')}.json"
        p.write_text(json.dumps(r))
        return p

    def state(self, d, inst="oracle"):
        from cascadelab import receipts as R
        from cascadelab.registry import CAPABILITIES
        return R.freshness(CAPABILITIES, [inst], [d])["instruments"][inst]

    @unittest.skipUnless(foundation.resolver(), INAPPLICABLE + "standalone Lab: no repository registry")
    def test_freshness_states_latest_wins_and_digest_bound(self):
        from cascadelab import receipts as R
        active = R.active_build()[0]
        with tempfile.TemporaryDirectory() as d:
            self.assertEqual(self.state(d)["execution"], "unchecked")
            self.receipt(d, active, "pass", t="2026-12-05T10:00:00Z")
            self.assertEqual(self.state(d)["execution"], "current")
            self.receipt(d, active, "fail", t="2026-12-05T11:00:00Z")            # a later failure overrides
            self.assertEqual(self.state(d)["execution"], "incompatible")
            self.receipt(d, active, "pass", t="2026-12-05T12:00:00Z")
            self.assertEqual(self.state(d)["execution"], "current")
        with tempfile.TemporaryDirectory() as d:                               # another source: unchecked
            self.receipt(d, active, "pass", digest="0" * 64)
            self.assertEqual(self.state(d)["execution"], "unchecked")
        with tempfile.TemporaryDirectory() as d:                               # only skipped on the active build
            self.receipt(d, active, "skip")
            self.assertEqual(self.state(d)["execution"], "unchecked")

    @unittest.skipUnless(foundation.resolver(), INAPPLICABLE + "standalone Lab: no repository registry")
    def test_protected_bank_test_needs_a_pass_where_the_companion_lives(self):
        """Shared-copy receipts (which skip the real-bank test) leave the bank instruments
        unchecked; a receipt where the companion lives, with that test passing, makes them current."""
        from cascadelab import receipts as R
        from cascadelab.bank import workflow as W
        active = R.active_build()[0]
        t = "run_tests.CL03Ledger.test_real_bank_initial_state_unresolved_and_exploratory"
        for inst in ("bank-portable", "bank-roles"):
            with self.subTest(inst=inst), tempfile.TemporaryDirectory() as d:
                self.receipt(d, active, "pass", inst=inst, tests=[{"test": t, "outcome": "skip"}])
                st = self.state(d, inst)
                self.assertEqual(st["execution"], "unchecked")
                self.assertIn("needs a passing receipt", st["why"])
                self.receipt(d, active, "pass", inst=inst, t="2026-12-05T11:00:00Z", tests=[{"test": t, "outcome": "pass"}])
                self.assertEqual(self.state(d, inst)["execution"], "current")
                self.receipt(d, active, "pass", inst=inst, t="2026-12-05T12:00:00Z", tests=[{"test": t, "outcome": "skip"}])
                self.assertEqual(self.state(d, inst)["execution"], "current")      # a later shared-copy run keeps it
        with tempfile.TemporaryDirectory() as d:                                   # unrelated instruments: unaffected
            self.receipt(d, active, "pass")
            self.assertEqual(self.state(d)["execution"], "current")
        with tempfile.TemporaryDirectory() as d:                                   # where the companion is: not skipped
            z = Path(d) / "companion.zip"; z.write_bytes(b"x")
            old = os.environ.get("CASCADE_BANK_ARCHIVE")
            os.environ["CASCADE_BANK_ARCHIVE"] = str(z)
            try:
                self.assertTrue(W.companion_present())
            finally:
                os.environ.pop("CASCADE_BANK_ARCHIVE") if old is None else os.environ.__setitem__("CASCADE_BANK_ARCHIVE", old)

    def test_receipt_rolls_tests_up_per_instrument(self):
        from cascadelab import receipts as R
        from cascadelab.registry import CAPABILITIES
        recs = [("LabSource.test_registry_examples_run", "oracle", "pass", ""),
                ("OracleSemantics.test_cap_is_resource_not_answer", None, "pass", ""),
                ("LabSource.test_registry_examples_run", "history", "pass", ""),
                ("History.test_listed_encoding_shape", None, "fail", "boom"),
                ("LabSource.test_registry_examples_run", "nchecks", "skip", INAPPLICABLE + "required elsewhere"),
                ("Receipts.test_skip_grounds_and_combination", None, "pass", "")]
        r = R.build_receipt(recs, CAPABILITIES, only=["oracle", "history", "nchecks"])
        self.assertEqual(r["instruments"]["oracle"]["outcome"], "pass")
        self.assertEqual(r["instruments"]["history"]["outcome"], "fail")
        self.assertEqual(r["instruments"]["nchecks"]["outcome"], "skip")
        self.assertEqual(r["shared_tests"]["outcome"], "pass")
        self.assertEqual(r["overall"], "fail")
        self.assertEqual(len(r["instruments"]["oracle"]["tested_digest"]), 64)

    def test_only_example_subtests_speak_for_an_instrument(self):   # a 1.5.0 pre-merge regression
        class Fake(unittest.TestCase):
            def test_shape(self):
                with self.subTest(instrument="nchecks"):
                    pass
        r = ReceiptResult(open(os.devnull, "w"), True, 0)
        unittest.defaultTestLoader.loadTestsFromTestCase(Fake).run(r)
        self.assertTrue(all(inst is None for _, inst, _, _ in r.records), r.records)

    def test_receipt_requires_lean(self):
        """Without --lean a receipt is refused, except for a targeted run of python-only instruments (1.8.0: the
        protected-bank receipt, made where the companion lives, needs no Lean)."""
        for only in (["--only", "oracle"], ["--only", "history,oracle"], []):
            p = subprocess.run([sys.executable, "-I", "-B", str(ROOT / "tests" / "run_tests.py"), "--receipt", "-",
                                *only], capture_output=True, text=True)
            self.assertEqual(p.returncode, 4, (only, p.stdout[-400:]))


class FoundationSelection(unittest.TestCase):
    """CascadeLab 1.1.0: one foundation context; source-bound locations; no silent substitution."""
    L = [sys.executable, "-I", "-B", str(ROOT / "bin" / "cascadelab")]

    def run_lab(self, *args, extra_env=None):
        e = dict(os.environ); e.pop("CASCADE_FOUNDATION", None); e.update(extra_env or {})
        return subprocess.run(self.L + list(args), capture_output=True, text=True, env=e)

    @unittest.skipUnless(foundation.resolver(), INAPPLICABLE + "standalone Lab: no repository registry")
    def test_default_is_the_recorded_adoption_and_explicit_selection_is_reported(self):
        v = foundation.resolver().load(foundation.REPO)
        st = json.loads(self.run_lab("status").stdout)["foundation"]
        self.assertEqual((st["id"], st["selected_by"]), (v["cascade"]["releases"][v["cascade"]["active_release"]]["source"], "VERSIONS.json active_release"))
        build = os.environ.get("CASCADE_BUILD_ID") if os.environ.get("CASCADE_SOURCE") else None
        mounted = build and v["cascade"]["releases"][build.split("+")[0]]["source"]     # a server job's own foundation
        for fid in v["foundations"]:
            st = json.loads(self.run_lab("--foundation", fid, "status").stdout)
            self.assertEqual((st["foundation"]["id"], st["foundation"]["selected_by"]), (fid, "explicit --foundation"))
            if fid == mounted:
                self.assertEqual(st["n_root"], os.environ["CASCADE_SOURCE"])
            else:
                self.assertIn(f"{fid}-{v['foundations'][fid]['native_manifest_sha256'][:16]}", st["n_root"])
        p = self.run_lab("--foundation", "no-such-foundation", "status")
        self.assertEqual(p.returncode, 2); self.assertIn("unknown foundation", p.stderr)

    @unittest.skipUnless(foundation.resolver(), INAPPLICABLE + "standalone Lab: no repository registry")
    def test_another_foundations_tree_never_verifies_as_the_selected_one(self):
        v = foundation.resolver().load(foundation.REPO)
        with tempfile.TemporaryDirectory() as td:
            (Path(td) / "NATIVE").mkdir()
            (Path(td) / "NATIVE_MANIFEST.sha256").write_text("")
            for fid in v["foundations"]:
                r = json.loads(self.run_lab("--foundation", fid, "verify-n", "--root", td).stdout)
                self.assertFalse(r["ok"]); self.assertEqual(r["foundation"], fid)
                self.assertIn(fid, r["error"])

    def test_setup_verifies_the_whole_archive_and_extracts_the_lean_alone(self):
        import zipfile
        from unittest.mock import patch
        files = {"LEAN/A.lean": b"theorem a : True := trivial\n", "LEAN/tests/B.lean": b"", "README.md": b"MARKER-7f3a",
                 "BOOK/BookI.md": b"MARKER-7f3a", "BOOK/technical/01.md": b"MARKER-7f3a", "BENCH/README.md": b"MARKER-7f3a"}
        man = "".join(f"{env.sha256_bytes(b)}  ./{n}\n" for n, b in files.items()).encode()

        def setup(td, inside):
            z = Path(td) / "f.zip"
            with zipfile.ZipFile(z, "w") as f:
                for n, b in inside.items():
                    f.writestr(n, b)
            c = {"id": "SYN", "selected_by": "test", "archive_path": str(z), "archive_sha256": env.sha256_file(z),
                 "native_manifest_sha256": env.sha256_bytes(man), "native_files": len(files)}
            with patch.object(foundation, "current", lambda: c), patch.object(foundation, "identity", lambda: {}), \
                 patch.object(env, "server_build", lambda: None), patch.object(env, "lean_version", lambda: "none"), \
                 patch.object(foundation, "work_dir", lambda: Path(td) / "work"), patch.dict(os.environ):
                os.environ.pop("CASCADELAB_N", None)
                r = env.setup()
                root = foundation.default_root()
                return r, root, sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file())
        whole = {f"NATIVE/{n}": b for n, b in files.items()} | {"NATIVE_MANIFEST.sha256": man}
        lean = ["NATIVE/LEAN/A.lean", "NATIVE/LEAN/tests/B.lean", "NATIVE_MANIFEST.sha256"]
        with tempfile.TemporaryDirectory() as td:
            for _ in range(2):                                                    # and a second setup finds it so
                r, root, there = setup(td, whole)
                self.assertEqual((r["archive_members"]["ok"], r["archive_members"]["checked"]), (True, len(files)), r)
                self.assertEqual(there, lean)
                v = r["verify_before_build"]
                self.assertEqual((v["ok"], v["part"], v["checked"]), (True, "NATIVE/LEAN", 2), v)
            (root / "NATIVE/BOOK").mkdir()                                        # what a whole extraction left there
            (root / "NATIVE/BOOK/BookI.md").write_bytes(files["BOOK/BookI.md"])
            r, _, there = setup(td, whole)
            self.assertEqual((there, r["verify_before_build"]["ok"]), (lean, True))
        for name, inside in {"changed": whole | {"NATIVE/BOOK/BookI.md": b"other"},   # a file that is not extracted counts too
                             "missing": {n: b for n, b in whole.items() if n != "NATIVE/README.md"},
                             "unlisted": whole | {"NATIVE/BOOK/x.md": b""}, "unsafe": whole | {"../x": b""},
                             "manifest": whole | {"NATIVE_MANIFEST.sha256": man + b"\n"}}.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as td:
                r, _, there = setup(td, inside)
                self.assertFalse(r["archive_members"]["ok"])
                self.assertIn("error", r)
                self.assertEqual(there, [])

    def test_records_name_the_foundation_in_force(self):
        from cascadelab import run as R
        with tempfile.TemporaryDirectory() as td:
            rec = R.record(Path(td) / "r.json", setting="s", question="q", instrument="i", result="r")
        c = foundation.current()
        self.assertEqual((rec["cascade"]["foundation"], rec["cascade"]["archive_sha256"]), (c["id"], c["archive_sha256"]))

    def test_restore_branch_flag_is_refused_not_ignored(self):
        with tempfile.TemporaryDirectory() as td:
            p = self.run_lab("bank", "restore", str(Path(td) / "none.json"), str(Path(td) / "wd"), "--branch", "b")
        self.assertEqual(p.returncode, 3); self.assertIn("bank branch", p.stderr)

    def test_missing_protected_companion_is_named_not_guessed(self):
        with tempfile.TemporaryDirectory() as td:
            p = self.run_lab("bank", "init", str(Path(td) / "wd"), extra_env={"CASCADE_HOME": td})
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("protected", p.stdout + p.stderr)


class CritiqueRegressions(unittest.TestCase):
    """Regressions of the instruments."""
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]

    def cli(self, *args, cwd=None):
        return subprocess.run(self.L + list(args), capture_output=True, text=True, cwd=cwd, env=env.tool_env())

    def prereg(self, td, pid, batch, kind="evaluation", seed="s1", domain="water"):
        pr = {"prereg_id": pid, "claim": "c", "scope": "s", "candidate_sha256": "b" * 64, "counterexample_criterion": "x",
              "kind": kind, "batch_id": batch, "seed": seed, "commission": "CL01-TEST", "role": "lead",
              "participant_id": "lead-1", "purpose": "test",
              "rule": {"slots": [{"name": "w", "where": {"domains": [domain]}}]}}
        f = Path(td) / f"{pid}.json"; f.write_text(json.dumps(pr)); return f

    def test_B1_I6_relative_wd_and_exit_propagation(self):
        with tempfile.TemporaryDirectory() as td:
            self.assertEqual(self.cli("bank", "init-synthetic", "rel/wd", cwd=td).returncode, 0)
            st = self.cli("bank", "status", "rel/wd", cwd=td)
            self.assertEqual(st.returncode, 0, st.stderr)
            self.assertIn('"validate_exit": 0', st.stdout)
            self.assertNotEqual(self.cli("bank", "open-batch", "rel/wd", "NO_SUCH", cwd=td).returncode, 0)
            self.assertNotEqual(self.cli("bank", "close-batch", "rel/wd", "NO_SUCH", "--outcome", "failed", cwd=td).returncode, 0)

    def test_I4_preregistration_tamper_refused(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd)
            bank.preregister(wd, self.prereg(td, "P1", "B1"))
            good = (wd / "LEDGER.json").read_bytes()
            L = json.loads(good)
            L["events"][-1]["file_sha256"] = "0" * 64           # v2: a ledger edit breaks the chain -> refused
            (wd / "LEDGER.json").write_text(json.dumps(L))
            with self.assertRaises(SystemExit):
                bank.select(wd, "P1")
            (wd / "LEDGER.json").write_bytes(good)
            r = bank.select(wd, "P1")
            self.assertEqual(json.loads(r["stdout"])["result"]["seed"], "s1")
            p = wd / "prereg" / "P2.json"
            bank.preregister(wd, self.prereg(td, "P2", "B2"))
            p.chmod(0o644); p.write_text(p.read_text().replace('"s1"', '"SHOPPED"'))
            with self.assertRaises(SystemExit):
                bank.select(wd, "P2")

    def test_I5_concurrent_selects_both_recorded(self):
        import threading
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=24)
            bank.preregister(wd, self.prereg(td, "PA", "BA"))
            bank.preregister(wd, self.prereg(td, "PB", "BB", seed="s2"))
            ts = [threading.Thread(target=bank.select, args=(wd, x)) for x in ("PA", "PB")]
            [t.start() for t in ts]; [t.join() for t in ts]
            L = json.loads((wd / "LEDGER.json").read_text())
            self.assertEqual(sorted(e["batch"] for e in L["events"] if e["event"] == "select"), ["BA", "BB"])
            d = json.loads((wd / "working" / "collection.json").read_text())
            fams = [x["family"] for b in d["batches"] for x in b["selected"]]
            self.assertEqual(len(fams), len(set(fams)))           # the second draw excluded the first's family

    def test_I7_label_in_collection(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd)
            bank.preregister(wd, self.prereg(td, "P1", "B1"))
            bank.select(wd, "P1")
            self.assertIn("exploratory", (wd / "working" / "collection.json").read_text())

    def test_I2_spec_coercion_rejected(self):
        s = json.loads((ROOT / "examples" / "relational_implication.json").read_text())
        for bad in ({"0": "1"}, {"0": 1.5}, {"0": -1}):
            t = copy.deepcopy(s); t["family"]["interval"]["const"] = bad
            with self.assertRaises(fr.SpecError):
                fr.validate_spec(t)
        t = copy.deepcopy(s); t["const_sort"] = {"0": 0, "00": 0}
        with self.assertRaises(fr.SpecError):
            fr.validate_spec(t)
        with tempfile.TemporaryDirectory() as td:
            t = copy.deepcopy(s); t["family"]["interval"]["const"] = {"0": "1"}
            f = Path(td) / "s.json"; f.write_text(json.dumps(t))
            self.assertEqual(self.cli("relational", str(f), "--no-lean").returncode, 4)

    def test_I1_pairing_by_position(self):
        from cascadelab.book1.differential import _pair
        qs = [{"body": "tt"}, {"body": "ff"}]
        reps = [{"name": "", "class": "answer"}, {"name": "", "class": "refusal"}]
        self.assertEqual([r["class"] for _, _, r in _pair(reps, qs)], ["answer", "refusal"])
        self.assertIsNone(_pair(reps[:1], qs)[1][2])             # a missing line is reported, not invented

    def test_M1_bijection_on_all_named_bearers(self):
        doc = {"input": tiny([[0]]), "queries": [{"name": "e", "body": ["exists", 5]}]}
        d2, info = transform.relabel_bearers(doc, 3)
        self.assertEqual(sorted(info["map"]), sorted(set(info["map"].values())))
        self.assertIn(5, info["map"])
        a, b = oracle.ask(doc["input"], doc["queries"][0]), oracle.ask(d2["input"], d2["queries"][0])
        self.assertEqual(a["possible"], b["possible"])

    def test_M9_transform_inapplicable_is_loud(self):
        doc = {"input": tiny([[0, None]]), "queries": [{"body": ["denotes", 0]}]}
        doc["input"]["nDesc"] = 3
        with self.assertRaises(ValueError):
            transform.permute_descriptions(doc, 1)

    @unittest.skipUnless(lean_ready(), "Lean/N unavailable: UNPERFORMED")
    def test_B2_relational_failure_exits_nonzero(self):
        r = self.cli("relational", str(ROOT / "examples" / "relational_implication.json"), "--kernel", "--timeout", "1")
        self.assertEqual(r.returncode, 2, r.stdout[-400:])
        self.assertIn('"execution_failed"', r.stdout)
        self.assertIn('"unperformed"', r.stdout)

    @unittest.skipUnless(lean_ready(), "Lean/N unavailable: UNPERFORMED")
    def test_I3_python_cap_not_a_disagreement(self):
        s = {"arity": {"0": [0]}, "const_sort": {"0": 0}, "family": {"interval": {"dom": {"0": list(range(21))},
             "const": {"0": 0}, "known": {}, "open": [[0, [i]] for i in range(21)], "constraints": []}},
             "question": {"presup": "tt", "body": ["rel", 0, [{"c": 0}]]}}
        with tempfile.TemporaryDirectory() as td:
            f = Path(td) / "big.json"; f.write_text(json.dumps(s))
            r = self.cli("relational", str(f))
            self.assertEqual(r.returncode, 0, r.stdout[-400:])
            self.assertIn('"not_compared"', r.stdout)

    @unittest.skipUnless(lean_ready(), "Lean/N unavailable: UNPERFORMED")
    def test_B3_M2_failed_transforms_and_reference_mode(self):
        from cascadelab.book1 import differential
        short = {"input": tiny([[0, None]]), "queries": [{"name": "a", "body": ["denotes", 0]}]}
        short["input"]["nDesc"] = 3
        rep = differential.differential([("short", short)], transforms=[("permute_descriptions", 1)])
        self.assertIn("transform:inapplicable", rep["summary"])
        self.assertIn("transform:inapplicable", rep["failing"])  # a requested check that could not run fails the command
        doc = json.loads((FIX / "book1_small.json").read_text())
        rep = differential.differential([("small", doc)], modes=("reference",))
        self.assertEqual(rep["failing"], [], rep["summary"])



@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class CL03Directory(unittest.TestCase):
    """Source-bound directory: binding, staleness, lookups, later-assembly extension, conflicts."""
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]

    @classmethod
    def setUpClass(cls):
        from cascadelab.directory import build, query
        cls.build, cls.q = build, query
        d = query.default_indexes()
        try:
            if not d or query.Index(d[0]).id != FID:
                build.build_n()                               # ≈2 min once per foundation; reused afterwards
                d = query.default_indexes()
        except SystemExit as e:                               # a refusal fails this class, never the whole run (1.3.0)
            raise RuntimeError(f"directory build refused: {e}") from None
        cls.nidx = d[0]

    def cli(self, *args):
        return subprocess.run(self.L + [str(a) for a in args], capture_output=True, text=True, env=env.tool_env())

    def test_cited_declarations_exist(self):                 # 1.5.0: the index's `cites` name real declarations
        from cascadelab.registry import CAPABILITIES
        idx = self.q.Index(self.nidx)
        for c in CAPABILITIES:
            for d in c["cites"]["declarations"]:
                with self.subTest(instrument=c["id"], declaration=d):
                    self.assertIn(d, idx.decls, f"{d} is not declared in {FID}")

    def test_fresh_bound_and_from_the_lean_alone(self):
        c = self.q.check(self.nidx)
        self.assertTrue(c["fresh"], c["problems"])
        m = json.loads((self.nidx / "META.json").read_text())
        self.assertEqual({p.name for p in self.nidx.iterdir()},
                         {"META.json", "decls.jsonl", "modules.json", "entrypoints.json"})
        with tempfile.TemporaryDirectory() as td:            # from the Lean alone, the same index
            src = lean_copy(Path(td) / "source")
            (src / "NATIVE" / "LEAN" / ".lake").symlink_to(env.n_lean_dir() / ".lake")
            r = self.build.build_n(src, Path(td) / "ix", register=False)
            self.assertEqual(json.loads((Path(r["index"]) / "META.json").read_text())["files"], m["files"])
        self.assertEqual(m["coverage"]["declmap_missing_from_trace"], [])
        self.assertEqual(m["coverage"]["declmap_trace_disagreements"], [])
        self.assertEqual(m["source"]["archive_sha256"], foundation.current()["archive_sha256"])
        self.assertEqual((m["assembly"]["id"], m["assembly"]["kind"]), (FID, "native"))

    def test_stale_or_tampered_index_refused(self):
        with tempfile.TemporaryDirectory() as td:
            cp = Path(td) / "ix"; shutil.copytree(self.nidx, cp)
            m = json.loads((cp / "META.json").read_text())
            m["source"]["native_manifest_sha256"] = "0" * 64
            (cp / "META.json").write_text(json.dumps(m))
            self.assertFalse(self.q.check(cp)["fresh"])
            self.assertEqual(self.cli("dir", "find", "SuffOn", "--index", cp).returncode, 3)
            r = self.cli("dir", "find", "SuffOn", "--index", cp, "--allow-stale")
            self.assertEqual(r.returncode, 0); self.assertIn("STALE", r.stdout)
            cp2 = Path(td) / "ix2"; shutil.copytree(self.nidx, cp2)
            with open(cp2 / "decls.jsonl", "a") as f:
                f.write(json.dumps({"name": "Cascade.Invented", "kind": "theorem"}) + "\n")
            self.assertFalse(self.q.check(cp2)["fresh"])

    def test_wrong_source_refused(self):
        with tempfile.TemporaryDirectory() as td:
            dst = lean_copy(Path(td) / "N")
            f = dst / "NATIVE" / "LEAN" / "Cascade" / "Sufficiency.lean"
            f.write_text(f.read_text().replace("factors through", "factorises through"))
            c = self.q.check(self.nidx, n_root=dst)
            self.assertFalse(c["fresh"]); self.assertIn("bytes do not match", " ".join(c["problems"]))
            with self.assertRaises(SystemExit):
                self.build.build_n(dst, Path(td) / "out")

    def test_lookups_missing_ambiguous_absent(self):
        r = json.loads(self.cli("dir", "show", "cback_graph_iff", "--source-lines", "5").stdout)
        self.assertEqual(r["name"], "Organization.Correspondence.cback_graph_iff")
        p = self.cli("dir", "show", "Cascade.Sufficiency.SuffOnRenamed")
        self.assertEqual(p.returncode, 4); self.assertIn("not found", p.stdout)
        p = self.cli("dir", "show", "comp")
        self.assertEqual(p.returncode, 4); self.assertIn("ambiguous", p.stdout)
        p = self.cli("dir", "find", "zzq-no-such-notion")
        self.assertEqual(json.loads(p.stdout)["total"], 0)
        self.assertIn("not evidence of absence", p.stdout)
        u = json.loads(self.cli("dir", "uses", "Organization.Correspondence.push_comp_eq_of_back_via_graph").stdout)
        self.assertIn("Organization.Correspondence.cback_graph_iff", u["value_refs"])
        m = json.loads(self.cli("dir", "module", "Cascade.Sufficiency", "--limit", "3").stdout)
        self.assertEqual(m["decls_shown"], 3); self.assertIn("not a mathematical relationship", m["note"])

    def test_uses_never_answers_for_one_of_two_same_named_declarations(self):
        ixs = [self.q.Index(self.nidx)]
        class Fake:                                              # same name, other type, in a second assembly
            id, status, stale = "Clash", "provisional", False
            decls = {"Cascade.Sufficiency.SuffOn": {"name": "Cascade.Sufficiency.SuffOn", "kind": "def", "module": "X",
                     "typeHash": "1", "typeSha256": "x", "type": "Nat", "type_refs": [], "value_refs": [], "path": "X.lean",
                     "line": 1, "doc": ""}}
            modules = {}
        u = self.q.uses("Cascade.Sufficiency.SuffOn", ixs + [Fake()])
        self.assertEqual(sorted(u["CONFLICT_same_name_different_type"]), sorted(["Clash", FID]))
        self.assertEqual(len(u["per_assembly"]), 2)

    def test_later_assembly_extension_and_conflict(self):
        from cascadelab.directory import build
        fx = FIX / "cl03" / "later_book"
        with tempfile.TemporaryDirectory() as td:
            od = Path(td) / "olean"
            lp = build.lean_path(env.n_lean_dir(), extra=[od])
            for mod in ("LaterBookFixture.Probe", "ConflictFixture.Clash"):
                rel = mod.replace(".", "/")
                (od / rel).parent.mkdir(parents=True, exist_ok=True)
                e = env.tool_env(); e["LEAN_PATH"] = lp
                p = subprocess.run([str(env.lean_bin_dir() / "lean"), "-o", str(od / (rel + ".olean")), "-R", str(fx),
                                    str(fx / (rel + ".lean"))], cwd=str(fx), capture_output=True, text=True, env=e)
                self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            a = build.build_assembly("LaterFixtureT", "provisional", fx, ["LaterBookFixture.Probe"], ["LaterBookFixture"],
                                     od, out=Path(td) / "later", register=False)
            b = build.build_assembly("ConflictT", "provisional", fx, ["ConflictFixture.Clash"], ["ConflictFixture"],
                                     od, out=Path(td) / "clash", register=False)
            ixs = [self.q.Index(self.nidx), self.q.Index(a["index"]), self.q.Index(b["index"])]
            for ix in ixs[1:]:
                ix.source_root = fx
                self.assertTrue(self.q.check(ix)["fresh"], self.q.check(ix)["problems"])
            r = self.q.show("Cascade.Sufficiency.SuffOn", ixs, source_lines=0)
            self.assertEqual(len(r["records"]), 2)                                     # never merged
            self.assertEqual(sorted(r["CONFLICT_same_name_different_type"]), sorted(["ConflictT", FID]))
            self.assertIn("provisional", r["records"][1]["assembly"])
            u = self.q.used_by("Cascade.Sufficiency.suffOn_mono", ixs)
            self.assertIn("LaterBookFixture.probe_restrict", [x["name"] for x in u["used_by"]])
            for reserved in {FID}:                          # foundation ids are reserved for native indexes
                with self.assertRaises(SystemExit):
                    build.build_assembly(reserved, "canonical", fx, ["LaterBookFixture.Probe"], ["LaterBookFixture"], od,
                                         out=Path(td) / "x", register=False)


@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class LeanRunner(unittest.TestCase):
    """The Lean runner reads axioms itself: a line a file prints about them is never believed."""
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]

    def test_lean_runner_ignores_printed_axiom_claims(self):
        p = subprocess.run(self.L + ["lean", str(FIX / "cl03" / "SorrySpoof.lean")], capture_output=True,
                           text=True, env=env.tool_env())
        r = json.loads(p.stdout)
        self.assertEqual(r["axiom_status"]["CL03Adv.claimed2"], "uses_sorry")
        self.assertEqual(r["axioms_printed_by_file_untrusted"]["CL03Adv.claimed2"], [])


class CL03Ledger(unittest.TestCase):
    """Portable ledger, branches, journal, roles, reader packets (synthetic fixtures; real bank only for
    identity/import checks — no live draw, no narrative opened)."""
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]

    def cli(self, *args, extra_env=None):
        e = env.tool_env()
        e.update(extra_env or {})
        return subprocess.run(self.L + [str(a) for a in args], capture_output=True, text=True, env=e)

    def pr(self, td, pid, batch, role="lead", part="lead-1", seed="s1", kind="evaluation", repair_of=None, slots=None):
        p = {"prereg_id": pid, "claim": "c", "scope": "s", "candidate_sha256": "b" * 64, "counterexample_criterion": "x",
             "kind": kind, "batch_id": batch, "seed": seed, "commission": "CL03-SYN", "role": role,
             "participant_id": part, "purpose": "synthetic test",
             "rule": {"slots": slots or [{"name": "w", "where": {"domains": ["water"]}}, {"name": "f", "where": {"domains": ["fire"]}}]}}
        if repair_of:
            p["repair_of"] = repair_of
            p["regressions"] = ["SYN-1"]
        f = Path(td) / f"{pid}.json"
        f.write_text(json.dumps(p))
        return f

    def drawn(self, wd, td, pid, batch, **kw):
        bank.preregister(wd, self.pr(td, pid, batch, **kw))
        r = bank.select(wd, pid)
        self.assertEqual(r["exit"], 0, r["stderr"])
        return [x["family"] for x in json.loads(r["stdout"])["result"]["selected"]]

    def test_relocation_identical_history_and_continuation(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "a" / "wd"; bank.init_synthetic(wd, n_cases=40)
            self.drawn(wd, td, "P1", "B1")
            bank.open_batch(wd, "B1")
            snap = Path(td) / "s.json"
            ex = P.export(wd, snap, handoff=True)
            raw = snap.read_text()
            self.assertNotIn("Synthetic situation", raw)                       # no narratives in the snapshot
            self.assertIn("SYNTHETIC TEST LEDGER", raw)
            self.assertTrue(P.validate_snapshot(snap)["ok"])
            new = Path(td) / "elsewhere" / "deeper" / "wd2"
            P.restore(snap, new)
            L0 = json.loads((wd / "LEDGER.json").read_text())["events"]
            L1 = json.loads((new / "LEDGER.json").read_text())["events"]
            self.assertEqual(L1[:len(L0)], L0)                                 # identical history
            self.assertEqual(L1[-1]["event"], "restored")
            self.assertEqual((new / "working" / "collection.json").read_bytes(), (wd / "working" / "collection.json").read_bytes())
            self.assertNotIn(str(td), (new / "LEDGER.json").read_text())       # relative paths only
            self.drawn(new, td, "P2", "B2", seed="s9")                          # continues
            st = bank.status(new, trust=ex["head"])
            self.assertTrue(st["ok"]); self.assertEqual(st["anchored_through"], ex["seq"])

    def test_duplicate_import_is_idempotent_and_conflicts_reported(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=20)
            orig = json.loads((wd / "original" / "cases" / "collection.json").read_text())["cases"]
            meta = {"batches": [{"batch_id": "H1", "source_archive": "hist.zip", "archive_sha256": "a" * 64,
                                 "source_path": "sel.json", "selection_sha256": "c" * 64, "seed": "x", "algorithm": "v4",
                                 "selected": [{"id": orig[0]["id"], "family": orig[0]["family"], "original_sha256": orig[0]["original_sha256"]},
                                              {"id": "SYN-NOPE", "family": "ghost-family", "original_sha256": "d" * 64}]}],
                    "known_families_to_reconcile": ["syn-family-3"]}
            m = Path(td) / "meta.json"; m.write_text(json.dumps(meta))
            r1 = bank.import_history(wd, m)
            r2 = bank.import_history(wd, m)
            self.assertEqual(r1["usage_notes_added"], 1)
            self.assertEqual(r2["usage_notes_added"], 0)
            self.assertEqual(len(r2["repeat_of_seq"]), 1)
            self.assertEqual([c["case_id"] for c in r1["conflicts"]], ["SYN-NOPE"])
            L = json.loads((wd / "LEDGER.json").read_text())
            st = bank.state(L)
            self.assertEqual(len(st["basis"]), 1)                                # basis not duplicated
            self.assertIn("ghost-family", st["excluded"])                        # conflicting family still excluded
            self.assertIn("syn-family-3", st["excluded"])

    def test_interrupted_write_recovered_exposure_kept(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=40)
            bank.preregister(wd, self.pr(td, "P1", "B1"))
            r = self.cli("bank", "select", wd, "P1", extra_env={"CASCADELAB_TEST_CRASH_AFTER_SAMPLER": "select"})
            self.assertEqual(r.returncode, 77)
            self.assertTrue((wd / ".journal.json").exists())
            st = bank.status(wd)
            self.assertTrue(st["journal_pending"]); self.assertFalse(st["working_matches_last_event"])
            bank.preregister(wd, self.pr(td, "P2", "B2", seed="s2"))           # any command recovers first
            L = json.loads((wd / "LEDGER.json").read_text())
            rec = [e for e in L["events"] if e["event"] == "recovered_interrupted"]
            self.assertEqual(len(rec), 1)
            self.assertEqual(rec[0]["changes"]["new_batches"][0]["batch"], "B1")
            fams = set(rec[0]["changes"]["new_batches"][0]["families"])
            self.assertTrue(fams <= bank.state(L)["excluded"])
            self.assertFalse((wd / ".journal.json").exists())
            self.assertTrue(bank.status(wd)["ok"])
            # an interruption before the sampler changed anything is recorded too (attempt kept)
            r = self.cli("bank", "open-batch", wd, "NO-SUCH", extra_env={"CASCADELAB_TEST_CRASH_AFTER_SAMPLER": "open_batch"})
            self.assertEqual(r.returncode, 77)
            bank.status(wd); bank.preregister(wd, self.pr(td, "P3", "B3", seed="s3"))
            ev = [e["event"] for e in json.loads((wd / "LEDGER.json").read_text())["events"]]
            self.assertIn("interrupted_no_effect", ev)

    def test_tampered_events_metadata_and_rehashed_forgery(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=40)
            self.drawn(wd, td, "P1", "B1")
            cp = P.checkpoint(wd)
            good = (wd / "LEDGER.json").read_bytes()
            L = json.loads(good)
            sel = next(e for e in L["events"] if e["event"] == "select")
            sel["selected"] = []                                                 # hide an exposure
            (wd / "LEDGER.json").write_text(json.dumps(L))
            self.assertFalse(bank.status(wd)["chain_ok"])
            with self.assertRaises(SystemExit):
                bank.preregister(wd, self.pr(td, "P2", "B2"))
            # a consistent re-hash of the whole chain passes WITHOUT an anchor, and fails against the checkpoint
            prev = L["genesis_sha256"]
            for e in L["events"]:
                e["prev"] = prev; e["hash"] = bank.event_hash(e); prev = e["hash"]
            (wd / "LEDGER.json").write_text(json.dumps(L))
            self.assertTrue(bank.status(wd)["chain_ok"])
            self.assertFalse(bank.status(wd, trust=cp["head"])["chain_ok"])
            # header metadata: kind cannot be flipped to make a synthetic ledger look real
            L = json.loads(good); L["kind"] = "real"
            (wd / "LEDGER.json").write_text(json.dumps(L))
            self.assertFalse(bank.status(wd)["chain_ok"])
            (wd / "LEDGER.json").write_bytes(good)
            self.assertTrue(bank.status(wd)["ok"])
            # snapshot edits: content hash, then (re-hashed) identity
            snap = Path(td) / "s.json"; P.export(wd, snap)
            S = json.loads(snap.read_text()); S["collection"]["sha256"] = "0" * 64
            bad = Path(td) / "bad.json"; bad.write_text(json.dumps(S))
            self.assertEqual(self.cli("bank", "validate-snapshot", bad).returncode, 3)
            S = json.loads(snap.read_text()); S["identities"]["sampler_sha256"] = "1" * 64
            S["content_sha256"] = bank.sha_bytes(bank.canon({k: v for k, v in S.items() if k != "content_sha256"}))
            bad.write_text(json.dumps(S))
            self.assertEqual(self.cli("bank", "validate-snapshot", bad).returncode, 3)
            S = json.loads(snap.read_text())
            S["collection"]["delta"]["batches"][0]["selected"] = []              # delta no longer reproduces the digest
            S["content_sha256"] = bank.sha_bytes(bank.canon({k: v for k, v in S.items() if k != "content_sha256"}))
            bad.write_text(json.dumps(S))
            r = self.cli("bank", "validate-snapshot", bad)
            self.assertEqual(r.returncode, 3)

    def test_real_identity_mismatch_and_wrong_archive_refused(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd)
            snap = Path(td) / "s.json"; P.export(wd, snap)
            S = json.loads(snap.read_text())
            S["kind"] = "real"; S["ledger"]["kind"] = "real"                     # pretend to be real (header edit)
            S["content_sha256"] = bank.sha_bytes(bank.canon({k: v for k, v in S.items() if k != "content_sha256"}))
            f = Path(td) / "fake.json"; f.write_text(json.dumps(S))
            with self.assertRaises(SystemExit):
                P.validate_snapshot(f)
            junk = Path(td) / "junk.zip"; junk.write_bytes(b"PK\x05\x06" + b"\0" * 18)   # refused before any extraction
            with self.assertRaises(SystemExit):
                bank.init(Path(td) / "real", archive=junk)

    def test_branches_planted_collision_stale_and_missing_parent(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td)
            main = T / "main"; bank.init_synthetic(main, n_cases=48)
            self.drawn(main, td, "LEAD", "B-LEAD", role="lead", part="lead-1")
            base = P.export(main, T / "base.json")
            P.restore(T / "base.json", T / "crit", branch="critic")
            P.restore(T / "base.json", T / "rev", branch="reviewer")
            fa = self.drawn(T / "crit", td, "CRIT", "B-CRIT", role="critic", part="critic-1", seed="same")
            fb = self.drawn(T / "rev", td, "REV", "B-REV", role="reviewer", part="rev-1", seed="same")
            self.assertEqual(set(fa), set(fb))                                    # planted: same draw in isolation
            self.assertFalse(set(fa) & set(self.drawn(main, td, "LEAD2", "B-LEAD2", seed="other")))  # main kept going
            bank.open_batch(T / "crit", "B-CRIT")
            P.export(T / "crit", T / "crit.json"); P.export(T / "rev", T / "rev.json")
            a = P.reconcile(main, T / "crit.json")
            self.assertEqual(a["status"], "reconciled")
            b = P.reconcile(main, T / "rev.json")
            kinds = {c["kind"] for c in b["conflicts"]}
            self.assertIn("duplicate_family_open", kinds)
            self.assertIn("NOT certified", b["mutual_exclusion"])
            self.assertEqual(P.reconcile(main, T / "rev.json")["status"], "already reconciled")
            st = bank.status(main)
            self.assertTrue(st["ok"])
            d = json.loads((main / "working" / "collection.json").read_text())
            self.assertEqual({b["id"] for b in d["batches"]} >= {"B-LEAD", "B-LEAD2", "B-CRIT", "B-REV"}, True)
            # a stale copy of main has nothing new
            self.assertTrue(P.reconcile(main, T / "base.json")["status"].startswith("stale"))
            # a branch of ANOTHER ledger lineage is refused
            other = T / "other"; bank.init_synthetic(other, n_cases=48)
            P.export(other, T / "other.json")
            with self.assertRaises(SystemExit):
                P.reconcile(main, T / "other.json")
            # a branch whose base is not in the authoritative history is refused (missing/untrusted parent)
            P.restore(T / "crit.json", T / "grand", branch="grandchild")
            self.drawn(T / "grand", td, "G", "B-G", role="investigator", part="inv-2", seed="g")
            P.export(T / "grand", T / "grand.json")
            with self.assertRaises(SystemExit):
                P.reconcile(main, T / "grand.json")
            # restoring a snapshot older than a trusted checkpoint is refused as stale
            newer = P.checkpoint(main)["head"]
            with self.assertRaises(SystemExit):
                P.restore(T / "base.json", T / "stale", trust=newer)

    def test_batch_id_collision_preserves_both_exposures(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td)
            main = T / "main"; bank.init_synthetic(main, n_cases=48)
            P.export(main, T / "base.json")
            P.restore(T / "base.json", T / "x", branch="x")
            self.drawn(main, td, "PM", "SAME", seed="m")
            bank.open_batch(main, "SAME")
            self.drawn(T / "x", td, "PX", "SAME", seed="x", part="inv-9", role="investigator")
            bank.open_batch(T / "x", "SAME")
            P.export(T / "x", T / "x.json")
            r = P.reconcile(main, T / "x.json")
            self.assertIn("batch_id_collision", {c["kind"] for c in r["conflicts"]})
            L = json.loads((main / "LEDGER.json").read_text())
            ev = L["events"][-1]
            self.assertEqual(len(ev["collided_branch_batches"]), 1)
            self.assertGreater(ev["collision_uses_noted"], 0)
            d = json.loads((main / "working" / "collection.json").read_text())
            xb = ev["collided_branch_batches"][0]["selected"]
            notes = [n for c in d["cases"] if c["id"] in {x["id"] for x in xb} for n in c.get("usage_notes", [])]
            self.assertTrue(any("batch-ID collision" in n["purpose"] for n in notes))

    def test_concurrent_select_and_close_on_one_host(self):
        import threading
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=48)
            for i in range(3):
                bank.preregister(wd, self.pr(td, f"P{i}", f"B{i}", seed=f"s{i}", part=f"p{i}"))
            bank.select(wd, "P0"); bank.open_batch(wd, "B0")
            ts = [threading.Thread(target=bank.select, args=(wd, "P1")), threading.Thread(target=bank.select, args=(wd, "P2")),
                  threading.Thread(target=bank.close_batch, args=(wd, "B0", "completed"))]
            [t.start() for t in ts]; [t.join() for t in ts]
            st = bank.status(wd)
            self.assertTrue(st["ok"], st["chain_problems"])
            fams = [f for b in st["batches"] for f in b["families"]]
            self.assertEqual(len(fams), len(set(fams)))

    def test_roles_reader_packet_record_first_and_repair(self):
        with tempfile.TemporaryDirectory() as td:
            T = Path(td)
            wd = T / "wd"; bank.init_synthetic(wd, n_cases=48)
            f1 = self.drawn(wd, td, "LEAD", "B-LEAD", role="lead", part="lead-1")
            (T / "q.json").write_text(json.dumps({"questions": ["What does the record establish?"]}))
            with self.assertRaises(SystemExit):
                bank.reader_packet(wd, "B-LEAD", T / "q.json", "reader-1", T / "pk")   # unopened: refused
            bank.open_batch(wd, "B-LEAD")
            (T / "q.json").write_text(json.dumps({"questions": ["What does the record establish?"]}))
            pk = bank.reader_packet(wd, "B-LEAD", T / "q.json", "reader-1", T / "pk")
            P = json.loads(Path(pk["packet"]).read_text())
            self.assertEqual(set(P["records"][0]), {"id", "original_sha256", "original"})  # nothing else
            self.assertNotIn("family", json.dumps(P)); self.assertNotIn("claim", json.dumps(P["records"]))
            self.assertNotIn("Synthetic situation", (wd / "LEDGER.json").read_text())
            (T / "form.lean").write_text("-- encoding")
            (T / "read.md").write_text("reading")
            bank.add_record(wd, "B-LEAD", "formalization", "lead-1", T / "form.lean")
            bank.add_record(wd, "B-LEAD", "reading", "reader-1", T / "read.md")
            st = {b["batch"]: b for b in bank.status(wd)["batches"]}
            self.assertTrue(st["B-LEAD"]["record_first"].startswith("VIOLATED"))
            # a critic's independent draw and a repair draw on distinct families
            f2 = self.drawn(wd, td, "CRIT", "B-CRIT", role="critic", part="critic-1", seed="c")
            with self.assertRaises(SystemExit):
                bank.preregister(wd, self.pr(td, "R", "B-R", repair_of="NOPE"))
            f3 = self.drawn(wd, td, "REPAIR", "B-REPAIR", role="lead", part="lead-1", seed="r", repair_of="LEAD")
            self.assertFalse(set(f1) & set(f2) or set(f1) & set(f3) or set(f2) & set(f3))
            roles = {b["batch"]: (b["role"], b["participant_id"], b["repair_of"]) for b in bank.status(wd)["batches"]}
            self.assertEqual(roles["B-REPAIR"], ("lead", "lead-1", "LEAD"))
            self.assertEqual(roles["B-CRIT"][0], "critic")
            with self.assertRaises(SystemExit):
                bank.preregister(wd, self.pr(td, "NOROLE", "B-X", role="boss"))

    def test_unresolved_history_retirement_requires_evidence_and_review(self):
        with tempfile.TemporaryDirectory() as td:
            T = Path(td)
            wd = T / "wd"; bank.init_synthetic(wd, n_cases=40)
            item = bank.SYNTHETIC_UNRESOLVED[0]["item"]
            # a "maintained collection" from elsewhere (synthetic): one opened batch, one reserved
            mac = T / "mac"; bank.init_synthetic(mac, n_cases=40)
            for pid, b, sd in (("M1", "MB1", "m1"), ("M2", "MB2", "m2")):
                self.drawn(mac, td, pid, b, seed=sd, part="mac")
            bank.open_batch(mac, "MB1")
            ev = bank.history_from_collection(mac / "working" / "collection.json", "synthetic-mac-export",
                                              frozen_sha=json.loads((wd / "LEDGER.json").read_text())["frozen_collection_sha256"])
            self.assertNotIn("Synthetic situation", json.dumps(ev))
            self.assertTrue(ev["uses"] and ev["reserved_unopened_families"])
            r = bank.history_evidence(wd, item, mac / "working" / "collection.json", "importer-1")
            self.assertTrue(r["still_unresolved_until_reviewed"])
            self.assertEqual([u["item"] for u in bank.status(wd)["unresolved"]], [item])
            with self.assertRaises(SystemExit):
                bank.review_retirement(wd, item, r["seq"], "importer-1", "self review of the synthetic export")
            with self.assertRaises(SystemExit):
                bank.review_retirement(wd, item, r["seq"], "reviewer-2", "ok")                  # no stated review
            bank.review_retirement(wd, item, r["seq"], "reviewer-2", "checked against the synthetic export: 1 opened, 1 reserved")
            self.assertEqual(bank.status(wd)["unresolved"], [])
            L = json.loads((wd / "LEDGER.json").read_text())
            self.assertTrue(set(ev["reserved_unopened_families"]) <= bank.state(L)["excluded"])
            # even with history reconciled, the label never says fresh/unseen
            self.drawn(wd, td, "AFTER", "B-AFTER", seed="z")
            lab = json.loads((wd / "working" / "rule_B-AFTER.json").read_text())["lab_label"]
            self.assertTrue(lab.startswith("exploratory")); self.assertIn("not certified", lab); self.assertNotIn("fresh", lab)
            # no toggle: deleting the evidence event breaks the chain
            L["events"] = [e for e in L["events"] if e["event"] != "history_evidence"]
            (wd / "LEDGER.json").write_text(json.dumps(L))
            self.assertFalse(bank.status(wd)["chain_ok"])

    def test_real_bank_initial_state_unresolved_and_exploratory(self):
        """Real bank (metadata only): its initial state, read from the REAL ledger the venue holds (Owner ruling on
        issue #215, option B; the prior-draw metadata file is no longer needed): the ledger verifies against the
        companion; before any draw it holds the import of the supplied partial history (23 offered, 23 noted, 80
        families excluded) and the default unresolved items; an export of it carries no narratives and validates."""
        from cascadelab.bank import portable as P
        from cascadelab.bank import workflow as W
        if not W.companion_present():                 # skipped on shared copies only
            from cascadelab.receipts import PROTECTED_ABSENT
            self.skipTest(PROTECTED_ABSENT + "this copy doesn't hold the bank companion, a protected input withheld "
                          "from shared copies (ledger/README.md); the question applies everywhere, so this test needs a "
                          "passing receipt from where the companion lives")
        # Where the companion is held the test runs: a missing REAL ledger or a failed verification is a failure.
        ledger = W.default_real_ledger()
        self.assertIsNotNone(ledger, "companion held but no REAL ledger: set CASCADE_BANK_LEDGER or put "
                                     "CascadeBank_Ledger_REAL_*.json in $CASCADE_HOME/protected/")
        archive = W.default_archive()
        v = P.validate_snapshot(ledger, archive=archive)
        self.assertTrue(v["ok"], v); self.assertEqual(v["kind"], "real")
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "real"
            P.restore(ledger, wd, archive=archive)
            L = json.loads((wd / "LEDGER.json").read_text())
            ev = L["events"]
            k = next(i for i, e in enumerate(ev) if e["event"] == "import_history")
            first = ev[k]
            # the initial state: nothing drawn, selected or opened before the history import
            self.assertFalse([e["event"] for e in ev[:k] if e["event"] not in ("init", "migrate", "migrated")],
                             "events before the history import")
            self.assertEqual((first["entries_offered"], first["usage_notes_added"], first["exit"]), (23, 23, 0))
            L0 = dict(L, events=ev[:k + 1])
            self.assertEqual(len(W.state(L0)["excluded"]), 80)
            self.assertEqual([u["item"] for u in W.unresolved(L0)], [u["item"] for u in bank.UNRESOLVED_DEFAULT])
            snap = Path(td) / "real.json"
            P.export(wd, snap)
            raw = snap.read_text()
            orig = json.loads((wd / "original" / "cases" / "collection.json").read_text())["cases"]
            self.assertFalse(any(c["original"][:60] in raw for c in orig[:200]))   # no narratives
            self.assertLess(len(raw), 400_000)
            v2 = P.validate_snapshot(snap, archive=archive)
            self.assertTrue(v2["ok"]); self.assertEqual(v2["kind"], "real")

    def test_v1_ledger_migration_keeps_history(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd)
            v1 = {"lab": "CascadeLab-0.2.1", "schema": "CASCADELAB-BANK-LEDGER-1", "SYNTHETIC": True,
                  "archive_sha256": None, "frozen_collection_sha256": json.loads((wd / "LEDGER.json").read_text())["frozen_collection_sha256"],
                  "sampler_sha256": "x", "imports": [], "unresolved": [], "exclusions": {"families": ["syn-family-2"], "basis": ["b"]},
                  "preregistrations": [], "events": [{"event": "init"}], "status": "SYNTHETIC test ledger"}
            (wd / "LEDGER.json").write_text(json.dumps(v1))
            self.assertEqual(self.cli("bank", "status", wd).returncode, 1)
            with self.assertRaises(SystemExit):
                bank.preregister(wd, self.pr(td, "P", "B"))
            bank.migrate(wd)
            L = json.loads((wd / "LEDGER.json").read_text())
            self.assertIn("syn-family-2", bank.state(L)["excluded"])
            self.assertEqual(L["events"][0]["v1_events"], [{"event": "init"}])
            self.assertTrue(bank.status(wd)["chain_ok"])

    def test_located_diagnostic_for_controls(self):
        from cascadelab import nchecks
        good = "controls/FalseCertificate.lean:12:4: error: Type mismatch\n  ..."
        env_fail = "error: object file .../Cascade/Answer.olean of module Cascade.Answer does not exist"
        other = "Cascade/Other.lean:3:1: error: unknown identifier"
        self.assertTrue(nchecks.located_error(good, "controls/FalseCertificate.lean"))
        self.assertIsNone(nchecks.located_error(env_fail, "controls/FalseCertificate.lean"))
        self.assertIsNone(nchecks.located_error(other, "controls/FalseCertificate.lean"))

    def test_sorry_warning_detected_in_both_forms(self):
        from cascadelab import nchecks
        self.assertTrue(nchecks.uses_sorry("F.lean:3:8: warning: declaration uses `sorry`"))
        self.assertTrue(nchecks.uses_sorry("F.lean:3:8: warning: declaration uses 'sorry'"))
        self.assertFalse(nchecks.uses_sorry("F.lean:3:8: warning: unused variable `sorry_x`"))

    # ---- regressions ----
    def test_B1_out_of_band_collection_change_refused(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=40)
            self.drawn(wd, td, "P1", "B1"); bank.open_batch(wd, "B1")
            shutil.copyfile(wd / "original" / "cases" / "collection.json", wd / "working" / "collection.json")  # rollback
            self.assertFalse(bank.status(wd)["ok"])
            with self.assertRaises(SystemExit):
                bank.preregister(wd, self.pr(td, "P2", "B2", seed="z"))
            self.assertFalse(bank.status(wd)["ok"])

    def test_B2_snapshot_derived_fields_bound_to_ledger(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); main = T / "main"; bank.init_synthetic(main, n_cases=48)
            P.export(main, T / "base.json"); P.restore(T / "base.json", T / "br", branch="crit")
            self.drawn(T / "br", td, "PB", "BB", seed="x", part="c1", role="critic"); bank.open_batch(T / "br", "BB")
            ex = P.export(T / "br", T / "br.json")
            for field, val in (("base", None), ("seq", 2), ("branch", "main")):
                S = json.loads((T / "br.json").read_text()); S[field] = val
                S["content_sha256"] = bank.sha_bytes(bank.canon({k: v for k, v in S.items() if k != "content_sha256"}))
                (T / "f.json").write_text(json.dumps(S))
                with self.assertRaises(SystemExit):
                    P.reconcile(main, T / "f.json", trust=ex["head"])

    def test_B3_crash_mid_reconcile_keeps_branch_exposure(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); main = T / "main"; bank.init_synthetic(main, n_cases=48)
            P.export(main, T / "base.json"); P.restore(T / "base.json", T / "br", branch="x")
            self.drawn(main, td, "PM", "BX", seed="m")
            fb = self.drawn(T / "br", td, "PB", "BX", seed="b", part="inv-1", role="investigator")
            bank.open_batch(T / "br", "BX"); P.export(T / "br", T / "br.json")
            code = ("import sys; sys.path.insert(0, %r); from cascadelab.bank import portable as P; "
                    "P.reconcile(%r, %r)" % (str(ROOT), str(main), str(T / "br.json")))
            e = env.tool_env(); e["CASCADELAB_TEST_CRASH_AFTER_SAMPLER"] = "reconcile"
            self.assertEqual(subprocess.run([sys.executable, "-I", "-B", "-c", code], env=e).returncode, 77)
            st = bank.status(main)                                # read-only: journal still pending
            self.assertTrue(st["journal_pending"])
            bank.preregister(main, self.pr(td, "PN", "BN", seed="n"))   # recovers
            L = json.loads((main / "LEDGER.json").read_text())
            self.assertTrue(set(fb) <= bank.state(L)["excluded"], "branch-opened families must stay excluded")
            self.assertTrue(bank.status(main)["ok"])

    def test_I1_branch_prereg_collision_flagged_and_portable(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); main = T / "main"; bank.init_synthetic(main, n_cases=48)
            P.export(main, T / "base.json")
            for b, sd in (("a1", "s1"), ("a2", "s2")):
                P.restore(T / "base.json", T / b, branch="agent")
                self.drawn(T / b, td, "P-shared", "B-" + b, seed=sd, part=b, role="investigator")
                P.export(T / b, T / f"{b}.json")
            P.reconcile(main, T / "a1.json")
            r = P.reconcile(main, T / "a2.json")
            self.assertIn("prereg_id_collision", {c["kind"] for c in r["conflicts"]})
            P.export(main, T / "m.json"); P.restore(T / "m.json", T / "moved")
            stored = sorted(str(p.relative_to(T / "moved")) for p in (T / "moved" / "prereg").rglob("*.json"))
            self.assertEqual(len([x for x in stored if "branch-agent" in x]), 2, stored)

    def test_I2_header_branch_and_notice_bound(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd)
            good = (wd / "LEDGER.json").read_bytes()
            for k, v in (("NOTICE", "Water pooled under the furnace (case text)"), ("branch", "critic-9")):
                L = json.loads(good); L[k] = v
                (wd / "LEDGER.json").write_text(json.dumps(L))
                self.assertFalse(bank.status(wd)["chain_ok"], k)
            L = json.loads(good); L.pop("NOTICE")
            (wd / "LEDGER.json").write_text(json.dumps(L))
            self.assertFalse(bank.status(wd)["chain_ok"])

    def test_I3_killed_restore_leaves_nothing_and_handoff_designates(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); main = T / "main"; bank.init_synthetic(main, n_cases=40)
            P.export(main, T / "s.json")
            code = ("import sys,os; sys.path.insert(0, %r); from cascadelab.bank import portable as P, workflow as w; "
                    "orig=w._append\n"
                    "def boom(*a, **k):\n    os._exit(9)\n"
                    "w._append=boom; P.restore(%r, %r, branch='b1')" % (str(ROOT), str(T / "s.json"), str(T / "killed")))
            self.assertEqual(subprocess.run([sys.executable, "-I", "-B", "-c", code]).returncode, 9)
            self.assertFalse((T / "killed").exists())               # no usable half-restored copy
            P.export(main, T / "h.json", handoff=True)
            with self.assertRaises(SystemExit):
                self.drawn(main, td, "P1", "B1")                     # the old copy is read-only now
            self.assertIn("HANDED OFF", bank.status(main)["authority"])
            P.restore(T / "h.json", T / "new")
            self.drawn(T / "new", td, "P2", "B2", seed="q")
            self.assertTrue(bank.status(T / "new")["authority"].startswith("writable main"))
            with self.assertRaises(SystemExit):
                P.restore(T / "s.json", T / "bad", branch="../../escape")   # minor: branch names sanitized

    def test_I4_history_evidence_conflicts_stay_excluded(self):
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); wd = T / "wd"; bank.init_synthetic(wd, n_cases=40)
            mac = T / "mac"; bank.init_synthetic(mac, n_cases=40)
            fams = self.drawn(mac, td, "M", "MB", seed="m", part="mac"); bank.open_batch(mac, "MB")
            d = json.loads((mac / "working" / "collection.json").read_text())
            x = d["batches"][0]["selected"][0]
            c = next(c for c in d["cases"] if c["id"] == x["id"])
            x["original_sha256"] = c["original_sha256"] = "0" * 64          # corrupted maintained copy
            bad = T / "bad.json"; bad.write_text(json.dumps(d))
            with self.assertRaises(SystemExit):                       # the original sampler refuses it outright
                bank.history_evidence(wd, bank.SYNTHETIC_UNRESOLVED[0]["item"], bad, "imp")
            empty = T / "empty.json"
            shutil.copyfile(wd / "original" / "cases" / "collection.json", empty)
            with self.assertRaises(SystemExit):                       # nothing to reconcile: refused
                bank.history_evidence(wd, bank.SYNTHETIC_UNRESOLVED[0]["item"], empty, "imp")

    def test_minor_duplicate_reconcile_and_precut_opening(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); main = T / "main"; bank.init_synthetic(main, n_cases=48)
            fam = self.drawn(main, td, "PM", "BM", seed="m")          # reserved BEFORE the cut
            P.export(main, T / "base.json"); P.restore(T / "base.json", T / "br", branch="opener")
            bank.open_batch(T / "br", "BM")                            # opened in the branch
            P.export(T / "br", T / "old.json")
            (T / "n.txt").write_text("note")
            bank.add_record(T / "br", "BM", "note", "opener-1", T / "n.txt")
            P.export(T / "br", T / "newer.json")
            r = P.reconcile(main, T / "newer.json")
            ev = json.loads((main / "LEDGER.json").read_text())["events"][-1]
            self.assertTrue(set(fam) <= set(ev["families_exposed"]))
            n = len(json.loads((main / "LEDGER.json").read_text())["events"])
            r2 = P.reconcile(main, T / "old.json")                     # older snapshot of the same branch
            self.assertTrue(r2["status"].startswith(("stale", "already")), r2)
            self.assertEqual(len(json.loads((main / "LEDGER.json").read_text())["events"]), n)

    def test_end_to_end_synthetic_demo_script(self):
        with tempfile.TemporaryDirectory() as td:
            p = subprocess.run(["bash", str(ROOT / "examples" / "ledger_demo" / "run_demo.sh"), str(Path(td) / "d")], cwd=ROOT,
                               capture_output=True, text=True, env=env.tool_env())
            self.assertEqual(p.returncode, 0, p.stdout[-800:] + p.stderr[-800:])
            self.assertIn("duplicate_family_open", p.stdout)
            self.assertIn("identical history through the checkpoint: True", p.stdout)
            self.assertIn("old copy refuses mutation (handed off)", p.stdout)
            self.assertIn("ok: reading frozen first", p.stdout)

    def test_recheck_I3_only_a_handoff_restores_writable_and_duplicates_are_flagged(self):
        from cascadelab.bank import portable as P
        with tempfile.TemporaryDirectory() as td:
            T = Path(td); main = T / "main"; bank.init_synthetic(main, n_cases=48)
            P.export(main, T / "plain.json")
            r = P.restore(T / "plain.json", T / "ref")
            self.assertEqual(r["authority"], "read-only reference copy")
            with self.assertRaises(SystemExit):
                self.drawn(T / "ref", td, "PR", "BR")
            P.export(main, T / "h.json", handoff=True)
            P.restore(T / "h.json", T / "a")
            P.restore(T / "h.json", T / "b")                          # the same handoff restored twice
            self.drawn(T / "a", td, "PA", "BA", seed="same")
            self.drawn(T / "b", td, "PB", "BB", seed="same")
            P.export(T / "b", T / "b.json")
            c = P.reconcile(T / "a", T / "b.json")
            self.assertIn("duplicate_authority", {x["kind"] for x in c["conflicts"]})
            P.export(T / "ref", T / "ref.json")                       # a re-export of a reference copy grants nothing
            self.assertEqual(P.restore(T / "ref.json", T / "ref2")["authority"], "read-only reference copy")

    def test_rule_template_metadata_only(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"; bank.init_synthetic(wd, n_cases=48)
            r = bank.rule_template(wd, families=3, seed="q")
            self.assertEqual(len(r["slots"]), 3)
            self.assertEqual(len({tuple(s["where"]["domains"]) for s in r["slots"]}), 3)
            self.assertEqual(r, bank.rule_template(wd, families=3, seed="q"))       # deterministic
            with self.assertRaises(SystemExit):
                bank.rule_template(wd, families=9, seed="q")

@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class NativeLean(unittest.TestCase):
    def test_n_manifest(self):
        self.assertTrue(env.verify_n()["ok"])

    def test_cli_classes(self):
        from cascadelab import native
        with tempfile.TemporaryDirectory() as td:
            good = Path(td) / "g.json"
            good.write_text(json.dumps({"input": tiny([[0, None]]), "queries": [
                {"name": "p", "presup": ["denotes", 0], "body": ["attrIs", 0, 0, True]},
                {"name": "w", "kind": "which", "qual": "tt", "body": ["denotes", {"v": 0}]},
                {"name": "x", "kind": "request", "body": "tt"},
                {"name": "o", "body": ["denotes", 9]}]}))
            r = native.ask_files([good])
            cls = [x["class"] for x in r["replies"]]
            self.assertEqual(cls, ["answer", "answer", "parser_boundary", "refusal"])
            self.assertEqual(r["replies"][3]["decline"]["reason"], "outOfScope")
            bad = Path(td) / "b.json"
            bad.write_text(json.dumps({"input": tiny([[0]]), "query": {"body": "tt"}, "budget": 3}))
            r2 = native.ask_files([bad, good])
            self.assertEqual(r2["exec_class"], "nonzero_exit")
            self.assertIn("unknown field 'budget'", r2["fatal_file_error"])
            self.assertEqual(r2["replies"], [])                 # the good file after it was never processed

    def test_allowance_refusal_is_not_an_answer(self):
        from cascadelab import native
        from cascadelab.book1.schema import convert_legacy
        doc = json.loads((FIX / "legacy_c10_budget.json").read_text())
        out, _, _ = convert_legacy(doc, budget_as_allowance=True)
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "a.json"; p.write_text(json.dumps(out))
            r = native.ask_files([p], mode="strict")
            self.assertEqual(r["replies"][0]["class"], "refusal")
            self.assertTrue(any(t["decline"]["reason"] == "resource" for t in r["replies"][0]["tried"]))
            r = native.ask_files([p], mode="reference")
            self.assertEqual(r["replies"][0]["outcome"], "exhausted")

    def test_differential_small(self):
        from cascadelab.book1 import differential
        docs = [(f"s{s}", scale.emit(scale.small_random(s))[0]) for s in range(4)]
        rep = differential.differential(docs, modes=("default", "strict"), transforms=[("relabel_bearers", 1), ("permute_descriptions", 2)])
        bad = {k: v for k, v in rep["summary"].items() if "disagree" in k or "CHANGED" in k or "exec_" in k}
        self.assertEqual(bad, {}, rep["run_dir"])

    def test_relational_kernel_and_sorry_detection(self):
        from cascadelab.lean import client, relational as lr
        s = json.loads((ROOT / "examples" / "relational_implication.json").read_text())
        k = client.ask_relational(s, name="labK", kernel_check=(".determined .no", ".implication"))
        self.assertEqual(k["exec_class"], "ok")
        self.assertNotIn("sorryAx", k["axioms"]["labK_semantic"])
        wrong = client.ask_relational(s, name="labK", kernel_check=(".determined .yes", ".implication"))
        self.assertNotEqual(wrong["exec_class"], "ok")          # a false claimed answer fails in the kernel
        self.assertIn("sorryAx", wrong["axioms"].get("labK_semantic", ["sorryAx"]))

    def test_relational_entry_ask_and_cli_provenance(self):  # 0.1.1
        from cascadelab.lean import client
        s = json.loads((ROOT / "examples" / "relational_implication.json").read_text())
        r = client.ask_relational(s, entry="ask")
        self.assertEqual(r["lab"][0]["out"]["answer"], {"answer": "no", "outcome": "determined"})
        p = subprocess.run([sys.executable, "-I", str(ROOT / "bin" / "cascadelab"), "ask", str(FIX / "book1_small.json")],
                           capture_output=True, text=True, env=env.tool_env())
        out = json.loads(p.stdout)
        self.assertTrue(out["cmd"][0].endswith("cascade") and out["cwd"])

    def test_relational_route_trace_with_validation_gate(self):  # contributed by T2 Lab arm; gate added
        from cascadelab.lean import client
        s = json.loads((ROOT / "examples" / "relational_implication.json").read_text())
        r = client.ask_relational(s, trace=True)
        tr = next(x["trace"] for x in r["lab"] if "trace" in x)
        self.assertEqual(tr["validation"], "ok")
        self.assertEqual([x["route"] for x in tr["routes"]], ["relational/listed", "relational/extremal",
                                                              "relational/implication", "relational/enumerated"])
        self.assertEqual(tr["routes"][2]["out"]["answer"], {"answer": "no", "outcome": "determined"})
        bad = copy.deepcopy(s); bad["question"]["body"] = ["rel", 0, [{"c": 9}]]     # ill-typed (c9 unsorted)
        r = client.ask_relational(bad, trace=True)
        tr = next(x["trace"] for x in r["lab"] if "trace" in x)
        self.assertEqual(tr["routes"], "not run: input invalid")        # adverse control: no exec 'answer'

    def test_relational_refusal_preserved(self):
        from cascadelab.lean import client
        s = json.loads((ROOT / "examples" / "relational_implication.json").read_text())
        s = copy.deepcopy(s)
        s["family"]["interval"]["constraints"] = [["imp", ["rel", 0, [{"c": 0}]], ["rel", 1, [{"c": 1}]]]]
        s["family"]["interval"]["open"] = [[0, [0]], [1, [1]]]
        s["question"]["body"] = ["and", ["rel", 0, [{"c": 0}]], ["not", ["rel", 1, [{"c": 1}]]]]
        s["allowance"] = 1
        r = client.ask_relational(s)
        out = r["lab"][0]["out"]
        self.assertEqual(out["refusal"]["refused"], "allDeclined")
        self.assertEqual(out["refusal"]["tried"][-1]["decline"], {"reason": "resource", "stage": "open tuples", "allowance": 1})
        s["question"]["body"] = ["rel", 0, [{"c": 9}]]           # untyped constant: invalid
        r = client.ask_relational(s)
        self.assertEqual(r["lab"][0]["out"]["refusal"]["refused"], "invalid")


@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class CL02ParseAuthority(unittest.TestCase):
    """N's parser is the authority for N-backed comparisons (fixtures tests/fixtures/m9)."""
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]
    M9 = FIX / "m9"

    def cli(self, *args):
        return subprocess.run(self.L + [str(a) for a in args], capture_output=True, text=True, env=env.tool_env())

    def lines(self, r):
        return [json.loads(x) for x in r.stdout.splitlines() if x.strip()]

    def test_rejected_inputs_get_no_semantic_answer(self):
        # floats, exponent floats, booleans and negatives where N wants naturals: file rejected by N -> not_evaluated, exit 4
        for f in ("float_cand", "exp_float", "bool_cand", "neg_cand", "float_ndesc"):
            r = self.cli("oracle", self.M9 / f"{f}.json")
            self.assertEqual(r.returncode, 4, f)
            for x in self.lines(r):
                self.assertEqual(x["class"], "not_evaluated", f)
                self.assertEqual(x["native_authority"], "file_rejected", f)
                self.assertNotIn("outcome", x, f)

    def test_parser_boundary_query_not_evaluated_others_are(self):
        r = self.cli("oracle", self.M9 / "float_in_query.json")
        xs = self.lines(r)
        self.assertEqual(r.returncode, 4)
        self.assertEqual((xs[0]["class"], xs[0]["native_authority"]), ("not_evaluated", "parser_boundary"))
        self.assertTrue(all(x["native_authority"] == "accepted" and "outcome" in x for x in xs[1:]))
        r = self.cli("oracle", self.M9 / "parser_boundary_kind.json")
        self.assertEqual(self.lines(r)[0]["native_authority"], "parser_boundary")

    def test_malformed_json_is_input_error_not_crash(self):
        r = self.cli("oracle", self.M9 / "malformed.json")
        self.assertEqual(r.returncode, 4)
        self.assertEqual(self.lines(r)[0]["class"], "input_error")
        self.assertNotIn("Traceback", r.stderr)

    def test_duplicate_keys_and_large_naturals_accepted_and_agree(self):
        # A 2^70 bearer index is a natural for N and Python alike.
        r = self.cli("book1-diff", "--files", self.M9 / "huge_cand.json")
        self.assertEqual(r.returncode, 0, r.stdout[-800:])
        # Duplicate object keys follow the foundation's Lean JSON parser (N is the authority):
        # Lean 4.35 keeps the LAST key and N and Python agree; from Lean 4.36 the parser rejects the file
        # ("duplicate object key"), so the Lab must report the file rejected and give it no semantic answer.
        r = self.cli("book1-diff", "--files", self.M9 / "dup_key.json")
        if tuple(int(x) for x in env.expected_lean()["version"].split(".")[:2]) < (4, 36):
            self.assertEqual(r.returncode, 0, r.stdout[-800:])
        else:
            self.assertIn("authority:file_rejected", json.loads(r.stdout)["failing"], r.stdout[-800:])
            r = self.cli("oracle", self.M9 / "dup_key.json")
            self.assertEqual(r.returncode, 4)
            for x in self.lines(r):
                self.assertEqual((x["class"], x["native_authority"]), ("not_evaluated", "file_rejected"))
                self.assertIn("duplicate object key", x.get("n_message", ""))
                self.assertNotIn("outcome", x)

    def test_unvalidated_mode_is_labelled(self):
        r = self.cli("oracle", "--unvalidated", self.M9 / "neg_cand.json")
        x = self.lines(r)[0]
        self.assertTrue(x["native_authority"].startswith("unvalidated"))

    def test_differential_counts_rejected_file_as_failing_without_oracle_answer(self):
        r = self.cli("book1-diff", "--files", self.M9 / "float_cand.json")
        self.assertEqual(r.returncode, 1)
        out = json.loads(r.stdout)
        self.assertIn("authority:file_rejected", out["failing"])
        rep = json.loads((Path(out["run_dir"]) / "report.json").read_text())
        self.assertTrue(all(o["class"] == "not_evaluated" for o in rep["items"][0]["oracle"]))

    def test_batch_failure_marks_later_files_unprocessed(self):
        r = self.cli("ask", FIX / "book1_small.json", self.M9 / "float_cand.json", self.M9 / "dup_key.json")
        self.assertEqual(r.returncode, 2)
        fs = [x["status"] for x in json.loads(r.stdout)["file_status"]]
        self.assertEqual(fs, ["processed", "fatal", "unprocessed"])


class CL02Environment(unittest.TestCase):
    @unittest.skipUnless(foundation.resolver(), INAPPLICABLE + "standalone Lab: no repository registry")
    def test_a_standalone_copy_works_with_the_active_release(self):
        """The Lab's own constants and the runtime kit's own lock are what a copy with no repository beside it goes by."""
        from unittest.mock import patch
        there = foundation.resolver().resolve(foundation.resolver().load(foundation.repo())["cascade"]["releases"][
            foundation.resolver().load(foundation.repo())["cascade"]["active_release"]]["source"])
        with patch.object(foundation, "resolver", lambda: None), patch.object(foundation, "_EXPLICIT", None), \
                patch.dict(foundation._CACHE, clear=True), patch.dict(env._LEAN_OK, clear=True):
            here, lean = foundation.current(), env.expected_lean()
        self.assertEqual([here[k] for k in ("id", "archive_sha256", "native_manifest_sha256", "native_files")],
                         [there[k] for k in ("id", "archive_sha256", "native_manifest_sha256", "native_files")])
        self.assertTrue(here["archive_path"].endswith(there["archive"]))
        self.assertEqual([lean[k] for k in ("version", "commit", "mathlib")],
                         [there[k] for k in ("lean_version", "lean_commit", "mathlib_rev")])
        kit = foundation.repo() / "CascadeRuntime"
        if kit.is_dir():                                     # not in a workspace's checkout
            self.assertEqual((kit / "RUNTIME_LOCK.json").read_bytes(), Path(there["lock_path"]).read_bytes())

    def test_wrong_commit_toolchain_refused(self):
        # a fake toolchain that prints the right version but a different commit must not be accepted
        with tempfile.TemporaryDirectory() as td:
            b = Path(td)
            (b / "lean").write_text('#!/bin/sh\ncase "$1" in --version) echo "Lean (version 4.36.0, x86_64-unknown-linux-gnu, '
                                    'commit 0000000000000000000000000000000000000000, Release)";; --githash) echo 0000000000000000000000000000000000000000;; esac\n')
            (b / "lake").write_text("#!/bin/sh\necho lake\n")
            for f in ("lean", "lake"):
                (b / f).chmod(0o755)
            env._LEAN_OK.clear()
            old = os.environ.get("CASCADELAB_LEAN_BIN")
            os.environ["CASCADELAB_LEAN_BIN"] = str(b)
            try:
                self.assertIsNone(env.lean_bin_dir())
            finally:
                if old is None:
                    del os.environ["CASCADELAB_LEAN_BIN"]
                else:
                    os.environ["CASCADELAB_LEAN_BIN"] = old
                env._LEAN_OK.clear()

    def test_nchecks_isolates_shipped_bytecode(self):
        src = (ROOT / "cascadelab" / "nchecks.py").read_text()
        n_py = src.count('[sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}"')
        self.assertEqual(n_py, src.count("sys.executable"))      # every N Python tool runs with an empty pycache prefix


class CL02Critique(unittest.TestCase):
    """Regressions; fixtures tests/fixtures/cl02."""
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]
    C = FIX / "cl02"

    def cli(self, *args):
        return subprocess.run(self.L + [str(a) for a in args], capture_output=True, text=True, env=env.tool_env())

    def test_I1_unlisted_file_fails_verify_n(self):
        if not env.n_root().exists():
            self.skipTest("scratch N absent: UNPERFORMED")
        with tempfile.TemporaryDirectory() as td:
            dst = lean_copy(Path(td) / "N")
            (Path(td) / "lake").mkdir()
            (dst / "NATIVE" / "LEAN" / ".lake").symlink_to(Path(td) / "lake")          # a build is no part of the source
            v = env.verify_n(dst)
            self.assertEqual((v["ok"], v["part"]), (True, "NATIVE/LEAN"), v)
            (dst / "NATIVE" / "LEAN" / "lakefile.lean").write_text("import Lake\n")
            r = env.verify_n(dst)
            self.assertFalse(r["ok"])
            self.assertEqual(r["unlisted"], ["LEAN/lakefile.lean"])

    def test_I5_emptied_ledger_cannot_make_an_evaluation_draw(self):
        with tempfile.TemporaryDirectory() as td:
            wd = Path(td) / "wd"
            bank.init_synthetic(wd)
            good = (wd / "LEDGER.json").read_bytes()
            led = json.loads(good)
            led["unresolved"] = []
            (wd / "LEDGER.json").write_text(json.dumps(led))
            self.assertEqual(self.cli("bank", "status", wd).returncode, 1)       # drift detected
            pr = {"prereg_id": "P1", "claim": "c", "scope": "s", "candidate_sha256": "b" * 64, "counterexample_criterion": "x",
                  "kind": "evaluation", "batch_id": "B1", "seed": "s1", "commission": "CL02-TEST", "role": "lead",
                  "participant_id": "lead-1", "purpose": "test",
                  "rule": {"slots": [{"name": "w", "where": {"domains": ["water"]}}]}}
            f = Path(td) / "P1.json"; f.write_text(json.dumps(pr))
            self.assertEqual(self.cli("bank", "prereg", wd, f).returncode, 3)       # v2: drifted ledger refused
            (wd / "LEDGER.json").write_bytes(good)
            self.assertEqual(self.cli("bank", "prereg", wd, f).returncode, 0)
            self.cli("bank", "select", wd, "P1")
            rule = json.loads((wd / "working" / "rule_B1.json").read_text())
            self.assertTrue(rule["lab_label"].startswith("exploratory"))

    def test_I6_history_validation_and_exit_codes(self):
        self.assertEqual(self.cli("history", "--system", self.C / "neg.json", "--obs", "trace").returncode, 4)
        self.assertEqual(self.cli("history", "--system", self.C / "oob.json", "--obs", "trace").returncode, 4)
        self.assertEqual(self.cli("history", "--seed", "1", "--obs", "trace,bogus").returncode, 4)
        r = self.cli("history", "--system", self.C / "twochains.json", "--obs", "trace")
        self.assertEqual(r.returncode, 0, r.stdout[-400:])
        res = json.loads(r.stdout)["results"][0]
        self.assertIsNone(res["agree"])
        self.assertTrue(res["status"].startswith("not_compared"))

    def test_m2_m3_legacy_converter(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "o.json"
            r = self.cli("legacy-convert", self.C / "A_dupnames.json", out)
            side = json.loads(Path(str(out) + ".translation.json").read_text())["sidecar"]
            src = json.loads((self.C / "A_dupnames.json").read_text())
            n_exp = sum(1 for q in src.get("queries", []) if "expect" in q)
            self.assertEqual(len(side["expect"]), n_exp)               # duplicate names keep every expectation
            r = self.cli("legacy-convert", self.C / "B_single_query.json", out)
            self.assertEqual(r.returncode, 0, r.stdout[-400:])
            self.assertEqual(schema.precheck(json.loads(out.read_text())), [])
            r = self.cli("legacy-convert", self.C / "D_nested_unknown.json", out)
            self.assertEqual(r.returncode, 4)                           # output N would reject: not a success

    def test_m6_inputs_with_same_basename_both_kept(self):
        from cascadelab.run import preserve
        with tempfile.TemporaryDirectory() as td:
            rec = preserve(td, "t", {"stdout": "", "stderr": ""}, inputs=[self.C / "a" / "x.json", self.C / "b" / "x.json"])
            self.assertEqual(len({i["stored_as"] for i in rec["inputs"]}), 2)
            self.assertEqual(len(list((Path(td) / "inputs").iterdir())), 2)

    def test_E1_axiom_parsing_primed_names_and_status(self):
        from cascadelab.lean import client
        out = ("'T5W.ext_S_S'' depends on axioms: [propext, Quot.sound]\n"
               "'x.nd' depends on axioms: [propext, Lean.ofReduceBool]\n'y' does not depend on any axioms\n")
        ax = {m.group(1): [a.strip() for a in m.group(2).split(",")] for m in client.AXIOMS_RE.finditer(out)}
        ax.update({m.group(1): [] for m in client.NO_AXIOMS_RE.finditer(out)})
        self.assertEqual(set(ax), {"T5W.ext_S_S'", "x.nd", "y"})
        self.assertEqual(client.axiom_status(ax["T5W.ext_S_S'"]), "kernel_checked")
        self.assertEqual(client.axiom_status(ax["x.nd"]), "compiled_evaluation")
        self.assertEqual(client.axiom_status(["sorryAx"]), "uses_sorry")

    def test_m9_relations_domain_checked(self):
        with self.assertRaises(ValueError):
            rel.refl_trans_closure_bits({(-1, 0)}, 3)
        with self.assertRaises(ValueError):
            rel.refl_trans_closure_sets({(0, 7)}, range(3))


@unittest.skipUnless(lean_ready(), "Lean/N build unavailable or --lean not given: UNPERFORMED, not passed")
class CL02CritiqueLean(unittest.TestCase):
    L = [sys.executable, "-I", str(ROOT / "bin" / "cascadelab")]
    C = FIX / "cl02"

    def cli(self, *args):
        return subprocess.run(self.L + [str(a) for a in args], capture_output=True, text=True, env=env.tool_env())

    def test_I3_book1_diff_tests_the_users_bytes(self):
        r = self.cli("book1-diff", "--files", self.C / "num_3e0.json")       # N accepts 3e0 as a natural
        self.assertEqual(r.returncode, 0, r.stdout[-600:])
        rep = json.loads((Path(json.loads(r.stdout)["run_dir"]) / "report.json").read_text())
        self.assertEqual(rep["items"][0]["file_sha256"], env.sha256_file(self.C / "num_3e0.json"))
        r = self.cli("book1-diff", "--files", self.C / "num_3.0.json")       # N rejects 3.0
        self.assertIn("authority:file_rejected", json.loads(r.stdout)["failing"])

    def test_X1_rows(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "rows.jsonl"
            r = self.cli("book1-diff", "--files", FIX / "book1_small.json", "--modes", "default,strict", "--rows", out)
            self.assertEqual(r.returncode, 0, r.stdout[-400:])
            rows = [json.loads(x) for x in out.read_text().splitlines()]
            nq = len(json.loads((FIX / "book1_small.json").read_text())["queries"])
            self.assertEqual(len(rows), 2 * nq)
            self.assertTrue(all(x["compare_status"] == "agree" and x["native_authority"] == "accepted" for x in rows))

    def test_m1_oracle_reads_exponent_naturals_as_n_does(self):
        r = self.cli("oracle", self.C / "t.json")                          # comp entry 0e0 (accepted by N)
        self.assertEqual(r.returncode, 0, r.stdout[-600:])
        self.assertTrue(all(json.loads(x)["native_authority"] == "accepted" for x in r.stdout.splitlines()))

    def test_I4_file_status_names_the_fatal_file(self):
        r = self.cli("ask", self.C / "a" / "x.json", self.C / "b" / "x.json", self.C / "c.json")
        self.assertEqual(r.returncode, 2)
        self.assertEqual([x["status"] for x in json.loads(r.stdout)["file_status"]], ["processed", "fatal", "unprocessed"])
        r = self.cli("ask", self.C / "noq.json", self.C / "num_3.0.json", self.C / "num_3e0.json")
        self.assertEqual([x["status"] for x in json.loads(r.stdout)["file_status"]],
                         ["processed (no queries)", "fatal", "unprocessed"])

    def test_m4_kernel_unperformed_on_refusal_exits_2_and_validation_compared(self):
        r = self.cli("relational", self.C / "c_undeclared_rel.json", "--kernel")
        self.assertEqual(r.returncode, 2, r.stdout[-600:])
        out = json.loads(r.stdout)
        self.assertEqual(out["kernel"]["status"], "unperformed")
        self.assertEqual(out["validation"]["status"], "agree")


EXAMPLES_TEST = "LabSource.test_registry_examples_run"


class ReceiptResult(unittest.TextTestResult):
    """Keeps every test's (and every example subTest's) outcome under release rule 1 for the receipt."""
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.records = []

    @staticmethod
    def _key(test):
        sub = getattr(test, "test_case", None)
        base = sub if sub is not None else test
        tid = ".".join(base.id().split(".")[-2:])
        # Only the index examples' subTests speak for an instrument; other subTests (index-shape checks keyed by
        # instrument) are checks of the index, kept with the shared tests.
        inst = test.params.get("instrument") if sub is not None and tid == EXAMPLES_TEST else None
        return tid, inst

    def _rec(self, test, outcome, detail=""):
        tid, inst = self._key(test)
        if tid == EXAMPLES_TEST and inst is None:
            return                                   # the examples test itself: its subtests are the verdicts
        self.records.append((tid, inst, outcome, detail))

    def addSuccess(self, test):
        super().addSuccess(test); self._rec(test, "pass")

    def addFailure(self, test, err):
        super().addFailure(test, err); self._rec(test, "fail", self._exc_info_to_string(err, test))

    def addError(self, test, err):
        super().addError(test, err); self._rec(test, "fail", self._exc_info_to_string(err, test))

    def addSkip(self, test, reason):
        from cascadelab.receipts import classify_skip
        super().addSkip(test, reason); self._rec(test, classify_skip(reason, test.id()), reason)

    def addExpectedFailure(self, test, err):
        super().addExpectedFailure(test, err); self._rec(test, "pass")

    def addUnexpectedSuccess(self, test):
        super().addUnexpectedSuccess(test); self._rec(test, "fail", "unexpected success")

    def addSubTest(self, test, subtest, err):
        super().addSubTest(test, subtest, err)
        if err is None:
            self._rec(subtest, "pass")
        else:
            self._rec(subtest, "fail", self._exc_info_to_string(err, test))


def selected_suite(ids):
    """The example subtests of the named instruments and the tests the index maps to them."""
    from cascadelab.registry import CAPABILITIES
    known = {c["id"]: c for c in CAPABILITIES}
    bad = [i for i in ids if i not in known]
    if bad or not ids:
        print(json.dumps({"error": "unknown instrument" if bad else "no instrument named", "unknown": bad,
                          "known": sorted(known)}))
        sys.exit(4)
    names = ["LabSource.test_registry_examples_run"]
    for i in ids:
        names += [t for t in known[i].get("tests", []) if t not in names]
    return unittest.defaultTestLoader.loadTestsFromNames(names, sys.modules[__name__])


if __name__ == "__main__":
    if not env.server_build() and not (env.n_root() / "NATIVE_MANIFEST.sha256").exists():
        env.setup(build=False)                      # the byte checks read a verified copy of the source
    if LEAN and not lean_ready():
        e = env.expected_lean()
        print(f"--lean requested but Lean {e['version']} or the built foundation is unavailable: Lean tests UNPERFORMED; failing.")
        sys.exit(2)
    c = foundation.current()
    print(f"Foundation: {c['id']} ({c['selected_by']}); archive {c['archive_sha256'][:16]}…")
    print(f"Lean-backed tests: {'ENABLED' if lean_ready() else 'SKIPPED (unperformed) — run with --lean'}")
    if RECEIPT is not None and not LEAN:
        from cascadelab.registry import CAPABILITIES as _C
        _needs = {c["id"]: c.get("needs") for c in _C}
        if ONLY is None or any(_needs.get(i) != "python" for i in ONLY):
            print("--receipt needs --lean: a receipt records a release-rule verdict, and Lean tests left unperformed "
                  "would make every Lean-backed instrument fail (a targeted run of python-only instruments is the "
                  "exception, e.g. the protected-bank receipt where the companion lives)")
            sys.exit(4)
    started = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    if ONLY is not None:
        print(f"Instruments: {', '.join(ONLY)} (targeted run)")
        suite = selected_suite(ONLY)
    elif len(sys.argv) > 1:                          # test names, as unittest.main accepted (Class or Class.method)
        suite = unittest.defaultTestLoader.loadTestsFromNames(sys.argv[1:], sys.modules[__name__])
    else:
        suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    r = unittest.TextTestRunner(verbosity=1, resultclass=ReceiptResult).run(suite)
    if RECEIPT is not None:
        from cascadelab import receipts
        from cascadelab.registry import CAPABILITIES
        rc = receipts.build_receipt(r.records, CAPABILITIES, only=ONLY, started=started, lean_tests=LEAN,
                                    command="cascadelab selftest" + (" --lean" if LEAN else "") + (" " + " ".join(ONLY) if ONLY else ""))
        if RECEIPT == "-":
            print(json.dumps(rc, indent=1, ensure_ascii=False))
        else:
            path = receipts.write(rc, None if RECEIPT == "default" else RECEIPT)
            print(f"Receipt: {path}")
        print("Outcomes: " + json.dumps({i: x["outcome"] for i, x in rc["instruments"].items()}
                                        | {"(shared tests)": rc["shared_tests"]["outcome"]}))
        sys.exit(0 if rc["overall"] == "pass" and r.wasSuccessful() else 1)
    sys.exit(0 if r.wasSuccessful() else 1)
