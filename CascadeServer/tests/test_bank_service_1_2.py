#!/usr/bin/env python3
"""Bank service and gateway checks for CascadeLab 1.2.0 (sealed claims, reference shelf), on a SYNTHETIC bank.

    python3 -I CascadeServer/tests/test_bank_service_1_2.py

The service module is imported in-process against a temporary synthetic working directory (no socket, no real
bank). The gateway is checked statically (its tool and REST tables), because its web dependencies are not needed
to read them.
"""
import ast
import importlib.util
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
LAB = REPO / "CascadeLab"
SERVICE = REPO / "CascadeServer" / "bank" / "cascade_bank_service.py"
APP = REPO / "CascadeServer" / "gateway" / "cascade_gateway" / "app.py"


def load_service(root):
    os.environ["CASCADE_BANK_ROOT"] = str(root)
    os.environ["CASCADE_BANK_LAB"] = str(LAB)
    spec = importlib.util.spec_from_file_location(f"bank_service_{id(root)}", SERVICE)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


class Service(unittest.TestCase):
    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.root = Path(self.td.name)
        self.S = load_service(self.root)
        self.S.W.init_synthetic(self.S.WD, n_cases=30)

    def tearDown(self):
        self.td.cleanup()

    def refused(self, fn, body, field):
        with self.assertRaises((self.S.Bad, SystemExit)) as cm:
            fn(body)
        msg = str(cm.exception)
        self.assertTrue(msg.startswith(field + ":") or f" {field}:" in msg or f"\n{field}:" in msg, msg)
        return msg

    def test_refusals_name_the_field_and_rule(self):
        S = self.S
        self.refused(S.open_, {"request_id": "open-000001", "case_id": "SYN-1", "reason": "r",
                               "participant_id": "p"}, "commission")
        self.refused(S.find, {"topic": "synthetic", "participant_id": "p", "purpose": "x"}, "commission")
        self.refused(S.find, {"commission": "C", "participant_id": "p", "purpose": "x"}, "topic")
        self.refused(S.find, {"topic": "synthetic", "commission": "C", "participant_id": "p", "purpose": "x",
                              "limit": 99}, "limit")
        self.refused(S.seal, {"request_id": "seal-req-0001", "commission": "C", "sealed_by": "lead"}, "claim")
        self.refused(S.seal, {"request_id": "seal-req-0001", "claim": "c", "sealed_by": "lead"}, "commission")
        self.refused(S.answers, {"request_id": "no-such-draw", "participant_id": "p", "answers": "x"}, "request_id")
        self.refused(S.answers, {"request_id": "x", "participant_id": "p", "answers": "x"}, "request_id")
        self.refused(S.answers, {"request_id": "some-draw-1", "participant_id": "p", "answers": ""}, "answers")
        self.refused(S.unseal, {"seal_id": "bogus", "request_id": "some-draw-1", "participant_id": "p"}, "seal_id")
        self.refused(S.amend, {"request_id": "some-draw-1", "participant_id": "p"}, "note")
        self.refused(S.draw, {"request_id": "draw-req-0001", "families": 2, "commission": "C", "participant_id": "p",
                              "purpose": "x", "seal_id": "seal-0123456789abcdef", "claim": "visible"}, "claim")
        self.refused(S.draw, {"request_id": "draw-req-0002", "families": 2, "commission": "C", "participant_id": "p",
                              "purpose": "x", "seal_id": "not-a-seal"}, "seal_id")

    def test_sealed_flow_and_provenance_order(self):
        S = self.S
        sd = S.seal({"request_id": "seal-req-0001", "commission": "C-S", "claim": "The sealed claim.",
                     "sealed_by": "lead"})
        self.assertNotIn("The sealed claim.", json.dumps(sd))
        rec = (self.root / "requests" / "seal-req-0001.json").read_text()
        self.assertNotIn("The sealed claim.", rec)                     # the request record keeps only a digest
        again = S.seal({"request_id": "seal-req-0001", "commission": "C-S", "claim": "The sealed claim.",
                        "sealed_by": "lead"})
        self.assertTrue(again["replayed"])
        self.assertEqual(again["seal_id"], sd["seal_id"])
        d = S.draw({"request_id": "sealed-draw-001", "families": 2, "commission": "C-S", "participant_id": "reader",
                    "purpose": "blind", "seal_id": sd["seal_id"]})
        self.assertEqual(d["provenance"]["seal_id"], sd["seal_id"])
        msg = self.refused(S.unseal, {"seal_id": sd["seal_id"], "request_id": "sealed-draw-001",
                                      "participant_id": "lead"}, "request_id")
        self.assertIn("bank_answers", msg)
        S.answers({"request_id": "sealed-draw-001", "participant_id": "reader", "answers": {"q1": "a"}})
        self.refused(S.answers, {"request_id": "sealed-draw-001", "participant_id": "reader", "answers": {"q1": "b"}},
                     "answers")
        u = S.unseal({"seal_id": sd["seal_id"], "request_id": "sealed-draw-001", "participant_id": "lead"})
        self.assertEqual(u["claim"], "The sealed claim.")
        S.amend({"request_id": "sealed-draw-001", "participant_id": "reader", "note": "later note"})
        pv = S.provenance({"batch": "sealed-draw-001"})
        kinds = [e["event"] for e in pv["events"]]
        for k in ("seal", "preregister", "select", "open_batch", "answers", "unseal", "amend"):
            self.assertIn(k, kinds)
        self.assertLess(kinds.index("answers"), kinds.index("unseal"))
        self.assertTrue(pv["sealed_order"]["order"].startswith("ok"))
        self.assertNotIn("The sealed claim.", json.dumps({k: v for k, v in pv.items()}))

    def test_find_open_and_exposure_summary(self):
        S = self.S
        r = S.find({"topic": "synthetic situation", "commission": "C-R", "participant_id": "p", "purpose": "think",
                    "limit": 2})
        self.assertEqual(len(r["results"]), 2)
        o = S.open_({"request_id": "open-000002", "case_id": r["results"][0]["case_id"], "reason": "reference",
                     "participant_id": "p", "commission": "C-R"})
        self.assertIn("C-R", o["excluded_from"])
        ex = S.exposure({})
        self.assertGreaterEqual(ex["summary"]["with_reference_exposure"], 2)
        self.assertIn("with_evaluation_exposure", ex["summary"])


class Casebooks(unittest.TestCase):
    """CascadeLab 1.13.0 through the service: catalogue, casebook curation, reading, casebook draws, authoring."""

    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.root = Path(self.td.name)
        self.S = load_service(self.root)
        self.S.W.init_synthetic(self.S.WD, n_cases=30)
        S = self.S
        S.casebook({"request_id": "cbk-define-01", "action": "define", "casebook": "measurement",
                    "title": "Measurement and inquiry", "description": "Readings and what they can settle.",
                    "commission": "conversation", "participant_id": "curator"})
        S.casebook({"request_id": "cbk-assign-01", "action": "assign", "casebook": "measurement",
                    "members": [{"case_id": f"SYN-{i}", "note": "a reading"} for i in range(0, 16, 2)],
                    "commission": "conversation", "participant_id": "curator"})

    def tearDown(self):
        self.td.cleanup()

    def test_population_documents(self):                     # 1.14.1
        import os
        S = self.S
        orig = S.WD / "original"
        os.chmod(orig, 0o755)
        (orig / "GUIDE.md").write_text("a\nb\n")
        c = S.catalogue({})
        self.assertIn("GUIDE.md", c["population_documents"]["members"])
        d = S.catalogue({"document": "GUIDE.md", "start_line": 2})
        self.assertEqual((d["text"], d["status"]), ("b\n", "historical"))
        for bad in ({"document": ""}, {"document": "GUIDE.md", "start_line": 0},
                    {"document": "GUIDE.md", "start_line": True}):
            with self.assertRaises(S.Bad):
                S.catalogue(bad)
        with self.assertRaises(SystemExit):
            S.catalogue({"document": "cases/collection.json"})

    def test_catalogue_reading_and_draw(self):
        S = self.S
        c = S.catalogue({})
        self.assertEqual([b["id"] for b in c["casebooks"]], ["(whole bank)", "measurement"])
        self.assertEqual(c["casebooks"][1]["families"], 8)
        r = S.find({"casebook": "measurement", "commission": "C-R", "participant_id": "p", "purpose": "think",
                    "limit": 3, "read": True, "request_id": "read-req-0001"})
        self.assertEqual((r["mode"], len(r["results"])), ("random", 3))
        self.assertTrue(all("original" in x for x in r["results"]))
        r2 = S.find({"casebook": "measurement", "commission": "C-R", "participant_id": "p", "purpose": "again",
                     "limit": 3, "request_id": "read-req-0001"})
        self.assertEqual([x["case_id"] for x in r2["results"]], [x["case_id"] for x in r["results"]])
        d = S.draw({"request_id": "cbk-draw-0001", "families": 2, "commission": "C-D", "participant_id": "lead",
                    "purpose": "examine", "casebook": "measurement"})
        self.assertEqual(d["provenance"]["casebook"], "measurement")
        with self.assertRaises(S.Bad):
            S.draw({"request_id": "cbk-draw-0002", "families": 2, "commission": "C-D", "participant_id": "lead",
                    "purpose": "examine", "casebook": "Not An ID"})

    def test_authoring_with_origin_and_casebook(self):
        S = self.S
        a = S.add({"request_id": "add-req-00001", "case": {"original": "Two meters disagree. Which answers?"},
                   "participant_id": "lead", "commission": "C-A", "developed_for": "a claim",
                   "casebooks": {"measurement": "two instruments, one question"}})
        self.assertEqual(a["casebooks"], ["measurement"])
        self.assertTrue(a["developed_for_recorded"])
        L, s = S.ledger_state()
        self.assertIn(a["family"], S.W.authored_for(s, participant_id="lead", commission="C-A"))
        self.assertEqual(S.casebook({"request_id": "cbk-assign-01", "action": "assign", "casebook": "measurement",
                                     "members": [{"case_id": f"SYN-{i}", "note": "a reading"} for i in range(0, 16, 2)],
                                     "commission": "conversation", "participant_id": "curator"})["replayed"], True)


class Repairs(unittest.TestCase):
    """PR #292 review: placement validated before creation; a refused request can be corrected under its id;
    surveys through the service."""

    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        self.root = Path(self.td.name)
        self.S = load_service(self.root)
        self.S.W.init_synthetic(self.S.WD, n_cases=20)
        self.S.casebook({"request_id": "cbk-define-02", "action": "define", "casebook": "measurement",
                         "title": "Measurement", "description": "Readings.", "commission": "conversation",
                         "participant_id": "curator"})

    def tearDown(self):
        self.td.cleanup()

    def cases(self):
        return json.loads((self.S.WD / "working" / "collection.json").read_text())["cases"]

    def test_bad_note_then_corrected_retry_makes_one_case(self):
        S, n0 = self.S, len(self.cases())
        body = {"request_id": "add-req-00009", "case": {"original": "Two gauges. Q?"}, "participant_id": "a",
                "commission": "conversation", "casebooks": {"measurement": "n" * 2000}}
        with self.assertRaises((S.Bad, SystemExit)):
            S.add(body)
        self.assertEqual(len(self.cases()), n0)
        body["casebooks"] = {"measurement": "two gauges, one question"}
        r = S.add(body)
        self.assertEqual(len(self.cases()), n0 + 1)
        self.assertEqual(S.add(body)["id"], r["id"])                       # and a repeat replays it
        self.assertEqual(len(self.cases()), n0 + 1)

    def test_survey_through_the_service(self):
        S = self.S
        S.survey({"action": "start", "survey": "svc-survey", "commission": "conversation", "participant_id": "lead"})
        r = S.find({"survey": "svc-survey", "offset": 0, "limit": 5, "commission": "C", "participant_id": "p",
                    "purpose": "survey"})
        self.assertEqual((r["mode"], r["next_offset"]), ("survey", 5))
        st = S.survey({"action": "status", "survey": "svc-survey"})
        self.assertEqual(st["covered"], 5)

    def test_define_guard_and_retire_through_the_service(self):          # 1.15.0, issues #307 and #308
        S = self.S
        who = {"commission": "conversation", "participant_id": "curator"}
        with self.assertRaises((S.Bad, SystemExit)):                     # a revision that names none is refused
            S.casebook({"request_id": "cbk-revise-01", "action": "define", "casebook": "measurement",
                        "description": "Overwritten.", **who})
        rev = next(b for b in S.catalogue({})["casebooks"] if b["id"] == "measurement")["revision"]
        S.casebook({"request_id": "cbk-define-03", "action": "define", "casebook": "merged", "title": "M",
                    "description": "D", **who})
        mrev = next(b for b in S.catalogue({})["casebooks"] if b["id"] == "merged")["revision"]
        r = S.casebook({"request_id": "cbk-retire-01", "action": "retire", "casebook": "merged",
                        "reason": "merged", "merged_into": "measurement", "expected_revision": mrev, **who})
        self.assertEqual(r["merged_into"], "measurement")
        self.assertEqual([x["id"] for x in S.catalogue({})["retired"]], ["merged"])
        r2 = S.casebook({"request_id": "cbk-revise-02", "action": "define", "casebook": "measurement",
                         "description": "Readings, revised.", "expected_revision": rev, **who})
        self.assertEqual(r2["action"], "revise")

    def test_setting_draw_and_split_through_the_service(self):           # 1.16.0 (Owner, 9 Dec 2026; #327)
        S = self.S
        with self.assertRaises(S.Bad):
            S.draw({"request_id": "set-draw-00", "families": 1, "commission": "C-1", "participant_id": "lead",
                    "purpose": "p", "setting": "office"})
        d = S.draw({"request_id": "set-draw-01", "families": 1, "commission": "C-1", "participant_id": "lead",
                    "purpose": "residential only", "setting": "residential"})
        self.assertEqual(d["provenance"]["setting"], "residential")
        cid = sorted(c["id"] for c in S.LV._cases(S.WD).values() if c["family"] == "syn-family-3")[0]
        r = S.add({"request_id": "svc-split-01", "participant_id": "author", "commission": "C-auth",
                   "case": {"original": "A variant on its own. Q?", "domains": ["fire"], "split_of": cid}})
        self.assertEqual((r["kind"], r["family_from"]), ("split", "syn-family-3"))
        self.assertEqual(S.LV._cases(S.WD)[cid]["use"], "retired")

    def test_commission_line_through_the_service(self):                  # 1.17.0 (Owner, 9 Dec 2026)
        S = self.S
        for bad in (["C-2"], "C-1", ["C-1", "C-1"], ["C-1", "bad name!"]):
            with self.assertRaises(S.Bad):
                S.draw({"request_id": "line-bad-01", "families": 1, "commission": "C-1", "participant_id": "lead",
                        "purpose": "p", "commission_line": bad})
        body = {"request_id": "line-draw-01", "families": 2, "commission": "C-7", "participant_id": "lead",
                "purpose": "line", "commission_line": ["C-7", "C-6"]}
        d = S.draw(body)
        fams = set(d["provenance"]["families"])
        pre = next(e for e in S.W._ledger(S.WD)["events"] if e["event"] == "preregister"
                   and e["prereg_id"] == "line-draw-01")
        self.assertEqual(pre["commission_line"], ["C-7", "C-6"])
        again = S.draw({k: v for k, v in body.items() if k != "commission_line"})   # a pre-1.17.0 retry still matches
        self.assertEqual(set(again["provenance"]["families"]), fams)
        self.assertTrue(again.get("replayed"))
        S.W.close_batch(S.WD, "line-draw-01", "completed", "lead")
        st = S.W.state(S.W._ledger(S.WD))
        self.assertTrue(fams <= S.W.draw_excluded_for(st, "C-6"))           # the commission it continues
        self.assertFalse(fams & S.W.draw_excluded_for(st, "C-5"))           # any other: drawable again


class Gateway(unittest.TestCase):
    """Static: every new bank operation has an MCP tool and a REST operation; bank_open requires commission."""

    @classmethod
    def setUpClass(cls):
        cls.tree = ast.parse(APP.read_text())
        cls.funcs = {n.name: n for n in ast.walk(cls.tree) if isinstance(n, ast.AsyncFunctionDef)}
        rest = next(n for n in ast.walk(cls.tree) if isinstance(n, ast.Assign)
                    and any(isinstance(t, ast.Name) and t.id == "REST" for t in n.targets))
        cls.rest = {k.value for k in rest.value.keys}

    def tool(self, name):
        f = self.funcs[name]
        self.assertTrue(any(isinstance(d, ast.Call) and getattr(d.func, "attr", "") == "tool" for d in f.decorator_list),
                        f"{name} is not an MCP tool")
        return f

    def required(self, f):
        a = f.args
        return [x.arg for x in a.args[: len(a.args) - len(a.defaults)]]

    def test_tools_and_rest(self):
        for n in ("bank_seal", "bank_answers", "bank_unseal", "bank_amend", "bank_find", "bank_catalogue",
                  "bank_casebook", "bank_survey"):
            self.tool(n)
            self.assertIn(n, self.rest)
            self.assertTrue(ast.get_docstring(self.funcs[n]))
        # the Owner, 4 Dec: opening and searching work in conversation too (recorded as global exposure)
        self.assertEqual(self.required(self.tool("bank_open")), ["case_id", "reason"])
        # 1.13.0: a casebook can be read at random, with no topic
        self.assertEqual(self.required(self.tool("bank_find")), [])
        self.assertEqual(self.required(self.tool("bank_casebook")), ["action", "casebook"])
        self.assertIn("seal_id", [x.arg for x in self.tool("bank_draw").args.args])
        self.assertIn("casebook", [x.arg for x in self.tool("bank_draw").args.args])
        self.assertNotIn("protected", ast.get_docstring(self.funcs["bank_draw"]))

    def test_permission_unchanged(self):
        # every new op goes through bank_call, which requires the `bank` permission
        src = APP.read_text()
        for n in ("op_bank_seal", "op_bank_answers", "op_bank_unseal", "op_bank_amend", "op_bank_find",
                  "op_bank_catalogue", "op_bank_casebook", "op_bank_survey"):
            body = ast.get_source_segment(src, self.funcs[n])
            self.assertIn("bank_call(", body, n)
        self.assertIn('C.require(me(), "bank")', ast.get_source_segment(src, self.funcs["bank_call"]))


if __name__ == "__main__":
    unittest.main(verbosity=1)
