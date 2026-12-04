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
        for n in ("bank_seal", "bank_answers", "bank_unseal", "bank_amend", "bank_find"):
            self.tool(n)
            self.assertIn(n, self.rest)
            self.assertTrue(ast.get_docstring(self.funcs[n]))
        # design #79 step 3: every write names its commission and an issued participant
        self.assertEqual(self.required(self.tool("bank_open")), ["case_id", "reason", "commission", "participant_id"])
        self.assertEqual(self.required(self.tool("bank_find")), ["topic", "commission", "participant_id", "purpose"])
        self.assertIn("seal_id", [x.arg for x in self.tool("bank_draw").args.args])

    def test_permission_unchanged(self):
        # every new op goes through bank_call, which requires the `bank` permission
        src = APP.read_text()
        for n in ("op_bank_seal", "op_bank_answers", "op_bank_unseal", "op_bank_amend", "op_bank_find"):
            body = ast.get_source_segment(src, self.funcs[n])
            self.assertIn("bank_call(", body, n)
        self.assertIn('C.require(me(), "bank")', ast.get_source_segment(src, self.funcs["bank_call"]))


if __name__ == "__main__":
    unittest.main(verbosity=1)
