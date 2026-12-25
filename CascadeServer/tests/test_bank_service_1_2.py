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


RESOLVER = REPO / "CascadeMemory" / "consolidation" / "resolver.py"


def table(path, at="New.name", statement="d"):
    """A small resolver table: one declaration, whose statement digest is d… and closure digest c…"""
    row = ["New", "CascadeMemory/New.lean", statement * 32, "c" * 32, "f" * 32]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({"schema": "CASCADE-RESOLVER-2", "present": {at: [row]}}))


def load_service(root):
    if "cascade_resolver" not in sys.modules:            # installed beside the service by deploy step 60
        spec = importlib.util.spec_from_file_location("cascade_resolver", RESOLVER)
        sys.modules["cascade_resolver"] = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sys.modules["cascade_resolver"])
    os.environ["CASCADE_RESOLVER_TABLE"] = str(root / "table" / "resolver.json")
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

    def test_a_claim_is_a_declaration_followed_through_the_served_table(self):
        S = self.S
        S.resolver()
        self.assertIn("no resolver table", self.refused(S.claim_ref, "New.name", "claim_record"))
        table(self.root / "table" / "resolver.json")
        S.resolver()
        ref = "New.name@" + "d" * 32
        self.assertEqual((S.claim_ref("New.name"), S.claim_ref(ref), S.claim_ref("abcd2345")), (ref, ref, "abcd2345"))
        self.refused(S.claim_ref, "Nobody.knows", "claim_record")
        self.refused(S.claim_ref, "a list, of names", "claim_record")
        base = {"families": 2, "participant_id": "lead"}
        one = S.draw({**base, "request_id": "decl-draw-1", "commission": "C1", "claim_record": ref})
        S.close({"batch": "decl-draw-1", "outcome": "completed", "participant_id": "lead"})
        self.assertEqual(S.provenance({"batch": "decl-draw-1", "viewer": "engineering"})["claim_now"]["now"]["name"], "New.name")
        seal = S.seal({"request_id": "decl-seal-1", "commission": "C2", "sealed_by": "lead", "claim": "secret",
                       "claim_record": "New.name"})
        two = S.draw({**base, "request_id": "decl-draw-2", "commission": "C2", "participant_id": "banker-1",
                      "seal_id": seal["seal_id"]})
        self.assertFalse(set(one["provenance"]["families"]) & set(two["provenance"]["families"]))
        # neither this draw's record nor another's shows what the sealed identity excluded, until it is opened
        p = S.provenance({"batch": "decl-draw-2", "viewer": "engineering"})
        self.assertNotIn("New.name", json.dumps(p))
        self.assertEqual(p["rule"]["evaluation"]["usage_review"]["excluded_families"], "withheld")
        self.assertFalse([k for e in p["events"] for k in e if k in S.W.CLAIM_DERIVED])
        S.answers({"request_id": "decl-draw-2", "participant_id": "banker-1", "answers": "blind"})
        S.close({"batch": "decl-draw-2", "outcome": "completed", "participant_id": "banker-1"})
        for i, claim in enumerate(("New.name", "New.name@" + "e" * 32, "abcd2345", None)):
            S.draw({**base, "families": 1, "request_id": f"decl-other-{i}", "commission": f"C{i + 5}", "claim_record": claim})
            S.close({"batch": f"decl-other-{i}", "outcome": "completed", "participant_id": "lead"})
            p = S.provenance({"batch": f"decl-other-{i}", "viewer": "engineering"})
            self.assertIn("whether 2 families", p["withheld"])          # the same whatever this draw's claim is
            left = p["rule"]["evaluation"]["usage_review"]["excluded_families"]
            self.assertFalse(set(two["provenance"]["families"]) & set(left))
        self.assertEqual(S.unseal({"seal_id": seal["seal_id"], "request_id": "decl-draw-2",
                                   "participant_id": "banker-1"})["claim_record"], ref)
        p = S.provenance({"batch": "decl-draw-2", "viewer": "engineering"})
        self.assertEqual(p["claim_now"]["now"]["name"], "New.name")
        self.assertTrue(set(one["provenance"]["families"]) <= set(p["rule"]["evaluation"]["usage_review"]["excluded_families"]))
        table(self.root / "table" / "resolver.json", at="Newer.name")          # a new edition is read without a restart
        S.resolver()
        self.assertEqual(S.CL.now("Newer.name@" + "d" * 32)["now"]["name"], "Newer.name")
        # a statement digest alone does not say which declaration it was, so nothing is settled to differ from it
        self.assertEqual(S.CL.now(ref)["status"], "unresolved")
        self.assertTrue(S.CL.may_be_same(ref, "Newer.name@" + "d" * 32))

    def test_a_card_is_one_claim_before_and_after_its_key(self):
        S = self.S
        S.draw({"request_id": "card-draw-1", "families": 2, "commission": "C1", "participant_id": "lead",
                "claim_record": "2026-12-08-a-claim"})
        S.validate_draw({"request_id": "card-draw-2", "families": 2, "commission": "C2", "participant_id": "lead", "claim_record": "abcd2345", "claim_record_ids": ["2026-12-08-a-claim", "abcd2345"]})
        self.assertTrue(S.CL.may_be_same("abcd2345", "2026-12-08-a-claim"))
        self.refused(S.card_ids, {"claim_record_ids": ["no such form"]}, "claim_record_ids")

    def test_applications(self):
        S = self.S
        table(self.root / "table" / "resolver.json")
        S.resolver()
        cid = json.loads(S.W._coll(S.WD).read_text())["cases"][0]["id"]
        S.open_({"request_id": "open-app-01", "case_id": cid, "participant_id": "lead", "reason": "examination", "commission": "C1"})
        body = {"request_id": "apply-0001", "case_id": cid, "commission": "C1", "participant_id": "lead",
                "declarations": [{"declaration": "New.name", "premises": [{"premise": "oneSource g"}]}]}
        r = S.apply_(body)
        self.assertEqual((r["outstanding"], S.apply_(body)["replayed"]), (1, True))
        self.refused(S.apply_, {**body, "request_id": "apply-0002", "declarations": [{"premises": []}]}, "declaration")
        q = {"declaration": "New.name@" + "d" * 32, "commission": "C2", "participant_id": "critic"}
        a = S.applications(q)["applications"][0]["declarations"][0]
        self.assertEqual((a["declaration"], a["standing"]), ("New.name@" + "d" * 32, "current"))
        self.assertEqual(S.applications({**q, "count_only": True})["applications"], 1)
        # what is cited, and applications' ids; nothing of the case
        self.assertEqual(S.cites(), {"citations": [{"name": "New.name", "closure": "c" * 32}], "applications": [r["application_id"]]})

    def test_an_application_is_followed_by_the_closure_digest_it_recorded(self):
        """The declaration and a constant of its statement both have other names: the statement digest is another one."""
        S, at = self.S, self.root / "table" / "resolver.json"
        table(at)
        S.resolver()
        case = json.loads(S.W._coll(S.WD).read_text())["cases"][0]
        S.open_({"request_id": "open-app-01", "case_id": case["id"], "participant_id": "lead", "reason": "examination", "commission": "C1"})
        r = S.apply_({"request_id": "apply-0001", "case_id": case["id"], "commission": "C1", "participant_id": "lead",
                      "declarations": [{"declaration": "New.name", "premises": []}]})
        table(at, at="Newer.name", statement="b")
        S.resolver()
        now = "Newer.name@" + "b" * 32
        a = S.applications({"declaration": now, "commission": "C1", "participant_id": "lead"})["applications"][0]["declarations"][0]
        self.assertEqual((a["now"]["now"]["name"], a["standing"]), ("Newer.name", "current"))
        c = S.application({"application_id": r["application_id"], "commission": "C1", "participant_id": "lead"})["declarations"][0]
        self.assertEqual(c["now"]["now"]["name"], "Newer.name")
        # and wherever else that reference stands: the case is spent for it, and not for another declaration
        s = S.W.state(S.W._ledger(S.WD))
        self.assertIn(case["family"], S.W.authored_for(s, now, "critic", "C9"))
        doc = json.loads(at.read_text())
        doc["present"]["Other.name"] = [["New", "x", "1" * 32, "2" * 32, None]]
        at.write_text(json.dumps(doc))
        S.resolver()
        self.assertNotIn(case["family"], S.W.authored_for(s, "Other.name@" + "1" * 32, "critic", "C9"))
        # a definition beneath it changed: it is found by its name, and what was assessed is not what stands
        table(at)
        doc = json.loads(at.read_text())
        doc["present"]["New.name"][0][3] = "9" * 32
        at.write_text(json.dumps(doc))
        S.resolver()
        a = S.applications({"declaration": "New.name", "commission": "C1", "participant_id": "lead"})["applications"][0]["declarations"][0]
        self.assertIn("a definition it rests on", a["standing"])

    def refused(self, fn, body, field):
        with self.assertRaises((self.S.Bad, SystemExit)) as cm:
            fn(body)
        msg = str(cm.exception)
        self.assertTrue(msg.startswith(field + ":") or f" {field}:" in msg or f"\n{field}:" in msg, msg)
        return msg

    def test_refusals_name_the_field_and_rule(self):
        S = self.S
        self.refused(S.open_, {"request_id": "open-000001", "case_id": "SYN-1", "reason": "examination",
                               "participant_id": "p"}, "commission")
        self.refused(S.find, {"topic": "synthetic", "participant_id": "p"}, "commission")
        self.refused(S.find, {"commission": "C", "participant_id": "p"}, "topic")
        self.refused(S.find, {"topic": "synthetic", "commission": "C", "participant_id": "p",
                              "limit": 99}, "limit")
        self.refused(S.seal, {"request_id": "seal-req-0001", "commission": "C", "sealed_by": "lead"}, "claim")
        self.refused(S.seal, {"request_id": "seal-req-0001", "claim": "c", "sealed_by": "lead"}, "commission")
        self.refused(S.answers, {"request_id": "no-such-draw", "participant_id": "p", "answers": "x"}, "request_id")
        self.refused(S.answers, {"request_id": "x", "participant_id": "p", "answers": "x"}, "request_id")
        self.refused(S.answers, {"request_id": "some-draw-1", "participant_id": "p", "answers": ""}, "answers")
        self.refused(S.unseal, {"seal_id": "bogus", "request_id": "some-draw-1", "participant_id": "p"}, "seal_id")
        self.refused(S.amend, {"request_id": "some-draw-1", "participant_id": "p"}, "correction")
        self.refused(S.draw, {"request_id": "draw-req-0001", "families": 2, "commission": "C", "participant_id": "p", "seal_id": "seal-0123456789abcdef", "claim": "visible"}, "claim")
        self.refused(S.draw, {"request_id": "draw-req-0002", "families": 2, "commission": "C", "participant_id": "p", "seal_id": "not-a-seal"}, "seal_id")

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
        d = S.draw({"request_id": "sealed-draw-001", "families": 2, "commission": "C-S", "participant_id": "reader", "seal_id": sd["seal_id"]})
        self.assertEqual(d["provenance"]["seal_id"], sd["seal_id"])
        msg = self.refused(S.unseal, {"seal_id": sd["seal_id"], "request_id": "sealed-draw-001",
                                      "participant_id": "lead"}, "request_id")
        self.assertIn("bank_answers", msg)
        S.answers({"request_id": "sealed-draw-001", "participant_id": "reader", "answers": {"q1": "a"}})
        self.refused(S.answers, {"request_id": "sealed-draw-001", "participant_id": "reader", "answers": {"q1": "b"}},
                     "answers")
        u = S.unseal({"seal_id": sd["seal_id"], "request_id": "sealed-draw-001", "participant_id": "lead"})
        self.assertEqual(u["claim"], "The sealed claim.")
        S.amend({"request_id": "sealed-draw-001", "participant_id": "reader", "correction": {"question": "q1", "answer": "c"}})
        pv = S.provenance({"batch": "sealed-draw-001", "viewer": "engineering"})
        kinds = [e["event"] for e in pv["events"]]
        for k in ("seal", "preregister", "select", "open_batch", "answers", "unseal", "amend"):
            self.assertIn(k, kinds)
        self.assertLess(kinds.index("answers"), kinds.index("unseal"))
        self.assertTrue(pv["sealed_order"]["order"].startswith("ok"))
        self.assertNotIn("The sealed claim.", json.dumps({k: v for k, v in pv.items()}))

    def test_find_open_and_exposure_summary(self):
        S = self.S
        r = S.find({"topic": "synthetic situation", "commission": "C-R", "participant_id": "p",
                    "limit": 2})
        self.assertEqual(len(r["results"]), 2)
        o = S.open_({"request_id": "open-000002", "case_id": r["results"][0]["case_id"], "reason": "comparison",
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
                    "members": [{"case_id": f"SYN-{i}"} for i in range(0, 16, 2)],
                    "commission": "conversation", "participant_id": "curator"})

    def tearDown(self):
        self.td.cleanup()

    def test_catalogue_reading_and_draw(self):
        S = self.S
        c = S.catalogue({})
        self.assertEqual([b["id"] for b in c["casebooks"]], ["(whole bank)", "measurement"])
        self.assertEqual(c["casebooks"][1]["families"], 8)
        r = S.find({"casebook": "measurement", "commission": "C-R", "participant_id": "p",
                    "limit": 3, "read": True, "request_id": "read-req-0001"})
        self.assertEqual((r["mode"], len(r["results"])), ("random", 3))
        self.assertTrue(all("original" in x for x in r["results"]))
        r2 = S.find({"casebook": "measurement", "commission": "C-R", "participant_id": "p",
                     "limit": 3, "request_id": "read-req-0001"})
        self.assertEqual([x["case_id"] for x in r2["results"]], [x["case_id"] for x in r["results"]])
        d = S.draw({"request_id": "cbk-draw-0001", "families": 2, "commission": "C-D", "participant_id": "lead", "casebook": "measurement"})
        self.assertEqual(d["provenance"]["casebook"], "measurement")
        with self.assertRaises(S.Bad):
            S.draw({"request_id": "cbk-draw-0002", "families": 2, "commission": "C-D", "participant_id": "lead", "casebook": "Not An ID"})

    def test_authoring_with_origin_and_casebook(self):
        S = self.S
        a = S.add({"request_id": "add-req-00001", "case": {"original": "Two meters disagree. Which answers?"},
                   "participant_id": "lead", "commission": "C-A", "casebooks": ["measurement"]})
        self.assertEqual(a["casebooks"], ["measurement"])
        L, s = S.ledger_state()
        self.assertIn(a["family"], S.W.authored_for(s, participant_id="lead", commission="C-A"))
        self.assertEqual(S.casebook({"request_id": "cbk-assign-01", "action": "assign", "casebook": "measurement",
                                     "members": [{"case_id": f"SYN-{i}"} for i in range(0, 16, 2)],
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

    def test_bad_casebook_then_corrected_retry_makes_one_case(self):
        S, n0 = self.S, len(self.cases())
        body = {"request_id": "add-req-00009", "case": {"original": "Two gauges. Q?"}, "participant_id": "a",
                "commission": "conversation", "casebooks": {"measurement": "a remark"}}
        with self.assertRaises((S.Bad, SystemExit)):
            S.add(body)
        self.assertEqual(len(self.cases()), n0)
        body["casebooks"] = ["measurement"]
        r = S.add(body)
        self.assertEqual(len(self.cases()), n0 + 1)
        self.assertEqual(S.add(body)["id"], r["id"])                       # and a repeat replays it
        self.assertEqual(len(self.cases()), n0 + 1)

    def test_survey_through_the_service(self):
        S = self.S
        S.survey({"action": "start", "survey": "svc-survey", "commission": "conversation", "participant_id": "lead"})
        r = S.find({"survey": "svc-survey", "offset": 0, "limit": 5, "commission": "C", "participant_id": "p"})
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
            S.draw({"request_id": "set-draw-00", "families": 1, "commission": "C-1", "participant_id": "lead", "setting": "office"})
        d = S.draw({"request_id": "set-draw-01", "families": 1, "commission": "C-1", "participant_id": "lead", "setting": "residential"})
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
                S.draw({"request_id": "line-bad-01", "families": 1, "commission": "C-1", "participant_id": "lead", "commission_line": bad})
        body = {"request_id": "line-draw-01", "families": 2, "commission": "C-7", "participant_id": "lead", "commission_line": ["C-7", "C-6"]}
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
                  "bank_casebook", "bank_survey", "bank_apply", "bank_applications"):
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
                  "op_bank_catalogue", "op_bank_casebook", "op_bank_survey", "op_bank_apply", "op_bank_applications"):
            body = ast.get_source_segment(src, self.funcs[n])
            self.assertIn("bank_call(", body, n)
        self.assertIn('C.require(me(), "bank")', ast.get_source_segment(src, self.funcs["bank_call"]))


if __name__ == "__main__":
    unittest.main(verbosity=1)
