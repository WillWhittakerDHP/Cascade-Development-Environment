"""Nothing one commission writes comes back to another as words (OWNER: no historical thinking), tried on every tool.

    python3 CascadeServer/tests/present_routes_test.py      (needs the gateway's requirements and PyYAML)

A synthetic bank, Library, commission store and gateway state. One commission calls every tool that keeps something,
with a planted sentence in each argument in turn, nested ones included and any argument added later too. Then another
commission calls every tool there is, on both transports, with every identifier the first one made. Where a sentence
may be kept is listed below (KEPT_FOR_ITS_OWNER, DESCRIBES); a tool that neither list of tools accounts for fails.
"""
import asyncio
import copy
import json
import os
import re
import subprocess
from pathlib import Path

from synthetic_lab import A, C, MARK, N, REPO, ROWS, SCOPES, call, offered, ok, origin, root, run

# ---- which tools there are. A new one has to be put in one of these
OTHERS_STORE = """commission_open commission_amend commission_close commission_stop commission_status participant_issue session_brief
 question_answer""".split()                    # the commissions' own store: commissions_test, commission_binding_test, surface_test
KEEPS = """bank_draw bank_add bank_open bank_note bank_flag bank_retire bank_apply bank_seal bank_answers bank_unseal bank_amend bank_close
 bank_casebook bank_survey library_register review_declaration first_reading""".split()
IN_A_WORKSPACE = """workspace_create ws_create workspace_retire ws_retire workspace_publish publish workspace_sync sync file_write file_edit
 lean_check lean_verify lean_snippet lab python_script python lake beam beam_tools migrate evaluate_expression inspect_proof_goals
 experiment_with_histories atlas_accept inspect_experimental job_cancel""".split()     # its commission's: present_gate_test, workspace tests
READS = """lab_status status lab_usage workspace_list ws_list workspace_status file_read file_list search_theorems decl_lookup existing sweep_candidates
 bank_find bank_exposure bank_status bank_catalogue bank_applications get_active_foundation inspect_definition landscape development
 compare_unfolded trace_dependencies find_related_mathlib_results compare_versions source_list source_read search fetch retrieve_draw
 inspect_sampling_provenance provenance residual_questions opening_leads library_status library_search library_read library_query library_guide
 atlas_info lesson_feedback lesson_invite""".split()
OPS = ("ops_", "release_")
# HTTP addresses that are not tools, by prefix: what each serves
ROUTES = {"/healthz": "alive or not", "/status/": "alerts; the declarations records cite, by name", "/api/v1/": "the tools again", "/ops": "the ops tools; the Owner's page of what each connection may do",
          "/mcp": "the tools", "/atlas": "the public map: the served edition, a draft page of it, 410 for the rest (atlas_test)",
          "/_lesson/": "a visitor's own lesson", "/.well-known/": "OAuth", "/oauth/": "OAuth", "": "the tools' transport"}
# Every place under the gateway's state directory, and what it holds
STORES = {"workspaces": "records without purpose", "git": "private Git stores", "published": "receipts of a commission's publications", "locks": "", "tokens.json": "",
          "oauth.json": "", "access.json": "what each connection may do, and what it asked for", "secrets": "", "release-receipts": "engineering", "alerts.json": "", "jobs-active.json": "", "admission-hold.json": "",
          "atlas": "page files", "editions": "made from the corpus", "opening-leads": "scope and independence",
          "point-of-use": "digests", "populations": "made from Lean", "questions": "generated, keys and states", "sweep": "made from Lean", "sync": "digests",
          "handed-on": "slots", "test-history": "retired end-to-end slots; a retirement counts them, no tool reads them", "held-commits": "bundles for recovery; no tool reads them", "expindex": "made from Lean"}

# Words that are kept, for the commission that wrote them alone: what an examination asks, claims and answers.
KEPT_FOR_ITS_OWNER = {("bank_draw", "claim"), ("bank_draw", "questions"), ("bank_seal", "claim"), ("bank_answers", "answers"),
                      ("bank_amend", "correction")}
# Words that describe a situation or an outside source, which is what the record is for; anyone may read them.
DESCRIBES = {("bank_add", "case"): {"original", "source_ref"}, ("bank_casebook", "title"): None, ("bank_casebook", "description"): None,
             ("bank_casebook", "sketches"): None,
             ("library_register", "record"): {"title", "authors", "venue", "provenance", "license", "license_source", "traditions"}}


def leaves(v, at=()):
    if isinstance(v, dict):
        for k, x in v.items():
            yield from leaves(x, (*at, k))
        yield (*at, "remark"), None                 # a key the record does not have
    elif isinstance(v, list) and v:
        yield from leaves(v[0], (*at, 0))
    else:
        yield at, v


def put(args, at, value):
    out = copy.deepcopy(args)
    x = out
    for k in at[:-1]:
        x = x[k]
    x[at[-1]] = value
    return out


def planted(tool, args, params):
    """This call with the sentence in each argument in turn: those given, those left out, and inside each."""
    for k in params:
        if (tool, k) in KEPT_FOR_ITS_OWNER or DESCRIBES.get((tool, k), 0) is None or k in ("commission", "participant_id", "sealed_by"):
            continue
        yield (k,), {**args, k: MARK}
        yield (k,), {**args, k: [MARK]}
        for at, _ in leaves(args.get(k), (k,)):
            if len(at) > 1 and not any(x in (DESCRIBES.get((tool, k)) or ()) for x in at):
                yield at, put(args, at, MARK)


def strings(root_, *skip):
    return [str(p.relative_to(root_)) for p in root_.rglob("*") if p.is_file() and ".git" not in p.parts and not p.name.startswith(skip or ("\0",))
            and MARK in p.read_text(errors="ignore")]


async def work_in_a_workspace(names, tools, draw):
    """What one commission writes with the file and publishing tools is its own while it is open, and engineering's after."""
    origin()
    one, two, rel = {"commission": "B9-A01", "participant_id": "lead"}, {"commission": "B9-A02", "participant_id": "lead"}, "COMMISSIONS/B9-A01/Own.lean"
    said, ws = "PLANTED we wrote this beside the Lean", "cascade-research"
    done, r = await call("workspace_create", {**one, "workspace": ws})
    ok(done, "a commission makes a workspace", r)
    done, r = await call("file_write", {**one, "workspace": ws, "path": rel, "content": f"/-- {said} -/\ntheorem own : True := trivial\n"})
    ok(done, "writes in it", r)
    done, r = await call("file_edit", {**one, "workspace": ws, "path": rel, "edits": [{"old_text": "trivial", "new_text": f"trivial -- {said}"}]})
    ok(done, "edits it", r)
    done, r = await call("workspace_publish", {**one, "workspace": ws})
    published = list((root / "gw/published").glob("*.json"))
    ok(done and len(published) == 1, "and publishes it", r)
    head = published[0].stem
    own = [("file_read", {"workspace": ws, "path": rel}), ("source_read", {"path": rel, "source": "exp:" + head}), ("retrieve_draw", {"request_id": draw}),
           ("inspect_sampling_provenance", {"batch_or_request_id": draw}), ("workspace_status", {"workspace": ws}), ("workspace_list", {})]
    for tool, args in own:
        done, r = await call(tool, {**args, **one})
        ok(done and (tool not in ("file_read", "source_read") or said in r), f"{tool}: it reads its own", r)
    values = {"workspace": [ws], "path": [rel, "", "../" + ws + "/repo/" + rel], "source": ["exp:" + head, "exp:" + head[:9]], "population": ["workspace:" + ws, "revision:" + head],
              "base": [head, "lab/b9-a01"], "name": ["own"], "query": ["own"], "a": ["own"], "b": ["own"], "files": [[rel]], "code": ["#check own"], "module_or_path": [rel], "id": ["src:" + rel],
              "content": ["x"], "edits": [[{"old_text": "theorem", "new_text": "lemma"}]], "branch": ["lab/b9-a01"], "op": ["hover"], "expression": ["own"], "script": ["x"], "declaration": ["own"], "line": [1], "column": [1]}
    leaked, touched, tried = [], [], 0
    before = C.read_file(ws, rel)
    for tool in sorted({*IN_A_WORKSPACE, *READS} & names - {"job_cancel"}):
        t = tools.get(tool)
        params = list(t.input_schema.get("properties", {})) if t else ["workspace", "path", "source", "population", "base", "name", "files"]
        for who in ({}, two, {"commission": "B9-A01"}, {"commission": "B9-A01", "participant_id": "critic-9"}, {"commission": "B9-A02", "participant_id": "critic-9"}):
            for i in range(3):
                args = {k: values[k][i % len(values[k])] for k in params if k in values}
                if not {"workspace", "source", "population", "base"} & set(args):
                    continue
                if tool in ("workspace_create", "ws_create"):
                    args["workspace"] = "cascade-research-2"
                for rest in {t is None, tool in A.REST}:
                    done, r = await call(tool, {**args, **who}, rest)
                    tried += 1
                    if said in r:
                        leaked.append((tool, args, who, r[:300]))
                    if "banker-1" in r:
                        leaked.append((tool, who, "names a participant", r[:300]))
    ok(tried > 200 and not leaked, f"no tool gave it to another commission, to none, or to an id that was not issued ({tried} calls)", leaked[:3])
    ok(C.read_file(ws, rel) == before, "nor changed it")
    for who in ({}, {"participant_id": "critic-9"}):
        done, r = await call("commission_status", {"commission": "B9-A01", **who})
        ok(done and "banker-1" not in r and "participants" not in r, "commission_status names no participant to a caller that gave none", r)
    done, r = await call("commission_status", one)
    ok(done and "banker-1" in r, "and does to one that did", r)
    fin = {"commission": "B9-A01", "participant_id": "banker-1"}           # at work when its lead's session ends
    done, r = await call("workspace_create", {**fin, "workspace": "cascade-research-3"})
    ok(done, "a specialist has a workspace of its own", r)
    done, r = await call("commission_stop", {**one, "reason": "done"}, rest=True)
    if not done:
        done, r = await call("commission_stop", one, rest=True)
    ok(done, "the commission is stopped", r)
    for tool, args in own:
        done, r = await call(tool, {**args, **fin})
        ok(done and (tool not in ("file_read", "source_read") or said in r), f"{tool}: a specialist already at work still reads it", r)
    done, r = await call("file_write", {**fin, "workspace": "cascade-research-3", "path": "COMMISSIONS/B9-A01/Last.lean", "content": "theorem last : True := trivial\n"})
    ok(done, "writes", r)
    done, r = await call("workspace_publish", {**fin, "workspace": "cascade-research-3"})
    ok(done, "and publishes", r)
    done, r = await call("participant_issue", {"commission": "B9-A01", "role": "critic"})
    ok(not done and "stopped" in r, "no participant is added to it", r)
    more = [("search_theorems", {"query": "own", "population": "workspace:" + ws}), ("workspace_create", {"workspace": "cascade-research-2", "base": head})]

    async def shut_out(whom, state):
        for tool, args in own + more:
            for who in whom:
                if (tool, who) in (("workspace_list", two), ("workspace_list", {})):
                    continue
                done, r = await call(tool, {**args, **who})
                if tool == "inspect_sampling_provenance" and who in (two, {}):
                    ok(done and '"select"' in r and MARK not in r and "mechanical record" in r, f"how a {state} commission's draw was made stays readable to {who.get('commission', 'a call that names none')}", r)
                else:
                    ok(not done and said not in r, f"{tool}: a {state} commission's is refused to {who.get('participant_id', 'nobody')} of {who.get('commission', 'none')}", r)
    await shut_out((one, two, {}), "stopped")
    done, r = await call("commission_status", one)
    ok(done and "Synthetic" not in r, "its brief is not served", r)
    done, r = await call("commission_close", {"commission": "B9-A01"})
    ok(done, "it is closed", r)
    await shut_out((one, two, {}, fin), "closed")
    done, r = await call("commission_close", {"commission": "B9-A01", "reopen": True, "participant_id": "owner"})
    ok(done and "# Synthetic" in r, "reopened, it answers with its brief", r)
    done, r = await call("file_read", {"workspace": ws, "path": rel, **one})
    ok(done and said in r, "and its lead goes on", r)
    done, r = await call("commission_stop", {"commission": "B9-A01"})
    (Path(os.environ["CASCADE_COMMISSIONS_ROOT"]) / "repo/commissions/B9-A01/COMMISSION.md").unlink()         # as one stopped before the renewal
    done, r = await call("commission_close", {"commission": "B9-A01", "reopen": True, "participant_id": "owner"})
    ok(not done and "text=" in r and "not held" in r, "one whose brief the server does not hold is not reopened without one", r)
    done, r = await call("commission_close", {"commission": "B9-A01", "reopen": True, "participant_id": "owner", "text": "# Given again"})
    ok(done and "# Given again" in r, "and is with one", r)
    done, r = await call("commission_stop", {"commission": "B9-A01"})
    token = A.PRINCIPAL.set(C.Principal("t2", "engineering", [*SCOPES, "ops"]))
    for tool, args in own[:1] + own[3:]:
        done, r = await call(tool, {**args, **one})
        ok(done, f"{tool}: engineering still reads it", r)
    A.PRINCIPAL.reset(token)


async def main():
    tools = {t.name: t for t in await offered()}
    names = {*tools, *A.REST}
    known = {*OTHERS_STORE, *KEEPS, *IN_A_WORKSPACE, *READS}
    ok(not (new := sorted(n for n in names if n not in known and not n.startswith(OPS))), "every tool is accounted for in this test", new)
    def paths(routes, at=""):
        for x in routes:
            here = at + getattr(x, "path", "")
            yield from paths(x.routes, here) if getattr(x, "routes", None) else [here]
    ok(not (new := sorted({p for p in paths(A.inner.routes) if not any(k and p.startswith(k) for k in ROUTES) and p not in ("", "/")})),
       "every HTTP address is accounted for", new)
    src = "\n".join(p.read_text() for p in (REPO / "CascadeServer/gateway/cascade_gateway").glob("*.py"))
    used = {x.split("/")[0] for x in re.findall(r'\bSTATE / "([^"]+)"', src)}
    ok(len(used) > 15 and not (used - set(STORES)), "and every store under the gateway's state", used - set(STORES))
    for cid in ("B9-A01", "B9-A02"):
        done, r = await call("commission_open", {"commission": cid, "text": "# Synthetic"}, rest=True)
        assert done, r
    critic = json.loads((await call("participant_issue", {"commission": "B9-A02", "role": "critic", "purpose": ""}, rest=True))[1])["result"]["participant_id"]
    CASES = json.loads(next(p for p in (root / "bank/wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    dg = lambda n="T.main": {"name": n, **ROWS[n]["digests"]}  # noqa: E731
    mine = {"commission": "B9-A01", "participant_id": "lead"}
    drawn_ids = []

    def rid():
        return f"planted-{next(N):05d}"

    async def do(tool, **args):
        done, r = await call(tool, {**mine, **args}, rest=tool in A.REST)
        assert done, (tool, r)
        r = json.loads(r)
        return r.get("result", r)

    # ---- what the first commission legitimately keeps, words of its own among it
    blind = json.loads((await call("participant_issue", {"commission": "B9-A01", "role": "banker", "purpose": ""}, rest=True))[1])["result"]["participant_id"]
    d1, d2, seal_draw = rid(), rid(), rid()
    drawn = await do("bank_draw", families=2, request_id=d1, claim=MARK, questions=[MARK + "?"], kind="evaluation")
    await do("bank_close", batch=d1, outcome="completed")
    done, r = await call("bank_seal", {"commission": "B9-A01", "sealed_by": "lead", "claim": MARK, "request_id": rid()}, rest=True)
    assert done, r
    seal = json.loads(r)["result"]["seal_id"]
    await do("bank_draw", families=1, request_id=seal_draw, seal_id=seal, participant_id=blind)
    await do("bank_answers", request_id=seal_draw, answers={"q1": MARK}, participant_id=blind)
    await do("bank_amend", request_id=seal_draw, correction={"question": "q1", "answer": MARK}, participant_id=blind)
    await do("bank_unseal", seal_id=seal, request_id=seal_draw)
    await do("bank_close", batch=seal_draw, outcome="completed", participant_id=blind)
    drawn_ids += [d1, seal_draw]
    used = {f for x in (drawn,) for f in x["provenance"]["families"]}
    free = iter([c for c in CASES if c["family"] not in used][::-1])
    case = next(free)
    await do("bank_open", case_id=case["id"], reason="examination", request_id=rid())
    words = case["original"].split(".")[0][:120]
    src = await do("library_register", record_type="source", record={"kind": "paper", "title": "T", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"},
                   "access": {"provenance": "p", "license": "CC-BY"}})

    # ---- every tool that keeps something, the sentence in each argument in turn
    valid = {
        "bank_draw": lambda: dict(mine, families=1, request_id=rid()),
        "bank_add": lambda: dict(mine, request_id=rid(), case={"original": "A meter reads five. What does that settle?", "domains": ["metrology"], "source_ref": "none (constructed)"}),
        "bank_open": lambda: dict(mine, case_id=case["id"], reason="examination", request_id=rid()),
        "bank_note": lambda: dict(mine, case_id=case["id"], use="application", reference="SRC-0001", request_id=rid()),
        "bank_flag": lambda: dict(mine, case_id=case["id"], problem="wording", field="original", reference="SRC-0001", request_id=rid()),
        "bank_retire": lambda: dict(mine, case_id="no-such-case", reason="duplicate", request_id=rid()),
        "bank_apply": lambda: dict(mine, case_id=case["id"], request_id=rid(), concludes=True, evidence=[d1], relation="application",
                                   declarations=[{"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": words}]}], outstanding=["calibrated g"]),
        "bank_seal": lambda: {"commission": "B9-A01", "sealed_by": "lead", "claim": "c", "request_id": rid()},
        "bank_answers": lambda: dict(mine, request_id=d1, answers={"q1": "a"}),
        "bank_unseal": lambda: dict(mine, seal_id=seal, request_id=seal_draw),
        "bank_amend": lambda: dict(mine, request_id=seal_draw, correction={"question": "q1", "answer": "b"}),
        "bank_close": lambda: dict(mine, batch=d1, outcome="completed"),
        "bank_casebook": lambda: dict(mine, action="define", casebook=f"cb-{next(N)}", title="Gauges", description="Readings of gauges.", request_id=rid()),
        "bank_survey": lambda: dict(mine, action="start", survey=f"sv-{next(N)}"),
        "review_declaration": lambda: dict(mine, declarations=[dg()], verdict="narrowed", scope=["readOnce g"], grounds=[{"kind": "declaration", "name": "T.other"}], request_id=rid()),
        "first_reading": lambda: dict(mine, declaration="T.main", account="An account."),
        "library_register": lambda: dict(mine, record_type="source", record={"kind": "paper", "title": "T2", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"}, "access": {"provenance": "p", "license": "CC-BY"}}),
    }
    ok(set(valid) == set(KEEPS), "each of them has a valid call here", set(valid) ^ set(KEEPS))
    good, tried = [], 0
    for tool, fresh in valid.items():
        params = list((tools[tool].input_schema if hasattr(tools[tool], "input_schema") else tools[tool].inputSchema)["properties"])
        done, r = await call(tool, fresh())
        if done:
            good.append(tool)
        for at, _ in list(planted(tool, fresh(), params)):
            for rest in (False, True):
                args = dict(next(a for p, a in planted(tool, fresh(), params) if p == at))
                tried += 1
                await call(tool, args, rest)
    ok(tried > 250, "each argument was tried on both transports", tried)
    ok({"bank_open", "bank_note", "bank_flag", "bank_apply", "review_declaration", "library_register", "bank_casebook", "bank_add"} <= set(good),
       "and the same calls without the sentence are accepted", sorted(set(valid) - set(good)))
    # what earlier versions kept, put straight into the stores
    (root / "gw/workspaces/theirs.json").write_text(json.dumps({"ws": "theirs", "kind": "research", "commission": "B9-A01", "branch": "lab/" + MARK, "purpose": MARK}))
    (root / "gw/sweep").mkdir()
    (root / "gw/sweep/ledger.json").write_text(json.dumps({"fp1": {"state": "examined", "marks": [{"state": "examined", "by": "x", "at": "t", "note": MARK}]}}))
    LB = root / "library/records"
    doc = json.loads((LB / f"source/{src['id']}.json").read_text()); (LB / f"source/{src['id']}.json").write_text(json.dumps(dict(doc, notes=MARK, stance=MARK)))
    ok(any(MARK in p.read_text(errors="ignore") for p in (root / "bank/wd").rglob("*") if p.is_file()), "control: the bank does hold the first commission's claim, questions and answers")

    # ---- another commission, every tool, everything it can name
    theirs = [None, "B9-A02"]
    LBIDS = [p.stem for p in LB.rglob("*.json")]
    ids = {"case_id": [case["id"]], "ids": [[case["id"], case["family"]], LBIDS], "request_id": drawn_ids, "batch_or_request_id": drawn_ids, "batch": drawn_ids,
           "declaration": ["T.main"], "name": ["T.main"], "a": ["T.main"], "b": ["T.other"], "query": ["PLANTED", "gauge"], "topic": ["PLANTED gauge"],
           "workspace": ["theirs"], "path": ["", "RESEARCH", "COMMISSIONS/B9-A01/RETURN.md"], "source": ["exp:" + "1" * 40, src["id"]], "id": ["decl:T.main", "src:RESEARCH/README.md"],
           "module_or_path": ["T"], "key": ["Q-" + "0" * 16], "population": ["workspace:theirs", "revision:" + "1" * 40], "state": ["all"],
           "view": ["full"], "full": [True], "read": [True], "report": [True], "survey": ["sv-0"], "purpose": [""], "sources": [["exp:" + "1" * 40]], "files": [["A.lean"]],
           "pattern": ["PLANTED"], "seed": ["T.main"], "lesson": ["l"], "days": [30]}
    told, leaked, reached = 0, [], set()
    for tool in sorted(n for n in names if n in READS):
        t = tools.get(tool)
        if t is not None:
            schema = getattr(t, "input_schema", None) or t.inputSchema
            params, required = list(schema.get("properties", {})), set(schema.get("required", ()))
        else:
            ps = A.pyinspect.signature(A.REST[tool][0]).parameters.values()
            params, required = [p.name for p in ps if p.kind != p.VAR_KEYWORD], {p.name for p in ps if p.default is p.empty and p.kind != p.VAR_KEYWORD}
        for com in theirs:
            who = {k: v for k, v in (("commission", com), ("participant_id", "lead" if com else None)) if v and (k in params or t is None)}
            base = {k: ids[k][0] for k in required - {"commission", "participant_id"} if k in ids}
            if missing := required - set(base) - {"commission", "participant_id"}:
                ok(False, f"{tool}: this test has a value for each argument it needs", missing)
                break
            for args in [base, *({**base, k: v} for k in params if k in ids for v in ids[k])]:
                for rest in {t is None, tool in A.REST}:
                    done, r = await call(tool, {**args, **who}, rest)
                    told += 1
                    if done:
                        reached.add(tool)
                    if "PLANTED we" in r.replace(json.dumps(args.get("query", "")), ""):
                        leaked.append((tool, args, com, r[max(0, r.index("PLANTED we") - 200):][:260]))
    ok(told > 150, "another commission called every reading tool", told)
    ok(not leaked, "and none returned a sentence of the first one", leaked[:3])
    must = {"bank_exposure", "bank_catalogue", "bank_find", "bank_applications", "inspect_sampling_provenance", "library_query", "library_search", "lab_usage",
            "sweep_candidates", "workspace_list"}
    ok(must <= reached, "the stores it reads did answer it", must - reached)
    done, r = await call("retrieve_draw", {"request_id": d1, "commission": "B9-A02", "participant_id": "lead"})
    ok(not done, "another commission's packet is refused", r)
    done, r = await call("retrieve_draw", {"request_id": d1, "commission": "B9-A01", "participant_id": "lead"})
    ok(done and drawn["provenance"]["families"][0] in r, "the drawing commission still reads its own", r)
    done, r = await call("inspect_sampling_provenance", {"batch_or_request_id": seal_draw, "commission": "B9-A02", "participant_id": "lead"})
    ok(done and '"select"' in r and "answers" in r, "and anyone sees that and how a draw was made", r)

    # ---- where the sentence lies on disk: the places that keep it for its owner, and what was put there as old data
    held = [f for f in strings(root) if not f.startswith(("bank/wd/", "bank/requests/", "bank/packets/"))]
    planted_here = {"gw/workspaces/theirs.json", "gw/sweep/ledger.json", f"library/records/source/{src['id']}.json"}
    ok(not (stray := [f for f in held if f not in planted_here and "/requests/" not in f]), "no other store, log or cache holds it", stray)
    ok(critic, "setup")

    # ---- an argument a tool does not have is refused, on every tool, before anything is done
    heard = []
    for tool in sorted(tools):
        done, r = await call(tool, {"nota": "x"})
        if done or "takes no nota" not in r:
            heard.append((tool, r[:120]))
    ok(not heard and len(tools) > 60, f"none of {len(tools)} tools drops an argument in silence", heard[:3])
    done, r = await call("bank_apply", dict(valid["bank_apply"](), conclusion="It holds.", scope="everywhere"))
    ok(not done and "conclusion, scope" in r and "concludes" in r, "the refusal names it and what the tool takes", r)

    # ---- a case written while developing a claim is no evidence for it, whichever of its declarations a draw names
    done, r = await call("bank_add", dict(valid["bank_add"](), developed_for=["T.main", "T.other"]))
    first = lambda r: json.JSONDecoder().raw_decode(r[r.index("{"):])[0]  # noqa: E731
    made = first(r)
    ok(done and made.get("developed_for_recorded"), "a case names the declarations it was developed for", r)
    done, r = await call("bank_add", dict(valid["bank_add"](), developed_for=["we were testing the lemma"]))
    ok(not done, "by name, never in words", r)
    spare = iter(dict.fromkeys(c["family"] for c in CASES if c["family"] not in used and c["family"] != case["family"]))
    for claim in ("T.main", "T.other", None):
        fams, book = [made["family"]] + ([next(spare), next(spare)] if claim else []), f"dev-{next(N)}"
        done, r = await call("bank_casebook", dict(mine, action="define", casebook=book, title="Gauges", description="Readings of gauges.", request_id=rid()))
        done, r = await call("bank_casebook", dict(mine, action="assign", casebook=book, members=[{"family": f} for f in fams], request_id=rid()))
        ok(done, "a casebook with it", r)
        done, r = await call("bank_draw", {"commission": "B9-A02", "participant_id": critic, "families": max(1, len(fams) - 1), "casebook": book, "request_id": rid(),
                                           **({"claim_record": claim} if claim else {})})
        got = first(r)["provenance"] if done else {}
        if claim:
            ok(done and sorted(got["families"]) == sorted(fams[1:]), f"a draw for {claim} leaves it out", r)
        else:
            ok(done and got["families"] == fams and [x.split("@")[0] for x in got["authored_in_bank"][0]["developed_for"]] == ["T.main", "T.other"],
               "a draw that names no claim may hold it, and says what it was developed for", r)
    await work_in_a_workspace(names, tools, d1)
    await work_without_a_commission(names, tools)


async def work_without_a_commission(names, tools):
    """A workspace made without a commission is its maker's, on both transports; it and an ended commission's are handed on."""
    said = "PLANTED we wrote this for nobody"
    first = lambda r: json.JSONDecoder().raw_decode(r[r.index("{"):])[0]  # noqa: E731
    done, r = await call("workspace_create", {"workspace": "cascade-research-9"})
    ok(done, "a session without a commission makes a workspace", r)
    mine, bare = first(r)["ws"], "cascade-research-9"
    for rest in (False, True):
        for tool, args in (("file_write", {"path": "Own.lean", "content": f"-- {said}\n"}), ("file_read", {"path": "Own.lean"})):
            done, r = await call(tool, {**args, "workspace": mine}, rest)
            ok(done and (tool != "file_read" or said in r), f"{tool}: by the name and key it was given", r)
    fill = {"path": "Own.lean", "content": "x", "files": ["Own.lean"], "query": "Own", "base": "main", "name": "x", "a": "x", "b": "x", "code": "x", "population": "workspace:" + bare}
    bad = []
    for tool in sorted({*IN_A_WORKSPACE, *READS} & names - {"job_cancel"}):
        params = list(tools[tool].input_schema.get("properties", {})) if tool in tools else ["workspace", "path", "population"]
        for who in ({}, {"commission": "B9-A02", "participant_id": "lead"}):
            for ws in (bare, bare + ":", bare + ":guess"):
                done, r = await call(tool, {**{k: v for k, v in fill.items() if k in params}, **({"workspace": ws} if "workspace" in params else {}), **who}, tool in A.REST)
                if said in r or done and "workspace" in params and tool not in ("workspace_list", "ws_list"):
                    bad.append((tool, ws, who, r[:200]))
    ok(not bad, "no tool opens it to a session that has the name alone", bad[:3])
    done, r = await call("workspace_create", {"workspace": mine})
    ok(done and first(r)["reused"] and first(r)["ws"] == mine, "its maker takes it up again by the key", r)
    done, r = await call("workspace_create", {"workspace": mine, "base": "atlas"})
    ok(not done, "and is refused another checkout of it", r)
    await call("search_theorems", {"query": "Own", "population": "workspace:" + mine})
    await call("file_read", {"workspace": mine + "x", "path": "Own.lean"})
    log = "".join(p.read_text() for p in (root / "srv/state").rglob("*.jsonl"))
    seen = [(await call("lab_usage", {}, rest))[1] for rest in (False, True)]
    ok(f'"workspace": "{bare}"' in log and bare in seen[0] and mine.partition(":")[2] not in log + "".join(seen), "neither the record of calls nor lab_usage has the key, whatever became of the call")
    done, r = await call("file_write", {"workspace": mine, "path": "NOTES.md", "content": said})
    ok(not done and "holds Lean" in r, "it takes no prose file", r)
    C.HAND_ON_IDLE_SECS, kept = 0, C.HAND_ON_IDLE_SECS
    two = {"commission": "B9-A02", "participant_id": "lead"}
    done, r = await call("workspace_create", {"workspace": bare, **two})
    ok(done and said not in C.git(bare, "log", "--all", "-p") and not (C.WS_ROOT / bare / "repo/Own.lean").exists(), "idle, it is handed on empty, unpublished work and all", r)
    done, r = await call("commission_open", {"commission": "B9-A77", "text": "# Q"}, rest=True)
    ended = {"commission": "B9-A77", "participant_id": "lead"}
    await call("workspace_create", {"workspace": "cascade-research-8", **ended})
    await call("file_write", {"workspace": "cascade-research-8", "path": "Own.lean", "content": f"-- {said}\n", **ended})
    done, r = await call("workspace_create", {"workspace": "cascade-research-8", **two})
    ok(not done and "not published" in r, "an open commission's unpublished Lean keeps its workspace", r)
    C.HAND_ON_IDLE_SECS = kept
    await call("commission_stop", {"commission": "B9-A77"})
    done, r = await call("workspace_create", {"workspace": "cascade-research-8", **two})
    ok(done and not (C.WS_ROOT / "cascade-research-8/repo/Own.lean").exists(), "and gives it up once the commission has stopped", r)

    # an earlier tree of main is served to nobody, whoever names it
    now_, early = sorted(C.on_main(), key=C.served, reverse=True)
    done, r = await call("commission_open", {"commission": "B9-A78", "text": f"# Read {early}", "revisions": [early, now_]})
    ok(done, "a commission is opened with revisions", r)
    for commit, want in ((early, False), (now_, True)):
        for rest in (False, True):
            done, r = await call("source_read", {"path": "CascadeMemory/Old.lean" if not want else "CascadeMemory/A.lean", "source": "exp:" + commit, "commission": "B9-A78", "participant_id": "lead"}, rest)
            ok(done is want and MARK not in r, f"source_read: {'the present' if want else 'an earlier'} tree of main is {'' if want else 'not '}served", r)
        done, r = await call("workspace_create", {"workspace": "cascade-research-7", "base": "exp:" + commit, "commission": "B9-A78", "participant_id": "lead"})
        ok(done is want, f"workspace_create: nor {'refused' if want else 'started from'}", r)
    done, r = await call("commission_open", {"commission": "C978", "text": "# Q", "store": "corpus:" + early})
    ok(not done and "earlier tree" in r, "nor does Phase C open on one", r)

    await ended_and_page()


async def ended_and_page():
    """A specialist who was not at work gets no day by a second stop, nor by stopping what is closed; and a draft of the
    Atlas page neither opens a commission's older branch nor keeps notes."""
    lead, crit = ({"commission": "B9-A79", "participant_id": x} for x in ("lead", "critic-1"))
    await call("commission_open", {"commission": "B9-A79", "text": "# Q"}, rest=True)
    await call("participant_issue", {"commission": "B9-A79", "role": "critic", "purpose": ""}, rest=True)
    ws = "cascade-research-10"
    await call("workspace_create", {"workspace": ws, **lead})
    done, r = await call("file_write", {"workspace": ws, "path": "Own.lean", "content": f"-- {MARK}\n", **lead})
    ok(done, "a commission with a file and a specialist", r)
    record = Path(os.environ["CASCADE_COMMISSIONS_ROOT"]) / "repo/commissions/B9-A79/commission.yaml"

    def age(key, at):
        record.write_text(re.sub(rf"({key}: ).*", lambda m: f"{m[1]}'{at}'", record.read_text()))
    age("issued_at", "2026-01-01T00:00:00Z")
    done, r = await call("file_read", {"workspace": ws, "path": "None.lean", **crit})
    ok(not done, "its specialist, issued long ago, has a call refused", r)
    read = {"workspace": ws, "path": "Own.lean", **crit}

    async def shut(when):
        for rest in (False, True):
            done, r = await call("file_read", read, rest)
            ok(not done and MARK not in r, f"{when}: a specialist who was not at work reads nothing", r)
    await call("commission_stop", {"commission": "B9-A79"})
    await shut("stopped")
    earlier = C.time.strftime("%Y-%m-%dT%H:%M:%SZ", C.time.gmtime(C.time.time() - 7200))
    age("stopped_at", earlier)
    done, r = await call("commission_stop", {"commission": "B9-A79"})
    ok(done and earlier in record.read_text(), "stopped twice, it keeps the first time", r)
    await shut("stopped twice")
    await call("commission_close", {"commission": "B9-A79"})
    done, r = await call("commission_stop", {"commission": "B9-A79"})
    ok(not done and "reopened" in r, "a closed one is not stopped", r)
    await shut("closed, then stopped")

    src = root / "origin"
    g = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True)  # noqa: E731
    g("checkout", "-qb", "lab/b9-a02-old", "main~1")
    (src / "CascadeMemory/account.md").write_text(MARK)
    g("add", "-A"); g("commit", "-qm", "old"); g("checkout", "-q", "--orphan", "atlas"); g("rm", "-rfq", ".")
    (src / "Atlas/app").mkdir(parents=True); (src / "Atlas/app/index.html").write_text("<html><p>page</p></html>\n")
    g("add", "-A"); g("commit", "-qm", "page"); g("checkout", "-q", "main")
    plain, two, page = C.git, {"commission": "B9-A02", "participant_id": "lead"}, "Atlas/app/index.html"
    C.git = lambda w, *a, **k: plain(w, *(("-c", "protocol.file.allow=always", *a) if a[0] == "fetch" else a), **k)
    for rest in (False, True):
        done, r = await call("ws_create" if rest else "workspace_create", {"workspace": "atlas-x", "base": "atlas", "branch": "lab/b9-a02-old", **two}, rest)
        ok(not done and "leave it out" in r, "a draft of the page is not made on another branch", r)
    done, r = await call("workspace_create", {"workspace": "atlas-x", "base": "atlas", **two})
    ok(done, "it is made on the page's own", r)
    for path in ("Atlas/NOTES.md", "NOTES.md", "Own.lean", "Atlas/x.json"):
        done, r = await call("file_write", {"workspace": "atlas-x", "path": path, "content": MARK, **two})
        ok(not done and "draft of the Atlas page" in r, f"and takes no {path}", r)
    done, r = await call("python_script", {"workspace": "atlas-x", "script": "x.py", **two})
    ok(not done and "draft of the Atlas page" in r, "nor a job that could write one", r)
    done, r = await call("file_edit", {"workspace": "atlas-x", "path": page, "edits": [{"old_text": "page", "new_text": "new page"}], **two})
    ok(done, "the page is edited", r)
    (C.WS_ROOT / "atlas-x/repo/Atlas/NOTES.md").write_text(MARK)
    done, r = await call("atlas_accept", {"workspace": "atlas-x", **two})
    ok(done and "NOTES" not in r, "and accepted, alone", r)
    done, r = await call("workspace_create", {"workspace": "atlas-y", "base": "atlas", **lead, "commission": "B9-A78"})
    told = [await call("file_read", {"workspace": "atlas-y", "path": p, **lead, "commission": "B9-A78"}) for p in (page, "Atlas/NOTES.md")]
    ok(done and told[0][0] and "new page" in told[0][1] and not told[1][0] and MARK not in told[1][1], "the next commission's draft is the new page and no note", told)
    C.git = plain


run(main)
