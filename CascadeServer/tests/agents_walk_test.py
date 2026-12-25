"""Every agent's documented calls, first to last, through the gate (A.mcp.call_tool) on synthetic stores.

    python3 CascadeServer/tests/agents_walk_test.py      (needs the gateway's requirements and PyYAML)

For each page of .claude/agents, the phase skills and the migration runbook: every tool its list or its text names, and
every call it writes out with its arguments, made as that agent makes it, with its commission and participant. A page that
sends an agent to a tool the gate refuses it fails, unless REFUSED says why. Then the flows that cross commissions, in
order: an examination, an application and its outside review, a stopped lead and the specialists it left, ENACT in Phase C.
What needs Lean, the corpus's files or the host stops where the gate lets it through (GATE_ONLY); the rest is really done.
"""
import copy
import json
import re
import sys
from pathlib import Path

from synthetic_lab import A, C, N, REPO, ROWS, SCOPES, call, ok, origin, root, run

sys.path.insert(0, str(REPO / "scripts"))
import check_guidance as G  # noqa: E402

TOOLS = G.allowed_tools(REPO)
REV = "c" * 40
ENGINEERING = C.Principal("t2", "engineering", [*SCOPES, "ops", "release"])
PASSED = []                                         # the tools the gate let through, in order
REALLY = """bank_draw bank_find bank_open bank_exposure bank_status bank_catalogue bank_add bank_note bank_flag bank_casebook bank_survey
 bank_apply bank_applications bank_seal bank_answers bank_unseal bank_amend bank_close retrieve_draw inspect_sampling_provenance
 library_status library_query library_search library_read library_register library_guide commission_open commission_status commission_stop
 commission_close commission_amend participant_issue first_reading review_declaration workspace_create workspace_list
 workspace_status workspace_publish file_write file_edit file_read file_list lab_usage""".split()

_parent = A.MCPServer.call_tool


async def past_the_gate(self, name, arguments, context=None):
    PASSED.append(name)
    if name in REALLY:
        return await _parent(self, name, arguments, context)
    return type("Answer", (), {"is_error": False, "structured_content": {"past the gate": name}, "content": []})()


A.MCPServer.call_tool = past_the_gate


# What a page still names and the gate refuses, with the reason it is right to refuse.
REFUSED = {
    ("C", "library"): "a corpus revision has no Library of its own (trials.py)",
    ("C", "sweep"): "the sweep is of the production corpus",
    ("C", "bank"): "draws and additions are production's; a Phase C case is read with bank_find and bank_open",
    ("C", "retrieve"): "as bank", ("C", "inspect_sampling"): "as bank",
}


def rid():
    return f"walk-{next(N):05d}"


def arguments(ws, s):
    """Plain arguments for each tool, as the pages use it. `s`: what the flow has made so far."""
    d = dict(ROWS["T.main"]["digests"], name="T.main")
    return {
        "search": {"query": "gauge"}, "search_theorems": {"query": "gauge"}, "inspect_definition": {"name": "T.main"}, "existing": {"name": "T.main"},
        "trace_dependencies": {"name": "T.main"}, "compare_unfolded": {"a": "T.main", "b": "T.other"}, "find_related_mathlib_results": {"query": "gauge"},
        "development": {"name": "T"}, "inspect_proof_goals": {"workspace": ws, "path": "A.lean"}, "evaluate_expression": {"workspace": ws, "expression": "1"},
        "inspect_experimental": {"workspace": ws, "source": f"workspace:{ws}", "path": "A.lean", "name": "T.main"}, "source_read": {"path": "A.lean"},
        "file_write": {"workspace": ws, "path": "CascadeMemory/New.lean", "content": "theorem n : True := trivial\n"},
        "file_edit": {"workspace": ws, "path": "CascadeMemory/New.lean", "edits": [{"old_text": "trivial", "new_text": "by trivial"}]},
        "file_read": {"workspace": ws, "path": "CascadeMemory/New.lean"}, "file_list": {"workspace": ws}, "workspace_status": {"workspace": ws},
        "workspace_create": {"workspace": ws}, "workspace_publish": {"workspace": ws}, "workspace_sync": {"workspace": ws}, "workspace_retire": {"workspace": ws},
        "lean_check": {"workspace": ws, "files": ["A.lean"]}, "lean_snippet": {"workspace": ws, "code": "#check T.main"}, "beam": {"workspace": ws, "tool": "lean_sync"}, "beam_tools": {"workspace": ws},
        "lake": {"workspace": ws, "args": ["build"]}, "lab": {"workspace": ws, "args": ["dir", "duplicates"]}, "python_script": {"workspace": ws, "script": "a.py"},
        "experiment_with_histories": {"workspace": ws, "args": []}, "migrate": {"workspace": ws, "action": "assess"}, "job_cancel": {"job": "j"}, "fetch": {"id": "decl:T.main"},
        "residual_questions": {"key": "Q-" + "0" * 16}, "question_answer": {"key": "Q-" + "0" * 16, "response": "premise disputed", "disposition": "settled"},
        "first_reading": {"declaration": "T.main"},
        "review_declaration": {"declarations": [d], "verdict": "stands", "request_id": rid()},
        "bank_draw": {"families": 1, "request_id": rid()}, "bank_open": {"case_id": s["case"], "reason": "rereading", "request_id": rid()}, "bank_exposure": {"ids": [s["case"]]},
        "bank_add": {}, "bank_note": {"case_id": s["case"], "use": "application", "request_id": rid()}, "bank_flag": {"case_id": s["case"], "problem": "wording", "request_id": rid()},
        "bank_casebook": {"action": "define", "casebook": rid(), "title": "Gauges", "description": "Readings of gauges.", "request_id": rid()},
        "bank_survey": {"action": "start", "survey": rid()}, "bank_applications": {"declaration": "T.main"},
        "bank_apply": {"case_id": s["case"], "declarations": [{"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": s["words"]}]}], "request_id": rid()},
        "bank_seal": {"claim": "A claim.", "request_id": rid()}, "bank_find": {},
        "library_query": {"kind": "paper"}, "library_search": {"query": "gauge"}, "library_read": {"source": s["source"], "first_page": 1},
        "library_register": {"record_type": "source", "record": {"kind": "paper", "title": "T", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"}, "access": {"provenance": "p", "license": "CC-BY"}}, "request_id": rid()},
        "commission_status": {}, "participant_issue": {"role": "critic"}, "commission_open": {"text": "# Q", "commission": "B9-A08"},
        "release_workspace_create": {"workspace": "cascade-probe", "branch": "probe/x", "probe": True}, "release_check": {"workspace": "cascade-probe"},
        "release_publish": {"workspace": "candidate-x", "message": "m"}, "ops_deploy": {"commit": "a" * 40}, "ops_status": {}, "ops_native_check": {"build": "b"},
        "compare_versions": {"module_or_path": "T"}, "lesson_feedback": {"lesson": "l"},
    }


def written_out(text):
    """The calls a page writes out, with the values it gives in full: (tool, {argument: value})."""
    for m in re.finditer(r"(?<![\w./-])([a-z]\w*)\(([^()`]*)\)", text):
        if m[1] in TOOLS:
            yield m[1], {k: v[1:-1] if v[0] == '"' else v == "true" for k, v in re.findall(r'(\w+)=("[^"…<\[]+"|true|false)', m[2])}


def named(page):
    text = (REPO / page).read_text()
    body = text.split("\n---\n", 1)[-1]
    listed = G.frontmatter_tools(text)
    said = {x for x in re.findall(r"`(?:mcp__Cascade_[A-Za-z]+__)?([a-z]\w*)[`(]", body) if x in TOOLS}
    return sorted((listed or said) & set(TOOLS)), sorted(said - listed) if listed else [], list(written_out(body))


async def main():
    tools = {t.name: t for t in await A.mcp.list_tools()}
    origin()
    C.git("mirror", "update-ref", "refs/heads/main", "refs/heads/main", bare_dir=C.MIRROR)
    takes = {n: set(t.input_schema["properties"]) for n, t in tools.items()}
    cases = json.loads(next(p for p in (root / "bank/wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    s = {"case": cases[0]["id"], "words": cases[0]["original"].split(".")[0][:120], "source": "SRC-0001"}
    first = lambda r: json.JSONDecoder().raw_decode(r[r.index("{"):])[0]  # noqa: E731

    async def do(what, tool, **args):
        n = len(PASSED)
        done, r = await call(tool, args)
        ok(done and PASSED[n:] == [tool], what, r)
        return first(r) if done and "{" in r else {}

    async def refused(what, tool, says, **args):
        done, r = await call(tool, args)
        ok(not done and says in r, what, r)

    # ---------------------------------------------------------------------------- the commissions, opened by their leads
    for cid in ("B9-A01", "B9-A02", "B001"):
        await do(f"{cid}: its lead opens it", "commission_open", commission=cid, text="# A question", title="Q")
    await do("C001: on a corpus revision", "commission_open", commission="C001", text="# A consolidation", store=f"corpus:{REV}")
    done, r = await call("commission_status", {"commission": "list"})
    ok(done and "B9-A01" in r, "commission_status(\"list\")", r)
    src = await do("a librarian's first source", "library_register", record_type="source", commission="B9-A01", participant_id="lead", request_id=rid(),
                   record={"kind": "paper", "title": "T", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"}, "access": {"provenance": "p", "license": "CC-BY"}})
    s["source"] = src.get("id", s["source"])

    # ----------------------------------------------------------------- each page's tools, as the agent it instructs calls them
    slots = (f"cascade-research-{i}" for i in range(2, 40))
    pages = [(f".claude/agents/cascade-{a}.md", a, cid) for a in ("architect", "lexicographer", "librarian", "archivist", "teacher", "critic", "formalizer", "banker")
             for cid in ("B9-A01", "C001") if not (a == "teacher" and cid == "C001")]
    pages += [(f".claude/skills/{x}/SKILL.md", "lead", c) for x, c in (("phase-a-investigator", "B9-A01"), ("phase-b-synthesizer", "B001"), ("phase-c-consolidator", "C001"))]
    pages += [(".claude/agents/cascade-migration-assistant.md", "migration-assistant", "B9-A01"), (".claude/specialists/MIGRATION_RUNBOOK.md", "migration-assistant", "B9-A01")]
    home = {}
    C.RESEARCH_SLOTS = 40
    seen, shut = set(), {}
    for page, role, cid in pages:
        wide = role == "migration-assistant"
        token = A.PRINCIPAL.set(ENGINEERING) if wide else None
        part = "lead" if role == "lead" else (await do(f"{cid}: its lead issues a {role}", "participant_issue", commission=cid, role=role))["participant_id"]
        who = {"commission": cid, "participant_id": part}
        await do(f"{role}, {cid}: lab_status", "lab_status", **who)
        if cid not in home:
            home[cid] = "cascade-research" if not home else next(slots)
            await do(f"{cid}: a workspace of its own", "workspace_create", workspace=home[cid], commission=cid, participant_id="lead")
            await do(f"{cid}: its lead writes in it", "file_write", commission=cid, participant_id="lead", **arguments(home[cid], s)["file_write"])
        names, extra, calls = named(page)
        mine = home[cid] if role == "lead" or "workspace_create" not in names else next(slots)         # the lead's, or one it made
        if mine != home[cid]:
            await do(f"{role}, {cid}: workspace_create", "workspace_create", workspace=mine, **who)
        fill = arguments(mine, s)
        ok(not extra, f"{page}: names no tool its list leaves out", extra) if role not in ("banker",) else None      # it is told never to seal or retire
        if "first_reading" in names:                         # until it is recorded the reader sees nothing else of the statement
            await do(f"{role}, {cid}: opens a first reading", "first_reading", declaration="T.main", **who)
            await refused(f"{role}, {cid}: and is shown no more of it meanwhile", "inspect_definition", "first reading", name="T.main", **who)
            await do(f"{role}, {cid}: and records it", "first_reading", declaration="T.main", account="It says that main holds.", **who)
            names.remove("first_reading")
        if "bank_apply" in names and cid[0] != "C":
            await do(f"{role}, {cid}: opens the case", "bank_open", case_id=s["case"], reason="authoring", request_id=rid(), **who)
        order = {t: i for i, t in enumerate(("lab_status", "commission_status", "workspace_list", "workspace_create", "file_write", "file_edit", "file_read"))}
        last = {"workspace_publish": 1, "bank_close": 2, "workspace_retire": 3, "commission_stop": 4}
        wrong = []
        for tool, given in sorted([(t, {}) for t in names] + calls, key=lambda c: (last.get(c[0], 0), order.get(c[0], 99), c[0])):
            args = {**copy.deepcopy(fill.get(tool, {})), **given, **{k: v for k, v in who.items() if k in takes[tool]}}
            if tool == "commission_status":
                args["commission"] = cid
            if tool == "commission_open":
                args = {"commission": f"C{900 + next(N) % 90}" if cid == "C001" else f"B9-A{10 + next(N) % 80}", "text": "# Q", **({"store": f"corpus:{REV}"} if cid == "C001" else {})}
            if tool in ("commission_stop", "bank_close", "bank_answers", "bank_unseal", "bank_amend", "retrieve_draw", "inspect_sampling_provenance", "bank_seal"):
                continue                                    # each in its place, in the flows below
            for k in ("workspace", "population"):
                if k in given:                              # a page's example name stands for the agent's own workspace
                    args[k] = fill[tool]["workspace"] if k == "workspace" and tool in fill else args[k]
            if not wide and tool == "release_workspace_create" and cid != "C001":
                continue
            n = len(PASSED)
            done, r = await call(tool, args)
            seen.add((role, tool))
            if (family := (cid[0], tool.split("_")[0] if not tool.startswith("inspect_sampling") else "inspect_sampling")) in REFUSED and PASSED[n:] != [tool]:
                shut.setdefault(role, set()).add(tool)
                if "corpus revision" not in r:
                    wrong.append((tool, given, r[:200]))
                continue
            if tool == "library_read" and PASSED[n:] == [tool] and "record-only" in r:
                continue                                    # the synthetic source has no text
            if PASSED[n:] != [tool] or not done:
                wrong.append((tool, given, family, r[:300]))
        ok(not wrong, f"{role} in {cid}: the {len(names)} tools and {len(calls)} calls its page gives", wrong)
        if token:
            A.PRINCIPAL.reset(token)
    local = {p.stem.removeprefix("cascade-") for p in (REPO / ".claude/agents").glob("*.md") if re.search(r"^tools:.*\b(Bash|Write|Edit)\b", p.read_text(), re.M)}
    ok(local == {"migration-assistant", "teacher"}, "only releases and lesson builds are given a shell on a checkout", local)
    print("refused in Phase C, as REFUSED says: " + "; ".join(f"{r}: {', '.join(sorted(t))}" for r, t in sorted(shut.items())))
    ok({r for r, _ in seen} >= {"architect", "lexicographer", "librarian", "archivist", "migration-assistant", "teacher", "critic", "lead"}, "every agent was walked", {r for r, _ in seen})

    # -------------------- a residual question: whoever it asks for can do what its packet says, and is not sent for twice
    REALLY.extend(("residual_questions", "question_answer"))
    sent = {"commission": "B9-A02", "participant_id": "lead"}
    for i, role in enumerate(A.Q.SPECIALISTS):
        q = {"key": f"{i + 1:016x}", "asks": role, "kind": "build_failed", "what": "It stopped compiling.", "declarations": ["T.main"], "count": 1, "modules": ["T"], "evidence": {}}
        key, = A.Q.raise_({"key": f"walk-{role}", "questions": [q]}, role, commission="B9-A02")
        packet = await do(f"the lead reads a question for the {role}", "residual_questions", key=key, **sent)
        told = {t for t in re.findall(r"[a-z]\w*", packet["dispatch"]["tell_it"]) if t in tools}
        ok("settled or not" in packet["dispatch"]["tell_it"] and not re.search(r"(?i)\b(when|once|if)\b[^.;)]*\bis settled", packet["dispatch"]["tell_it"] + A.question_answer.__doc__),
           f"{role}: it is told to answer an unsettled question too", packet["dispatch"]["tell_it"])
        has = G.frontmatter_tools((REPO / f".claude/agents/cascade-{role}.md").read_text())
        ok(told and told <= has, f"{role}: its list has every tool the packet tells it to call", told - has)
        them = {"commission": "B9-A02", "participant_id": (await do(f"the lead issues the {role} for it", "participant_issue", commission="B9-A02", role=role, purpose=key))["participant_id"]}
        for t in told:
            await do(f"{role}: {t}, as told", t, key=key, response="premise disputed", disposition="open", **them)
        q = A.Q._question(key)
        q["sent"][-1]["time"] -= 2 * A.Q.LOST
        ok(q["state"] == "answered" and not A.Q.awaiting(q), f"{role}: answered, nobody is sent again on the same evidence", q)

    # ---------------------------------------------- a blind examination: the lead seals, one banker answers, the lead closes
    one = {"commission": "B9-A01", "participant_id": "lead"}
    blind = (await do("the lead issues a fresh banker", "participant_issue", commission="B9-A01", role="banker"))["participant_id"]
    exam = {"commission": "B9-A01", "participant_id": blind}
    seal = (await do("the lead seals the claim", "bank_seal", commission="B9-A01", sealed_by="lead", claim="Main holds of gauges.", claim_record="T.main", request_id=rid()))["seal_id"]
    draw = rid()
    await do("EXAMINE: the banker draws on the seal", "bank_draw", families=2, seal_id=seal, request_id=draw, questions=["What was read?"], **exam)
    await refused("the claim stays shut until there are answers", "bank_unseal", "answers", seal_id=seal, request_id=draw, **exam)
    await do("it answers", "bank_answers", request_id=draw, answers={"q1": "Five."}, **exam)
    await do("unseals", "bank_unseal", seal_id=seal, request_id=draw, **exam)
    await do("amends", "bank_amend", request_id=draw, correction={"question": "q1", "answer": "Six."}, **exam)
    await do("closes", "bank_close", batch=draw, outcome="completed", **exam)
    await do("and reads its packet again", "retrieve_draw", request_id=draw, **exam)

    # ------------------------------------------------------------- the lead concludes; a critic of another line reviews it
    drawn = {f for d in [await do("the lead reads how it was drawn", "inspect_sampling_provenance", batch_or_request_id=draw, **one)] for e in d.get("events", []) for f in e.get("families", []) if isinstance(f, str)}
    case = next(c for c in cases[::-1] if c["family"] not in drawn)
    await do("the lead opens a case", "bank_open", case_id=case["id"], reason="examination", request_id=rid(), **one)
    app = await do("and concludes of it", "bank_apply", case_id=case["id"], concludes=True, evidence=[draw], request_id=rid(), **one,
                   declarations=[{"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": case["original"].split(".")[0][:120]}]}])
    app = app.get("application") or app.get("id") or app.get("application_id")
    critic = (await do("another line's lead issues a critic", "participant_issue", commission="B9-A02", role="critic"))["participant_id"]
    them = {"commission": "B9-A02", "participant_id": critic}

    async def outside(when):
        r = await do(f"{when}: the critic reads how the draw was made", "inspect_sampling_provenance", batch_or_request_id=draw, **them)
        ok("mechanical record" in r.get("shown", "") and any(e.get("event") == "select" for e in r["events"]), f"{when}: the mechanical record", r)
        await refused(f"{when}: and not the packet", "retrieve_draw", "", request_id=draw, **them)
        await refused(f"{when}: nor its workspace", "file_read", "not a workspace of", workspace=home["B9-A01"], path="A.lean", **them)
        await do(f"{when}: reads the application", "bank_applications", declaration="T.main", **them)
        await do(f"{when}: files its review", "review_declaration", declarations=[dict(ROWS["T.main"]["digests"], name="T.main")], verdict="stands", application=app, request_id=rid(), **them)
    await outside("open")

    # ------------------------------------------------ the lead's session ends while a formalizer and a banker are at work
    form = {"commission": "B9-A01", "participant_id": (await do("a formalizer is issued", "participant_issue", commission="B9-A01", role="formalizer"))["participant_id"]}
    mine, late = next(slots), rid()
    await do("it makes a workspace", "workspace_create", workspace=mine, **form)
    await do("the banker draws again", "bank_draw", families=1, request_id=late, **exam)
    await do("the commission is stopped", "commission_stop", commission="B9-A01")
    await do("the formalizer writes", "file_write", workspace=mine, path="CascadeMemory/Last.lean", content="theorem last : True := trivial\n", **form)
    await do("checks", "lean_check", workspace=mine, files=["CascadeMemory/Last.lean"], **form)
    await do("reads", "file_read", workspace=mine, path="CascadeMemory/Last.lean", **form)
    head = (await do("and publishes", "workspace_publish", workspace=mine, **form)).get("commit") or C.git(mine, "rev-parse", "HEAD").strip()
    await do("and reads what it published", "source_read", source="exp:" + head, path="CascadeMemory/Last.lean", **form)
    await do("and has a declaration of it compiled", "inspect_experimental", workspace=mine, source="exp:" + head, path="CascadeMemory/Last.lean", name="last", **form)
    await do("the banker fetches its packet", "retrieve_draw", request_id=late, **exam)
    await do("answers", "bank_answers", request_id=late, answers={"q1": "Five."}, **exam)
    await do("and closes", "bank_close", batch=late, outcome="completed", **exam)
    await refused("the lead is refused", "file_read", "stopped", workspace=home["B9-A01"], path="CascadeMemory/New.lean", **one)
    await refused("and issues nobody", "participant_issue", "stopped", commission="B9-A01", role="critic")
    await refused("an id nobody was issued is refused", "file_read", "not issued", workspace=mine, path="CascadeMemory/Last.lean", commission="B9-A01", participant_id="critic-99")
    await outside("stopped")
    await do("the commission is closed", "commission_close", commission="B9-A01")
    await refused("closed: the formalizer too", "file_read", "closed", workspace=mine, path="CascadeMemory/Last.lean", **form)
    await outside("closed")
    await refused("its lead does not reopen it", "commission_close", "commissioner", commission="B9-A01", reopen=True, participant_id="lead")
    r = await do("the commissioner does", "commission_close", commission="B9-A01", reopen=True, participant_id="owner")
    ok(r.get("brief", "").startswith("# A question"), "and is given its brief", r)
    await do("and goes on", "file_read", workspace=home["B9-A01"], path="CascadeMemory/New.lean", **one)

    # ------------------------------------------------------------------- ENACT: an Archivist applies what a C lead settled
    lead = {"commission": "C001", "participant_id": "lead"}
    await do("the Phase C lead opens a probe", "release_workspace_create", workspace="cascade-probe", branch="probe/x", probe=True, **lead)
    await do("and checks it", "release_check", workspace="cascade-probe", **lead)
    await refused("a release branch is not its to make", "release_workspace_create", "probe=true", workspace="candidate-x", branch="candidate/x", **lead)
    arch = {"commission": "C001", "participant_id": (await do("the lead issues an archivist", "participant_issue", commission="C001", role="archivist"))["participant_id"]}
    ws = home["C001"]
    for tool, args in (("lab_status", {}), ("workspace_list", {}), ("workspace_status", {"workspace": ws}), ("file_read", {"workspace": ws, "path": "CascadeMemory/New.lean"}),
                       ("inspect_definition", {"name": "T.main"}), ("migrate", {"workspace": ws, "action": "assess"}), ("migrate", {"workspace": ws, "action": "consolidate"}),
                       ("migrate", {"workspace": ws, "action": "consolidate", "apply": True}), ("file_edit", {"workspace": ws, "path": "CascadeMemory/New.lean", "edits": [{"old_text": "theorem n", "new_text": "theorem m"}]}),
                       ("lean_check", {"workspace": ws, "files": ["CascadeMemory/New.lean"]}), ("lake", {"workspace": ws, "args": ["build"]}), ("trace_dependencies", {"name": "T.main", "direction": "used_by"})):
        await do(f"ENACT: {tool}{' ' + str(args.get('action', '')) + (' apply' if args.get('apply') else '') if tool == 'migrate' else ''}", tool, **args, **arch)
    await do("the C lead publishes it", "workspace_publish", workspace=ws, **lead)
    await do("and stops", "commission_stop", commission="C001")


run(main)
