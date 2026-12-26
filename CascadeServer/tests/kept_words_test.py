"""What each tool leaves in the stores of what it is told.

    python3 CascadeServer/tests/kept_words_test.py      (needs the gateway's requirements and PyYAML)

Every tool is called with arguments it accepts, over a synthetic bank, Library, commission store, lessons service and
repositories; then again with a sentence of its own in each argument, and in each text inside one. Afterwards the stores
are searched, Git's objects included. A sentence may be there only if config/surface.json says that the argument is kept
(`keeps`), and an argument that it says is kept has to be found. A tool that writes nothing leaves no file made or changed
but the record of the call.
A tool whose accepted call is not here fails the test. The few reading tools that a synthetic laboratory cannot answer are
in UNANSWERED: for those, what is shown is that a refused call leaves nothing.
"""
import asyncio
import copy
import hashlib
import json
import os
import re
import sqlite3
import subprocess
import sys
import time
from pathlib import Path

from synthetic_lab import A, AX, C, F, N, REPO, ROWS, call, offered, ok, operator, origin, root, run, services
from cascade_gateway import atlas as AT, edition as ED, leads as LE, lessons as LS, ops as OP, release as RL

SURFACE = json.loads((REPO / "CascadeServer/config/surface.json").read_text())
CORPUS = "reads an index of compiled Lean, which nothing makes here"
UNANSWERED = {**dict.fromkeys(("compare_unfolded", "development", "fetch", "inspect_definition", "landscape", "trace_dependencies"), CORPUS),
              "inspect_experimental": "elaborates Lean", "library_read": "the Library here holds records and no text",
              "ops_deploy_plan": "reads the server's deploy log and repository (deploy_plan_test.py)",
              "ops_scheduler_status": "runs the Scheduler's own command, which only the server has"}
WIDE = operator(scopes=("ops", "release", "lessons"), owner=True, may=set(AX.KEYS) - {"land:cascade"})
SENTENCE = re.compile(r"zqsaid(\d{5})")
RECORD = root / "srv/state/usage"                    # the record of the call: searched, but written by every tool
HOST = r'''
import json, os, shutil, sys
what, *a = sys.argv[1:]
root = os.environ["CASCADE_ROOT"] + "/workspaces/"
if what.startswith("ws-create"):
    os.makedirs(root + a[0] + "/repo")
elif what == "ws-retire":
    os.rename(root + a[0], root + "retired-" + a[0])
elif what == "run" and a[2] == "beam":
    for line in sys.stdin:
        m = json.loads(line)
        if "id" in m:
            print(json.dumps({"id": m["id"], "result": {"tools": [{"name": "lean_sync"}]}}), flush=True)
elif what.startswith("run"):
    print(json.dumps({"ok": True, "build_ok": True, "modules": []}))
'''


def git(repo, *a):
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True, text=True).stdout.strip()


def rid():
    return f"kept-{next(N):05d}"


async def do(tool, **args):
    done, r = await call(tool, args, rest=tool in A.REST)
    assert done, (tool, args, r)
    r = json.loads(r) if tool in A.REST else json.JSONDecoder().raw_decode(r[r.index("{"):])[0]
    return r.get("result", r)


async def commission(**more):
    """A commission of its own, and its lead."""
    n = next(N)
    cid = f"B{10 + n // 900}-A{100 + n % 900}"
    await do("commission_open", commission=cid, text="# Synthetic", **more)
    return {"commission": cid, "participant_id": "lead"}


async def issued(who, role, purpose=""):
    return {**who, "participant_id": (await do("participant_issue", commission=who["commission"], role=role, purpose=purpose))["participant_id"]}


def places():
    """The laboratory's repositories beside the development one: releases, the Atlas page, and the host's commands."""
    origin()
    src, rel, tools = root / "origin", root / "release", ("CascadeMemory/consolidation/consolidate.py", "CascadeMemory/consolidation/relocate.py")
    (src / "companion").mkdir(); (src / "companion/Pan.lean").write_text("namespace Pan\ntheorem agree (n : Nat) (hn : 0 < n) : n ≠ 0 := by omega\nend Pan\n")
    (src / "CascadeMemory/consolidation").mkdir()
    for x in (*tools, "x.py"):
        (src / x).write_text("pass\n")
    git(src, "add", "-A"); git(src, "commit", "-qm", "two")
    head = git(src, "rev-parse", "HEAD")
    git(C.MIRROR, "fetch", "-q", str(src), "main:main")
    git(src, "checkout", "-q", "--orphan", "atlas"); git(src, "rm", "-rfq", ".")
    (src / AT.PAGE).parent.mkdir(parents=True); (src / AT.PAGE).write_text("<html><p>page</p></html>\n")
    git(src, "add", "-A"); git(src, "commit", "-qm", "page"); git(src, "checkout", "-q", "main")
    rev, lean = "f" * 40, rel / "NATIVE/LEAN"
    lean.mkdir(parents=True); git(rel, "init", "-qb", "main")
    (lean / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
    (lean / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": rev}]}))
    git(rel, "add", "-A"); git(rel, "commit", "-qm", "one"); git(rel, "tag", "v" + C.versions()["cascade"]["active_release"])
    shelf = RL.SHELF / f"lean4.36.0--{rev}"
    shelf.mkdir(parents=True); (shelf / "shelf.json").write_text(json.dumps({"packages": {"mathlib": rev}}))
    RL.RELEASE_REPO_URL = str(rel)
    (root / "host.py").write_text(HOST)
    C.JOB_CMD = [sys.executable, "-I", str(root / "host.py")]
    plain = C.git
    C.git = lambda w, *a, **k: plain(w, *(("-c", "protocol.file.allow=always", *a) if a[0] == "fetch" else a), **k)
    (root / "srv/state/jobs").mkdir()
    (C.DIRECTORY / "local").mkdir(parents=True)
    (C.DIRECTORY / "local/declarations.jsonl").write_text(json.dumps({"name": "Nat.card_le", "package": "mathlib"}) + "\n")
    edition = root / "edition"
    (edition / "leads").mkdir(parents=True); (edition / "leads/leads.json").write_text('{"leads": []}')
    ED.served = lambda: (edition, {"revision": head, "foundation_build": "local"})
    type(F.load()[0]).rows = ROWS
    # the operations command and the lessons service, both as their own tests run them
    os.environ.update(CASCADE_OPS_TEST="1", CASCADE_OPS_DIR=str(root / "ops"), CASCADE_OPS_SRC=str(root / "ops-src"), CASCADE_OPS_DRILL_JSON=str(root / "drill.json"),
                      CASCADE_OPS_NATIVE_OUT=str(root / "native"), CASCADE_LESSONS_STATE=str(root / "lessons"), CASCADE_LESSONS_SOCKET=str(root / "lessons.sock"))
    OP.OPS_CMD = [sys.executable, "-I", str(REPO / "CascadeServer/sbin/cascade-ops")]
    (root / "ops-src/CascadeServer/deploy").mkdir(parents=True)
    (root / "tidy").write_text("#!/bin/sh\necho '{\"ok\": true}'\n"); (root / "tidy").chmod(0o755)
    os.environ["CASCADE_OPS_TIDY"] = str(root / "tidy")
    for x in (root / "admin", root / "ops-src/CascadeServer/deploy/apply.sh"):
        x.write_text("#!/bin/sh\necho fine\n"); x.chmod(0o755)
    os.environ["CASCADE_OPS_ADMIN"] = str(root / "admin")
    LS.SOCK = str(root / "lessons.sock")
    services.append(subprocess.Popen([sys.executable, "-I", "-B", str(REPO / "CascadeServer/lessons/cascade_lessons_service.py")], stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT))
    for _ in range(100):
        if (root / "lessons.sock").exists():
            break
        time.sleep(0.1)
    sqlite3.connect(root / "lessons/lessons.db").execute("PRAGMA wal_checkpoint(TRUNCATE)")      # so that reading it moves nothing
    return head


async def accepted(head):
    """{tool: the calls it accepts}, each a function that readies a new one."""
    cases = json.loads(next(p for p in (root / "bank/wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    me, other = await commission(revisions=[head]), await commission()
    ws, own = {**me, "workspace": "cascade-research"}, "COMMISSIONS/" + me["commission"] + "/Own.lean"
    await do("workspace_create", **ws)
    await do("file_write", **ws, path=own, content="theorem own : True := trivial\n")
    critic, architect = await issued(me, "critic"), await issued(me, "architect")
    drawn = await do("bank_draw", **me, families=1, request_id=rid())
    await do("bank_close", **me, batch=drawn["request_id_to_retry_with"], outcome="completed")
    case = next(c for c in cases if c["family"] not in drawn["provenance"]["families"])
    await do("bank_open", **me, case_id=case["id"], reason="examination", request_id=rid())
    words, dg = case["original"].split(".")[0][:100], dict(ROWS["T.main"]["digests"], name="T.main")
    numbers, open_draws = iter(range(10 ** 6)), []

    def plain(who=None, fixed=None, **args):
        async def make():
            return {**(me if who is None else who), **copy.deepcopy(args), **({k: rid() for k in ("request_id",)} if fixed is None else {})}
        return make

    def bare(**args):
        return plain({}, True, **args)

    def inside(**args):
        return plain(ws, True, **args)

    def record(typ, rec, who=me):
        return plain(who, record_type=typ, record=rec)

    async def shut():
        """The draws made so far give their families back: the synthetic bank is small."""
        while open_draws:
            await call("bank_close", {**open_draws.pop(), "outcome": "withdrawn"})

    async def examined(answered, unsealed=False):
        await shut()
        who = await commission()
        seal = (await do("bank_seal", commission=who["commission"], sealed_by="lead", claim="c", request_id=rid()))["seal_id"]
        who, draw = await issued(who, "banker"), rid()          # whoever sealed it does not answer
        await do("bank_draw", **who, families=1, request_id=draw, seal_id=seal)
        open_draws.append({**who, "batch": draw})
        if answered:
            await do("bank_answers", **who, request_id=draw, answers={"q1": "a"})
        if unsealed:
            await do("bank_unseal", **who, seal_id=seal, request_id=draw)
        return who, seal, draw

    async def answers():
        who, _, draw = await examined(False)
        return {**who, "request_id": draw, "answers": {"q1": "a"}}

    async def unseal():
        who, seal, draw = await examined(True)
        return {**who, "request_id": draw, "seal_id": seal}

    async def amend():
        who, _, draw = await examined(True, True)
        return {**who, "request_id": draw, "correction": {"question": "q1", "answer": "b"}}

    async def close():
        who, _, draw = await examined(True, True)
        return {**who, "batch": draw, "outcome": "completed"}

    async def draw():
        await shut()
        who, batch = await commission(), rid()
        open_draws.append({**who, "batch": batch})
        return {**who, "families": 1, "request_id": batch, "claim": "c", "questions": ["What was read?"]}

    async def book(action=None):
        name = f"book-{next(numbers)}"
        define = {**me, "action": "define", "casebook": name, "title": "Gauges", "description": "Readings of gauges.", "sketches": ["A gauge reads five."], "request_id": rid()}
        if action is None:
            return define
        await do("bank_casebook", **define)
        assign = {**me, "action": "assign", "casebook": name, "members": [{"family": case["family"]}], "request_id": rid()}
        if action == "assign":
            return assign
        await do("bank_casebook", **assign)
        return {**me, "action": "unassign", "casebook": name, "families": [case["family"]], "reason": "mistake", "request_id": rid()}

    new_case = {"original": "A meter reads five. What does that settle?", "domains": ["metrology"], "source_ref": "none (constructed)"}

    async def retire_case():
        made = await do("bank_add", **me, case=new_case, request_id=rid())
        return {**me, "case_id": made.get("id") or made.get("case_id"), "reason": "mistake", "request_id": rid()}

    async def survey():
        return {**me, "action": "start", "survey": f"survey-{next(numbers)}"}

    async def opening():
        n = next(N)
        return {"commission": f"B{10 + n // 900}-A{100 + n % 900}", "text": "# Q", "title": "Q", "request_id": rid()}

    async def brief():
        return {"commission": (await commission())["commission"], "participant_id": "owner", "text": "# Q", "request_id": rid()}

    async def ending():
        return {"commission": (await commission())["commission"], "request_id": rid()}

    async def mistaken():
        cid = (await commission())["commission"]
        await do("commission_stop", commission=cid)
        return {"commission": cid, "digest": (await do("ops_commission_delete", commission=cid))["digest"]}

    async def reopening():
        cid = (await commission())["commission"]
        await do("commission_stop", commission=cid)
        (root / "commissions/repo/commissions" / cid / "COMMISSION.md").unlink()           # as one stopped before briefs were held
        return {"commission": cid, "participant_id": "owner", "reopen": True, "text": "# Q", "request_id": rid()}

    async def asking():
        AX.forget(WIDE.connection); operator(WIDE.name, may=set(AX.KEYS) - {"land:cascade"})       # nothing of its own waits
        return {"capabilities": ["land"], "resources": ["cascade"], "hours": 1, "reason": "to land it"}

    async def reading():
        who = await issued(me, "critic")
        return {**me, "declaration": "T.main", "reader": who["participant_id"], "claim": "Main holds.", "claim_source": "T.other", "request_id": rid()}

    async def account():
        who = await issued(me, "critic")
        await do("first_reading", **who, declaration="T.main")
        return {**who, "declaration": "T.main", "account": "It says so.", "request_id": rid()}

    async def question():
        q = {"key": f"{next(numbers) + 1:016x}", "asks": "critic" if "critic" in A.Q.SPECIALISTS else A.Q.SPECIALISTS[0], "kind": "build_failed", "what": "It stopped compiling.",
             "declarations": ["T.main"], "count": 1, "modules": ["T"], "evidence": {}}
        key, = A.Q.raise_({"key": "kept-" + q["key"], "questions": [q]}, q["key"], commission=other["commission"])
        return {**await issued(other, q["asks"], key), "key": key, "response": "premise disputed", "disposition": "open"}

    async def page():
        who = await commission()
        name = f"atlas-x{next(numbers)}"
        await do("workspace_create", **who, workspace=name, base="atlas")
        await do("file_write", **who, workspace=name, path=AT.PAGE, content=f"<html><p>{name}</p></html>\n")
        return {**who, "workspace": name}

    async def candidate():
        return {**me, "workspace": f"candidate-{next(numbers)}", "branch": f"candidate/x{next(numbers)}"}

    async def probe():
        if C.ws_meta_path("cascade-probe").exists():
            await do("workspace_retire", **me, workspace="cascade-probe")
            for x in ("workspaces/cascade-probe.json", "git/cascade-probe"):
                subprocess.run(["rm", "-rf", str(C.STATE / x)], check=True)
            for x in C.WS_ROOT.glob("retired-cascade-probe"):
                subprocess.run(["rm", "-rf", str(x)], check=True)
        return {**me, "workspace": "cascade-probe", "branch": f"probe/x{next(numbers)}", "probe": True}

    C.RESEARCH_SLOT, slot = None, C.RESEARCH_SLOT           # candidates by name: the shared slots are for the live server
    checked = await candidate()
    await do("release_workspace_create", **checked)
    C.RESEARCH_SLOT = slot

    async def release():
        (C.WS_ROOT / checked["workspace"] / "repo/NOTE").write_text(str(next(numbers)))
        return {**me, "workspace": checked["workspace"], "message": "m"}

    src = {"kind": "notes", "title": "Lecture notes", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"}, "year": 2000, "venue": "V", "traditions": ["t"],
           "access": {"provenance": "p", "license": "CC-BY", "license_source": "l", "verified_on": "2026-12-01"}}
    records = [record("source", src)]
    await do("library_register", **await records[0]())
    commit = "e53e24c"
    return {
        "atlas_accept": [page], "job_cancel": [bare(job="j")], "lesson_invite": [bare(action="create", label="Ken")],
        "existing": [plain(fixed=True, name="T.main"), inside(files=[own])], "lean_snippet": [inside(code="#check own")], "evaluate_expression": [inside(expression="1")],
        "bank_add": [plain(case=new_case, developed_for=["T.main"])], "bank_amend": [amend], "bank_answers": [answers], "bank_close": [close], "bank_draw": [draw], "bank_unseal": [unseal],
        "bank_applications": [plain(fixed=True, declaration="T.main")], "bank_casebook": [book, lambda: book("assign"), lambda: book("unassign")],
        "bank_apply": [plain(case_id=case["id"], outstanding=["calibrated g"], declarations=[{"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": words}]}])],
        "bank_find": [plain(topic="gauge")], "bank_flag": [plain(case_id=case["id"], problem="wording", field="original", reference=head)],
        "bank_note": [plain(case_id=case["id"], use="application", reference=head)], "bank_open": [plain(case_id=case["id"], reason="examination")], "bank_retire": [retire_case],
        "bank_seal": [plain({"commission": me["commission"], "sealed_by": "lead"}, claim="c")], "bank_survey": [survey],
        "beam": [inside(tool="lean_sync", arguments={"path": "A.lean"})], "experiment_with_histories": [inside(args=["x"])], "lab": [inside(args=["capabilities"])], "lake": [inside(args=["build", "X"])],
        "lean_check": [inside(files=[own], poll=False)], "lean_verify": [inside(files=[own])], "python_script": [inside(script="x.py", args=["x"])],
        "migrate": [inside(action="consolidate", targets=["T.main"], label="l", apply=True), inside(action="rename", names={"T.main": "T.now"}, apply=True)],
        "commission_open": [opening], "commission_amend": [brief], "commission_stop": [ending], "commission_close": [ending, reopening],
        "participant_issue": [plain({"commission": me["commission"]}, role="architect", purpose="", issuer_participant="lead", scope=["T.main"]), plain({"commission": me["commission"]}, role="critic", purpose="")],
        "question_answer": [question], "opening_leads": [plain(architect, True)], "first_reading": [reading, account],
        "review_declaration": [plain(declarations=[dg], verdict="narrowed", scope=["readOnce g"], claim_source="T.other", grounds=[{"kind": "declaration", "name": "T.other"}])],
        "file_write": [inside(path=own, content="theorem own : True := trivial\n")], "file_edit": [inside(path=own, edits=[{"old_text": "theorem own", "new_text": "theorem own"}])],
        "library_register": records, 
        "workspace_create": [plain(ws, True)], "workspace_publish": [plain(ws, True)], "workspace_sync": [plain(ws, True)], "workspace_retire": [page],
        "release_workspace_create": [probe], "release_check": [plain(fixed=True, workspace=checked["workspace"])], "release_publish": [release],
        "ops_commission_delete": [mistaken],
        "ops_land": [bare(repository="scheduler", source="a" * 40, expected_main="b" * 40, message="Ken")], "ops_setup": [bare()], "ops_github": [bare(repository="cascade", setting="actions-off")],
        "ops_backup_drill": [bare()], "ops_access": [bare(give_up=["github"])], "ops_access_request": [asking],
        "ops_deploy": [bare(commit=commit, steps=["60"])], "ops_e2e": [bare(steps=["auth"])], "ops_native_check": [bare(build="1.0.1+lean4.36.0")], "ops_release": [bare(what="kernels", of="v1.0.1")],
        "ops_scheduler_deploy": [bare(commit="a" * 40)],
        "ops_branches": [bare(repository="cascade", branches=["b"])], "ops_disk": [bare()], "ops_recover": [bare(repository="cascade")],
        "ops_branches_delete": [bare(plan="branches-cascade-20260101T000000Z-0011aabb")], "ops_disk_cleanup": [bare(plan="disk-20260101T000000Z-0011aabb")], "ops_restart": [bare(unit="cascade-bank")],
    }, {"workspace": ws["workspace"], "path": own, "query": "gauge", "source": "SRC-0001", "request_id": drawn["request_id_to_retry_with"], "batch_or_request_id": drawn["request_id_to_retry_with"],
        "name": "T.main", "a": "T.main", "b": "T.other", "id": "decl:T.main", "module_or_path": "T", "code": "#check own", "expression": "1", "line": 1, "column": 1, **me}


def texts(v, at=()):
    """Where a text stands inside an argument, and one place more in each object: a key it does not have."""
    if isinstance(v, dict):
        for k, x in v.items():
            yield from texts(x, (*at, k))
        yield (*at, "remark")
    elif isinstance(v, list):
        for i, x in enumerate(v):
            yield from texts(x, (*at, i))
    elif at:
        yield at


def put(v, at, x):
    v = y = copy.deepcopy(v)
    for k in at[:-1]:
        y = y[k]
    y[at[-1]] = x
    return v


SAID, KEPT, READ = [], {}, {}                       # (tool, argument) of each sentence; those found -> a file with one


def sentence(tool, argument):
    SAID.append((tool, argument))
    return f"zqsaid{len(SAID) - 1:05d} we first tried this"


def found(text, where):
    for n in SENTENCE.findall(text):
        KEPT.setdefault(SAID[int(n)], where)


def changed():
    """The files made or changed since this was last asked, their sentences noted."""
    now = {}
    for d, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if x != "objects"]                 # Git's own are read at the end
        for f in (Path(d) / n for n in names):
            if f.is_file() and f.stat().st_size and f.suffix != ".db-shm":      # an index SQLite makes when a database is read
                at = (f.stat().st_mtime_ns, f.stat().st_size, f.stat().st_ino)
                now[f] = READ[f] if READ.get(f, (0,))[0] == at else (at, hashlib.sha256(f.read_bytes()).digest())
    new = [f for f, x in now.items() if READ.get(f, (0, 0))[1] != x[1]]
    READ.clear(); READ.update(now)
    for f in new:
        found(f.read_text(errors="replace"), str(f.relative_to(root)))
    return sorted(str(f.relative_to(root)) for f in new if RECORD not in f.parents)


async def main():
    head = places()
    names = {t.name: t.input_schema for t in await offered()}
    writes = {n for n in names if SURFACE["tools"][n]["writes"] != "nothing"}
    calls, value = await accepted(head)
    ok(set(calls) == writes, "each tool that writes has an accepted call here, and no other", set(calls) ^ writes)
    asks = {"find_related_mathlib_results": {"query": "gauge"}, "source_read": {"path": "CascadeMemory/A.lean", "source": "exp:" + head},
            "source_list": {"path": "CascadeMemory", "source": "exp:" + head}}
    kinds = {"string": "gauge", "integer": 1, "number": 1, "boolean": False, "array": ["gauge"], "object": {}}

    def reading(tool):
        async def make():
            return {p: value.get(p, kinds.get(names[tool]["properties"][p].get("type"), "gauge")) for p in names[tool]["properties"]
                    if p in names[tool].get("required", ()) or p in ("commission", "participant_id")} | asks.get(tool, {})
        return make
    refused, made = {}, {}
    for tool in sorted(names):
        token = A.PRINCIPAL.set(WIDE if tool == "compare_versions" or A.tool_scope(tool) != "any" and not C.has(A.me(), A.tool_scope(tool)) else A.me())
        for fresh in calls.get(tool) or [reading(tool)]:
            args = await fresh()
            changed()
            done, r = await call(tool, args)
            if not done:
                refused.setdefault(tool, r[:300])
            for p in names[tool]["properties"]:
                given = args.get(p)
                for at in [None, "list", "object", *texts(given, ())]:
                    said = sentence(tool, p)
                    v = said if at is None else [said] if at == "list" else {"kind": said, "name": said, said: said} if at == "object" else put(given, at, said)
                    now = await fresh()
                    if tool not in writes:
                        changed()
                    await call(tool, {**now, p: v})
                    if (new := changed()) and tool not in writes:
                        made.setdefault(tool, new)
        A.PRINCIPAL.reset(token)
    for store in {p.parent for p in root.rglob("HEAD") if (p.parent / "objects").is_dir()}:
        found(subprocess.run(["git", f"--git-dir={store}", "cat-file", "--batch-all-objects", "--batch"], check=True, capture_output=True).stdout.decode(errors="replace"), str(store.relative_to(root)))
    ok(set(refused) == set(UNANSWERED), f"of {len(names)} tools, each answers but the {len(UNANSWERED)} listed", {t: refused.get(t, "answers") for t in set(refused) ^ set(UNANSWERED)})
    declared = {(t, p) for t in names for p in SURFACE["tools"][t].get("keeps", ())}
    ok(not (more := set(KEPT) - declared), f"of {len(SAID)} sentences, only those in an argument the register says is kept are in a store", {f"{t}: {p}": KEPT[t, p] for t, p in more})
    ok(not (none := declared - set(KEPT)), "and each argument it says is kept is", none)
    ok(not made, "a tool that writes nothing makes or changes no file", made)


run(main)
