"""What a call may read (gateway present.py): the present foundation and corpus, and its own commission's work. Any tool,
one added later included, since the arguments are judged and not the name.
    python3 CascadeServer/tests/present_gate_test.py
"""
import asyncio
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

T = Path(tempfile.mkdtemp(prefix="present-gate-"))
(T / "VERSIONS.json").write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}, "0.9.0": {"source": "N-r1"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_VERSIONS_JSON=str(T / "VERSIONS.json"), CASCADE_REPO_SNAPSHOT=str(T))
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C, inspect as I, present as PR, research as R, trials as TR  # noqa: E402

for d in ("workspaces", "published"):
    (T / "gw" / d).mkdir(parents=True)

# A development repository: main; a research, an experimental and two commissions' branches; the mirror holds them all.
SRC = T / "src"
SRC.mkdir()


def git(*a):
    return subprocess.check_output(["git", "-C", str(SRC), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], text=True, stderr=subprocess.DEVNULL).strip()


def commit(files, msg):
    for f, text in files.items():
        (SRC / f).parent.mkdir(parents=True, exist_ok=True)
        (SRC / f).write_text(text)
    git("add", "-A"); git("commit", "-qm", msg)
    return git("rev-parse", "HEAD")


git("init", "-qb", "main")
EARLIER = commit({"CascadeMemory/subjects/old.md": "PLANTED account\n", "CascadeMemory/Old.lean": "-- PLANTED\ntheorem o : True := trivial\n", "ci/tree.json": "{}\n"}, "zero")
git("checkout", "-qb", "lab/b9-a01-old")
OLD_OWN = commit({"COMMISSIONS/B9-A01/Old.lean": "-- PLANTED\ntheorem p : True := trivial\n"}, "old own")
git("checkout", "-q", "main"); git("rm", "-rq", "CascadeMemory")
NAMED = commit({"ci/tree.json": '{"served": true}\n', "CascadeMemory/A.lean": "theorem a : True := trivial\n", "COMMISSIONS/B9-A09/X.lean": "theorem x : True := trivial\n"}, "one")
UNNAMED = commit({"CascadeMemory/A.lean": "theorem a2 : True := trivial\n"}, "two")
BR = {}
for branch, f in (("research/old", "R"), ("experimental/try", "E"), ("lab/b9-a02", "Theirs"), ("lab/b9-a01", "Own")):
    git("checkout", "-qb", branch, "main")
    if f == "Own":
        BR["first"] = commit({"COMMISSIONS/B9-A01/First.lean": "theorem f : True := trivial\n"}, "first")
    BR[branch] = commit({f"COMMISSIONS/B9-A01/{f}.lean": f"theorem {f} : True := trivial\n", f"CascadeMemory/{f}.lean": "theorem n : True := trivial\n"}, f)
OWN, OTHER, RESEARCH, EXPERIMENTAL = BR["lab/b9-a01"], BR["lab/b9-a02"], BR["research/old"], BR["experimental/try"]
(T / "shared/mirror").mkdir(parents=True)
subprocess.run(["git", "clone", "-q", "--bare", str(SRC), str(C.MIRROR)], check=True)

for ws, m in {"mine": {"commission": "B9-A01"}, "theirs": {"commission": "B9-A02"}, "stopped": {"commission": "B9-A03"}, "closed": {"commission": "B9-A04"},
              "damaged": {"commission": "B9-A01", "unreadable": "GatewayError"}, "nobody": {"key_sha256": hashlib.sha256(b"the-key").hexdigest()},
              "keyless": {}, "page": {"base": "atlas"}, "probe": {"system": True}}.items():
    (T / "gw/workspaces" / f"{ws}.json").write_text(json.dumps({"ws": ws, **m}))
(T / "gw/published" / f"{OWN}.json").write_text(json.dumps({"commission": "B9-A01"}))
(T / "gw/published" / f"{OLD_OWN}.json").write_text(json.dumps({"commission": "B9-A01"}))
(T / "gw/published" / f"{OTHER}.json").write_text(json.dumps({"commission": "B9-A02"}))


GIVEN = [NAMED, RESEARCH, EXPERIMENTAL, EARLIER]
STOPPED = {"B9-A03": ("2026-12-20T12:00:00Z", {"critic-1": "2026-12-20T09:00:00Z", "critic-3": "2026-12-01T09:00:00Z", "critic-4": "2026-12-01T09:00:00Z"})}
(T / "state/usage").mkdir(parents=True)
(T / "state/usage/2026-12-20.jsonl").write_text(json.dumps({"at": "2026-12-20T11:00:00Z", "commission": "B9-A03", "participant": "critic-3", "outcome": "ok"}) + "\n")
(T / "state/usage/2026-12-21.jsonl").write_text("".join(json.dumps({"at": "2026-12-21T11:00:00Z", "commission": "B9-A03", "participant": p, "outcome": o}) + "\n"
                                                        for p, o in (("critic-4", "ok"), ("critic-3", "error"))))
ISSUED = {"B9-A01": {"lead", "critic-1"}, "B9-A02": {"lead"}, "B9-A03": {"lead", "critic-1", "critic-3", "critic-4"}, "B9-A04": {"lead", "critic-1"}}
STATES = {"B9-A03": "stopped", "B9-A04": "closed"}


async def request(method, path, body=None, sock=None, timeout=0):
    if DOWN:
        raise R.Unavailable("the commission registry is not running")
    cid = body["commission"]
    if path == "/commission/check":
        if body["participant_id"] not in ISSUED.get(cid, ()):
            return 400, {"error": f"participant_id: {body['participant_id']} was not issued in commission {cid}"}
        if STATES.get(cid) == "stopped" and body["participant_id"] == "lead" or STATES.get(cid) == "closed":
            return 400, {"error": f"commission {cid} is {STATES[cid]}"}
        at, issued = STOPPED.get(cid, (None, {}))
        return 200, {"commission": cid, "participant_id": body["participant_id"], "state": STATES.get(cid, "open"), "revisions": GIVEN if cid in ("B9-A01", "B9-A03") else [],
                     "stopped_at": at, "issued_at": issued.get(body["participant_id"])}
    raise AssertionError(path)


async def sock(cid):
    return None


R._request, R.commission_sock, R._registry, TR.store_of = request, sock, lambda: {}, lambda x: None
I._source_for, I.sources_registry = lambda *a: "N-r2", lambda: ({"N-r2": {}, "N-r1": {}}, {})
C.ordinary_build_name, C.foundation_identity = lambda: "b1", lambda n: {"build_id": "id1"}
INV, ENG = C.Principal("t", "oauth:Claude", ["lean", "inspect", "source", "experiment"]), C.Principal("e", "eng", ["ops", "lean", "source", "inspect"])
passed = failed = 0
DOWN = False
LAST = ""


def reads(want, what_, tool, who=INV, **args):
    global passed, failed, LAST
    if args.get("commission") and "participant_id" not in args:
        args["participant_id"] = "lead"
    try:
        asyncio.run(PR.gate(tool, args, who)); got, LAST = True, ""
    except C.GatewayError as e:
        got, LAST = False, str(e)
    passed, failed = passed + (got is want), failed + (got is not want)
    print(("PASS " if got is want else "FAIL ") + what_)


for tool in ("file_read", "workspace_status", "a_tool_added_later"):
    reads(True, f"{tool}: its own workspace", tool, workspace="mine", commission="B9-A01")
    reads(False, f"{tool}: another commission's", tool, workspace="theirs", commission="B9-A01")
    reads(False, f"{tool}: a commission's, without naming it", tool, workspace="mine")
    reads(False, f"{tool}: the server's own", tool, workspace="theirs", commission="")
for k in ({}, {"commission": "B9-A01"}):
    reads(True, "a workspace of no commission, by the name and key its maker was given", "file_read", workspace="nobody:the-key", **k)
    for tool, args in (("file_read", {"workspace": "nobody"}), ("file_read", {"workspace": "nobody:"}), ("file_write", {"workspace": "nobody:another"}), ("a_tool_added_later", {"workspace": "nobody"}),
                       ("search_theorems", {"population": "workspace:nobody"}), ("search_theorems", {"population": "workspace:nobody:another"}), ("workspace_retire", {"workspace": "nobody"}),
                       ("file_read", {"workspace": "keyless"}), ("file_read", {"workspace": "keyless:"}), ("file_read", {"workspace": "page"})):
        reads(False, f"{tool}: {next(iter(args.values()))} is not opened without its key", tool, **args, **k)
seen = {"workspace": "nobody:the-key", "population": "workspace:nobody:the-key"}
asyncio.run(PR.gate("search_theorems", seen, INV))
passed, failed = passed + (seen == {"workspace": "nobody", "population": "workspace:nobody"}), failed + (seen != {"workspace": "nobody", "population": "workspace:nobody"})
print("the tool and the record see the name alone", seen)
reads(True, "engineering reads any workspace", "file_read", ENG, workspace="theirs")
for part, want, what in ((None, False, "no participant id"), ("critic-1", True, "its specialist's id"), ("critic-2", False, "an id nobody was issued")):
    for tool, args in (("file_read", {"workspace": "mine"}), ("source_read", {"path": "A.lean", "source": "exp:" + OWN}), ("retrieve_draw", {"request_id": "d1"}),
                       ("search_theorems", {"query": "x", "population": "workspace:mine"}), ("workspace_list", {}), ("lab_usage", {}),
                       ("workspace_create", {"workspace": "new"}), ("inspect_sampling_provenance", {"batch_or_request_id": "d1"})):
        reads(want, f"{tool}, of its commission, with {what}", tool, commission="B9-A01", participant_id=part, **args)
        if not want and "critic-1" in LAST:
            failed += 1; print("FAIL the refusal names an issued participant", LAST)
for tool, args in (("file_read", {"workspace": "stopped"}), ("retrieve_draw", {"request_id": "d1"}), ("search_theorems", {"population": "workspace:stopped"}),
                   ("workspace_list", {}), ("a_tool_added_later", {"workspace": "stopped"})):
    shut = {k: v.replace("stopped", "closed") for k, v in args.items()}
    reads(False, f"{tool}: a stopped commission's lead reads no more of it", tool, commission="B9-A03", participant_id="lead", **args)
    reads(True, f"{tool}: its specialists finish", tool, commission="B9-A03", participant_id="critic-1", **args)
    reads(True, f"{tool}: one issued long before, who called on the day it stopped", tool, commission="B9-A03", participant_id="critic-3", **args)
    reads(False, f"{tool}: not one who was not at work when it stopped, though the id has been tried since", tool, commission="B9-A03", participant_id="critic-4", **args)
    reads(False, f"{tool}: not one it did not issue", tool, commission="B9-A03", participant_id="critic-2", **args)
    reads(False, f"{tool}: a closed one's nobody", tool, commission="B9-A04", participant_id="critic-1", **shut)
    reads(True, f"{tool}: engineering reads it", tool, ENG, commission="B9-A03", **args)
reads(True, "source: a stopped commission's specialist still reads the revision it was given", "source_read", commission="B9-A03", participant_id="critic-1", source=f"exp:{NAMED}")
reads(False, "a workspace whose store could not be read is not served", "file_read", workspace="damaged", commission="B9-A01")
reads(True, "it can be retired", "workspace_retire", workspace="damaged", commission="B9-A01")
reads(True, "and engineering reaches it", "file_read", ENG, workspace="damaged")
DOWN = True
reads(False, "with the registry down a commission's workspace is refused", "file_read", workspace="mine", commission="B9-A01")
reads(True, "and the corpus is still read", "search_theorems", query="x", commission="B9-A01")
DOWN = False
for value, want, what in ((OWN, True, "one its workspaces published"), (BR["first"], True, "an earlier one of its own branch"), (NAMED, True, "one of main it was given"),
                          (EARLIER, False, "one of main it was given, whose tree is not a served one"), (OLD_OWN, False, "one it published on such a tree"),
                          (OTHER, False, "another commission's"), (UNNAMED, False, "one of main nobody gave it"),
                          (RESEARCH, False, "a research branch, though given"), (EXPERIMENTAL, False, "an experimental branch, though given")):
    reads(want, f"base: {what}", "workspace_create", workspace="new", base=value, commission="B9-A01")
    reads(want, f"source: {what}", "source_read", path="A.lean", source="exp:" + value, commission="B9-A01")
    reads(want, f"population: {what}", "search_theorems", query="x", population="revision:" + value, commission="B9-A01")
    reads(want, f"a later tool's source: {what}", "a_tool_added_later", source="exp:" + value, commission="B9-A01")
reads(False, "its own revision, without the commission", "source_read", path="A.lean", source="exp:" + OWN)
reads(False, "population: another commission's workspace", "search_theorems", query="x", population="workspace:theirs", commission="B9-A01")
reads(True, "population: its own", "search_theorems", query="x", population="workspace:mine", commission="B9-A01")
reads(False, "a historical archive", "source_read", path="x", source="archive:sha256:" + "0" * 64)
reads(False, "an earlier release", "source_read", path="x", release="0.9.0")
reads(False, "an earlier foundation, by its source", "source_read", path="x", source="N-r1")
reads(False, "an earlier build", "inspect_definition", name="x", build="b0")
reads(True, "the adopted foundation", "source_read", path="x", source="N-r2", release="1.0.0")
reads(False, "comparing releases", "compare_versions", module_or_path="x")
reads(True, "engineering compares releases", "compare_versions", ENG, module_or_path="x")
reads(True, "engineering reruns a declaration at its receipt's commit", "inspect_experimental", ENG, workspace="mine", source="exp:" + OTHER, path="A.lean", name="x")
reads(False, "and is not given the old files", "source_read", ENG, path="A.lean", source="exp:" + OTHER)
reads(False, "nor the old list", "source_list", ENG, source="archive:sha256:" + "0" * 64)


# ---- what of a bound revision is read
def text(rel, value, who=INV):
    C.ENGINEERING.set(C.engineering(who))
    try:
        return bool(I.experimental_source_read(rel, "exp:" + value)["text"])
    except C.NotFound:
        return False


for rel, value, want in (("CascadeMemory/A.lean", NAMED, True), ("COMMISSIONS/B9-A09/X.lean", NAMED, False), ("CascadeMemory/A.lean", OWN, True),
                         ("COMMISSIONS/B9-A01/Own.lean", OWN, True), ("COMMISSIONS/B9-A01/First.lean", OWN, True), ("COMMISSIONS/B9-A09/X.lean", OWN, False)):
    got = text(rel, value)
    passed, failed = passed + (got is want), failed + (got is not want)
    print("PASS" if got is want else "FAIL", rel, "of", "main" if value == NAMED else "its own branch", "is read" if want else "is not read")
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
