"""CE-17 Loogle pattern search: availability states and labels, answer parsing, the real job path (admission, stdin,
timeout, cancellation) against a fake Loogle executable, the sandbox profile's argv, and that the query is never
logged. Runs without a server."""
import asyncio
import importlib.machinery
import importlib.util
import json
import os
import sys
import tempfile
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
T = Path(tempfile.mkdtemp(prefix="loogle-test-"))
os.environ["CASCADE_ROOT"] = str(T / "root")
os.environ["CASCADE_GW_STATE"] = str(T / "state")
sys.path.insert(0, str(HERE.parent / "gateway"))
from cascade_gateway import checks, core as C, inspect as I, usage as U  # noqa: E402

fails = 0


def check(cond, label, detail=None):
    global fails
    print(("PASS " if cond else "FAIL ") + label + ("" if cond or detail is None else f"  [{detail}]"))
    fails += 0 if cond else 1


COMMIT = "9f11169aaebf1ed1e7dcc4077f2aafe0fcf66fd0"
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
SEL = "leanprover/lean4:v4.36.0"
KEY = f"lean4.36.0--{REV}"
IKEY = f"{KEY}--loogle-{COMMIT[:12]}"
IDENT = {"build_id": "1.0.1+lean4.36.0-x", "toolchain": {"elan": SEL}, "packages": {"mathlib": REV}, "release": "1.0.1"}

# ------------------------------------------------------------------ a scratch server: config, staged binary, index
snap = T / "snap"
(snap / "CascadeServer/config").mkdir(parents=True)
cfg = json.loads((REPO / "CascadeServer/config/loogle.json").read_text())
check(cfg["commit"] == COMMIT and cfg["index_build_for"] in (None, KEY)
      and (cfg["pattern_search"] is False or cfg["index_build_for"] == KEY),
      "the committed config is pinned to the tested commit, requests the index only for the tested shelf (L1), and "
      "enables pattern search only together with that request (L2)")
I.C.REPO_SNAPSHOT = snap
I.LOOGLE_DIR = T / "root/shared/loogle"
I.LOOGLE_SHELVES = T / "root/shared/mathlib"      # isolated fixtures: never the server's shelves or index


def write_cfg(**kw):
    (snap / "CascadeServer/config/loogle.json").write_text(json.dumps({**cfg, **kw}))


FAKE = T / "fake-loogle"
FAKE.write_text(textwrap.dedent(f"""\
    #!{sys.executable}
    # A stand-in for `loogle --json --interactive`: canned answers keyed by the query on stdin.
    import json, sys, time
    print("Loogle is ready.", flush=True)
    q = sys.stdin.readline().strip()
    if q == "SLEEP":
        time.sleep(30)
    if q == "GARBAGE":
        print("{{not json"); sys.exit(0)
    if q == "CRASH":
        sys.exit(3)
    if q.startswith("Nat.nope"):
        print(json.dumps({{"error": "unknown identifier 'Nat.nope'", "heartbeats": 0, "suggestions": ["Nat.not"]}})); sys.exit(0)
    if q == "(?a * ?b = ?b + ?a + 7777)":
        print(json.dumps({{"count": 0, "header": "Found 201 declarations mentioning HMul.hMul ...\\nOf these, 0 match", "heartbeats": 1213, "hits": []}})); sys.exit(0)
    hits = [{{"name": f"Nat.add_comm{{i}}", "module": "Init.Data.Nat.Basic", "type": " (n m : Nat) : n + m = m + n", "doc": "Commutativity.\\nMore."}} for i in range(5)]
    print(json.dumps({{"count": 22, "header": "Found 3089 declarations ...", "heartbeats": 13707, "hits": hits}}))
"""))
FAKE.chmod(0o755)


DEP = "13265426189213958446"


def stage(binary=True, probe_ok=True, commit=COMMIT, toolchain=SEL, index=True, index_key=KEY, index_file=True,
          dep_hash=DEP, trace_hash=DEP):
    """A scratch Loogle tree: staged binary, index record and file, and the shelf's Mathlib trace. dep_hash is what
    the index record says it was built for (None: the record has no hash); trace_hash what the shelf's trace says
    now (None: no trace)."""
    trace = I.LOOGLE_SHELVES / KEY / "packages/mathlib/.lake/build/lib/lean/Mathlib.trace"
    if trace_hash is None:
        trace.unlink(missing_ok=True)
    else:
        trace.parent.mkdir(parents=True, exist_ok=True)
        trace.write_text(json.dumps({"depHash": trace_hash, "log": []}))
    d = I.LOOGLE_DIR
    (d / "index").mkdir(parents=True, exist_ok=True)
    cur = d / "current.json"
    if binary:
        cur.write_text(json.dumps({"bin": str(FAKE), "commit": commit, "toolchain": toolchain, "probe": {"ok": probe_ok}}))
    elif cur.exists():
        cur.unlink()
    meta = d / "index" / IKEY / "index.json"
    if index:
        meta.parent.mkdir(parents=True, exist_ok=True)
        rec = {"key": index_key, "loogle_commit": commit, "mathlib_rev": REV, "built_at": "x",
               "build_secs": 1, "memory_peak": "1G", "bytes": 1}
        if dep_hash is not None:
            rec["mathlib_dep_hash"] = dep_hash
        meta.write_text(json.dumps(rec))
        f = meta.parent / "Mathlib.loogle-index"
        if index_file:
            f.write_bytes(b"x")
        else:
            f.unlink(missing_ok=True)
    elif meta.exists():
        meta.unlink()


# ------------------------------------------------------------------------------------- availability and labels
def st():
    return I.loogle_state(IDENT, "1.0.1+lean4.36.0")


(snap / "CascadeServer/config/loogle.json").unlink(missing_ok=True)
check(st()["state"] == "unavailable" and "not configured" in st()["reason"], "no config: unavailable")
write_cfg(pattern_search=False)
stage()
s = st()
check(s["state"] == "unavailable" and "disabled" in s["reason"] and "by configuration" in s["reason"]
      and "query instead" in s["reason"] and "memory" not in s["reason"],
      "disabled by config (the rollback state): unavailable, says why without a stale capacity claim, and that name "
      "lookup still works")
check(s["covers_cascade"] is False and s["covers_workspaces"] is False and "Mathlib" in s["corpus"]
      and s["loogle"]["commit"] == COMMIT, "unavailable answers still carry corpus and version labels")
write_cfg(pattern_search=True)
stage(binary=False)
check(st()["state"] == "unavailable" and "step 46" in st()["reason"], "enabled but no binary: unavailable")
stage(probe_ok=False)
check(st()["state"] == "unavailable" and "step 46" in st()["reason"], "binary whose probe failed: unavailable")
stage(commit="0" * 40)
check(st()["state"] == "unavailable" and "not the pinned one" in st()["reason"], "binary of another commit: unavailable")
stage(toolchain="leanprover/lean4:v4.35.0")
check(st()["state"] == "unavailable" and "v4.35.0" in st()["reason"], "binary for another toolchain: unavailable")
stage(index=False)
check(st()["state"] == "unavailable" and "no Mathlib index" in st()["reason"], "no index: unavailable")
stage(index_key="lean4.36.0--" + "1" * 40)
check(st()["state"] == "unavailable" and "pins" in st()["reason"], "index for other pins: unavailable")
stage(index_file=False)
check(st()["state"] == "unavailable" and "index file is missing" in st()["reason"],
      "index record without its index file: unavailable, rebuild")
stage(trace_hash="999")
s = st()
check(s["state"] == "unavailable" and "stale" in s["reason"] and DEP in s["reason"] and "999" in s["reason"]
      and "step 47" in s["reason"], "index built for another Mathlib depHash than the shelf's trace: stale, unavailable",
      s.get("reason"))
stage(trace_hash=None)
check(st()["state"] == "unavailable" and "cannot be confirmed current" in st()["reason"] and "trace" in st()["reason"],
      "shelf trace missing: the index cannot be confirmed current, unavailable")
stage(dep_hash=None)
check(st()["state"] == "unavailable" and "no Mathlib depHash" in st()["reason"],
      "an index record from before depHash was recorded: unavailable until rebuilt")
stage()
s = st()
check(s["index"]["mathlib_dep_hash"] == DEP, "an available index reports the Mathlib depHash it was built for")
check(s["state"] == "available" and s["index_key"] == IKEY and s["mathlib_rev"] == REV and s["index"]["key"] == KEY,
      "binary, config and current index: available, keyed by toolchain, Mathlib revision and Loogle commit")
check(I.loogle_state({**IDENT, "packages": {}}, "b")["state"] == "unavailable", "a build without a Mathlib revision: unavailable")

# --------------------------------------------------------------------------------------------- answer parsing
pos = I.loogle_result(I.parse_loogle('Loogle is ready.\n{"count": 2, "header": "h", "hits": ['
                                     '{"name": "A.b", "module": "M", "type": " T", "doc": "one\\ntwo"},'
                                     '{"name": "A.c", "module": "M", "type": "U", "doc": null}]}\n'), s, 1)
check(pos["outcome"] == "matches" and pos["count"] == 2 and pos["shown"] == 1 and pos["results"][0]["doc"] == "one"
      and pos["results"][0]["statement"] == "T", "known positive: hits listed, limited, docstrings to first line")
check("index_key" not in pos and pos["corpus"] and "does not cover Cascade" in pos["note"]
      and "absent" in pos["note"], "answers carry corpus and the lead/miss caution")
emp = I.loogle_result({"count": 0, "header": "Found 201 ... 0 match", "hits": []}, s, 5)
check(emp["outcome"] == "no_match" and emp["count"] == 0 and emp["results"] == [], "a real empty answer is no_match, labelled")
qe = I.loogle_result({"error": "unknown identifier", "suggestions": ["X"]}, s, 5)
check(qe["outcome"] == "query_error" and qe["suggestions"] == ["X"] and "results" not in qe, "a pattern Loogle cannot read: query_error, not empty")
gu = I.loogle_result({"error": "(deterministic) timeout at `isDefEq`, maximum number of heartbeats (200000) has been reached"}, s, 5)
check(gu["outcome"] == "gave_up" and "not run" not in gu["note"] and "results" not in gu, "a query Loogle ran out of time on: gave_up, neither unread nor empty")
for bad in (None, {"hits": "x", "count": 1}, {"count": 1}):
    try:
        I.loogle_result(bad, s, 5); ok = False
    except C.GatewayError:
        ok = True
    check(ok, f"malformed output raises, never reads as empty: {bad!r}")
check(I.parse_loogle("Loogle is ready.\n{oops\n") is None and I.parse_loogle("") is None, "unreadable output parses to None")


# ---------------------------------------------------- the real job path: run_job, admission, stdin, timeout, cancel
FAKE_JOB = T / "fake-job.py"
FAKE_JOB.write_text(textwrap.dedent(f"""\
    #!{sys.executable}
    # Stands in for `sudo cascade-job`: `run JOB WS loogle KEY MAX` execs the fake Loogle; `cancel JOB` succeeds.
    import json, os, sys
    a = sys.argv[1:]
    open({str(T / 'argv.log')!r}, "a").write(json.dumps(a) + "\\n")
    if a[0] == "cancel":
        sys.exit(0)
    assert a[0] == "run" and a[3] == "loogle" and len(a) == 6, a
    os.execv({str(FAKE)!r}, [{str(FAKE)!r}])
"""))
FAKE_JOB.chmod(0o755)
C.JOB_CMD = [str(FAKE_JOB)]
C.get_ws = lambda ws, principal=None: {"ws": ws, "system": True}
C.touch_ws = lambda ws: None
I.ensure_inspect_ws = lambda ident: "inspect-test"
I.resolve_build = lambda build=None, release=None: ("1.0.1+lean4.36.0", IDENT)
checks.LONG_POLL = 5


async def jobs():
    before = dict(C.ADMISSION.counts)
    r = await I.poll_loogle("p", "(?a + ?b = ?b + ?a)", 3)
    check(r["state"] == "complete" and r["outcome"] == "matches" and r["shown"] == 3 and r["count"] == 22,
          "a positive query through run_job", r)
    check(C.ADMISSION.counts["admitted"] - before["admitted"] == 1 and C.ADMISSION.counts["released"] - before["released"] == 1,
          "one query takes exactly one admission slot and releases it", C.ADMISSION.counts)
    argv = [json.loads(x) for x in (T / "argv.log").read_text().splitlines()]
    check(argv[-1][4:] == [IKEY, "3"] and not any("?a" in w for w in argv[-1]),
          "the job gets only the index key and limit; the pattern is not in argv", argv[-1])
    r = await I.poll_loogle("p", "(?a * ?b = ?b + ?a + 7777)", 5)
    check(r["outcome"] == "no_match" and r["count"] == 0, "a real empty answer through the job path")
    r = await I.poll_loogle("p", "Nat.nope", 5)
    check(r["outcome"] == "query_error", "a query error through the job path")
    for q in ("GARBAGE", "CRASH"):
        try:
            await I.poll_loogle("p", q, 5); ok = False
        except C.GatewayError:
            ok = True
        check(ok, f"{q.lower()} output is an error, not an empty match")
    r = await I.poll_loogle("p", "x", 500)
    check(r["limit"] == cfg["max_results_cap"], "the limit is capped by config", r.get("limit"))
    for q in ("", "a\nb", "x" * 501, "\x00"):
        try:
            await I.poll_loogle("p", q, 5); ok = False
        except C.GatewayError:
            ok = True
        check(ok, f"pattern refused: {q[:8]!r}")
    # timeout: the job is cancelled and its slot released
    write_cfg(pattern_search=True, query_timeout_secs=1)
    try:
        await I.loogle_search("SLEEP", 5); ok = False
    except C.GatewayError as e:
        ok = "1 s limit" in str(e) and "cancelled" not in str(e)
    check(ok and not C.ADMISSION.running, "a query over the time limit is stopped, says so, and releases its slot")
    check(any(a[0] == "cancel" for a in (json.loads(x) for x in (T / "argv.log").read_text().splitlines())),
          "the timed-out job is stopped with cascade-job cancel")
    # client disconnect while running: cancellation releases the slot
    write_cfg(pattern_search=True)
    t = asyncio.create_task(I.loogle_search("SLEEP", 5))
    await asyncio.sleep(0.5)
    t.cancel()
    said = ""
    try:
        await t
    except (asyncio.CancelledError, C.GatewayError) as e:
        said = str(e)
    check("limit" not in said, "a cancelled query is not reported as one that ran out of time", said)
    check(not C.ADMISSION.running and not C.ADMISSION.waiting, "a cancelled query leaves admission empty")
    # disabled: answered at once, nothing queued
    write_cfg(pattern_search=False)
    n = (T / "argv.log").read_text().count("\n")
    r = await I.poll_loogle("p", "(?a + ?b = ?b + ?a)", 3)
    check(r["state"] == "unavailable" and (T / "argv.log").read_text().count("\n") == n,
          "disabled: unavailable at once, no job started")

asyncio.run(jobs())

# ------------------------------------------------------------------ Loogle over Cascade (deploy step 73, corpus index)
CIDENT = {**IDENT, "build_id": "1.0.1+lean4.36.0-0123456789abcdef"}       # a server build ID: <name>-<16 hex>
CKEY = f"corpus--{CIDENT['build_id']}--{'c' * 12}--loogle-{COMMIT[:12]}"
I.resolve_build = lambda build=None, release=None: ("1.0.1+lean4.36.0", CIDENT)
CD = I.LOOGLE_CORPUS = I.LOOGLE_DIR / "corpus"


def corpus(current=True, files=True, build=None, wanted=CKEY, failed=False):
    import shutil
    shutil.rmtree(CD, ignore_errors=True)
    CD.mkdir(parents=True)
    if wanted:
        (CD / "wanted.json").write_text(json.dumps({"key": wanted, "source_revision": "f" * 40}))
    if failed:
        (CD / "last-failure.json").write_text(json.dumps({"key": CKEY, "at": "t"}))
    if current:
        (CD / "current.json").write_text(json.dumps({"key": CKEY}))
        d = CD / CKEY
        (d / "lib").mkdir(parents=True)
        (d / "index.json").write_text(json.dumps({"foundation_build": build or CIDENT["build_id"],
                                                  "source_revision": "e" * 40, "modules_indexed": 1031,
                                                  "left_out": [], "bytes": {"index": 420145392}, "built_at": "t",
                                                  "memory_peak": {"bytes": 11059200000, "of": "the Loogle indexing process alone"}}))
        if files:
            (d / "CascadeLoogle.loogle-index").write_bytes(b"x")


def cst():
    return I.loogle_corpus_state(CIDENT, "1.0.1+lean4.36.0")


write_cfg(pattern_search=True, corpus_index=True)
stage()
corpus(current=False)
check(cst()["state"] == "unavailable" and "not been indexed" in cst()["reason"] and "pattern" in cst()["reason"],
      "corpus: not indexed yet says so and points to match=pattern")
corpus(current=False, failed=True)
check("failed" in cst()["reason"], "corpus: a failed first build is reported")
corpus(files=False)
check(cst()["state"] == "unavailable" and "missing" in cst()["reason"], "corpus: index files missing: unavailable")
corpus(build="other-build")
check(cst()["state"] == "unavailable" and "other-build" in cst()["reason"], "corpus: index of another build: unavailable")
corpus()
c = cst()
check(c["state"] == "available" and c["index_key"] == CKEY and c["covers_cascade"] is True
      and c["index"]["current"] is True and c["index"]["modules_indexed"] == 1031 and "Cascade" in c["corpus"]
      and c["index"]["memory_peak"]["bytes"] == 11059200000,
      "corpus: available, labelled as covering Cascade, current, with the index build's memory peak (#518)", c)
corpus(wanted=CKEY.replace("c" * 12, "d" * 12))
c = cst()
check(c["state"] == "available" and c["index"]["current"] is False and c["index"]["newer_commit"] == "f" * 40,
      "corpus: an index older than the deployed corpus still serves, labelled not current with the newer commit", c)
write_cfg(pattern_search=True, corpus_index=False)
check(cst()["state"] == "unavailable" and "off" in cst()["reason"], "corpus: off by config: unavailable")
write_cfg(pattern_search=False, corpus_index=True)
check(cst()["state"] == "unavailable" and "disabled" in cst()["reason"], "corpus: pattern search disabled: unavailable")
write_cfg(pattern_search=True, corpus_index=True)
corpus()
check(cfg.get("corpus_index") is True, "the committed config turns the Cascade corpus index on")


async def corpus_jobs():
    r = await I.poll_loogle("p", "(?a + ?b = ?b + ?a)", 3, corpus="cascade")
    argv = [json.loads(x) for x in (T / "argv.log").read_text().splitlines()]
    check(r["state"] == "complete" and r["outcome"] == "matches" and r["covers_cascade"] is True
          and "CascadeMemory" in r["note"] and argv[-1][4:] == [CKEY, "3"],
          "corpus: a query runs the job with the corpus key, and the answer says it covers Cascade", r)
    r = await I.poll_loogle("p", "(?a + ?b = ?b + ?a)", 4)
    check(r["state"] == "complete" and r["covers_cascade"] is False and "does not cover Cascade" in r["note"],
          "the Mathlib route is unchanged by the corpus route", r)
    try:
        await I.poll_loogle("p", "x", 3, corpus="workspace"); ok = False
    except C.GatewayError:
        ok = True
    check(ok, "corpus: only mathlib or cascade")

asyncio.run(corpus_jobs())

# ------------------------------------------------------------------------------------- the query is never logged
summ = U.summarize("find_related_mathlib_results", {"pattern": "(?secret + ?b)", "limit": 5, "commission": "CE-17"})
check("pattern" not in json.dumps(summ) and "secret" not in json.dumps(summ) and summ["commission"] == "CE-17",
      "usage records the caller and commission, not the pattern", summ)

# ------------------------------------------------------------------------------------- the sandbox profile (argv)
os.environ["CASCADE_ROOT_OVERRIDE"] = str(T / "jobroot")
ld = importlib.machinery.SourceFileLoader("cascade_job", str(REPO / "CascadeServer/sbin/cascade-job"))
J = importlib.util.module_from_spec(importlib.util.spec_from_loader("cascade_job", ld)); ld.exec_module(J)
jr = T / "jobroot/shared"
tc = jr / "elan/toolchains/leanprover--lean4---v4.36.0"
(tc / "bin").mkdir(parents=True); (tc / "bin/lean").write_text("")
lb = jr / "loogle"; (lb / "x/bin").mkdir(parents=True); (lb / "x/bin/loogle").write_text("")
(lb / "current.json").write_text(json.dumps({"bin": str(lb / "x/bin/loogle"), "commit": COMMIT, "toolchain": SEL}))
(lb / "index" / IKEY).mkdir(parents=True); (lb / "index" / IKEY / "Mathlib.loogle-index").write_text("")
merged = T / "merged"
for pkg in ("mathlib", "batteries"):
    (merged / ".lake/packages" / pkg / ".lake/build/lib/lean").mkdir(parents=True)
(merged / ".lake/packages/notbuilt").mkdir(parents=True)
J.LOOGLE = lb
argv, env = J.loogle_argv(IDENT, merged, [IKEY, "7"])
check(argv[0] == str((lb / "x/bin/loogle").resolve()) and argv[-2:] == ["--max-results", "7"]
      and "--interactive" in argv and argv[argv.index("--module") + 1] == "Mathlib"
      and argv[argv.index("--index-mode") + 1] == "read", "profile argv: staged binary, Mathlib, read-only index, limit", argv)
lp = env[env.index("LEAN_PATH") + 1].split(":")
check(lp[:2] == ["/lab/foundation/.lake/packages/batteries/.lake/build/lib/lean",
                 "/lab/foundation/.lake/packages/mathlib/.lake/build/lib/lean"]
      and lp[-1].endswith("v4.36.0/lib/lean") and not any("notbuilt" in x for x in lp),
      "LEAN_PATH: the foundation's built packages and the toolchain library", lp)


def refused(fn):
    try:
        fn(); return False
    except SystemExit:
        return True


check(refused(lambda: J.loogle_argv(IDENT, merged, ["../x", "7"])) and refused(lambda: J.loogle_argv(IDENT, merged, [IKEY, "0"]))
      and refused(lambda: J.loogle_argv(IDENT, merged, [IKEY, "101"])) and refused(lambda: J.loogle_argv(IDENT, merged, [IKEY]))
      and refused(lambda: J.loogle_argv(IDENT, merged, [IKEY, "7", "--extra"])), "profile refuses bad keys, limits and extra args")
check(refused(lambda: J.loogle_argv({**IDENT, "toolchain": {"elan": "leanprover/lean4:v4.35.0"}}, merged, [IKEY, "7"])),
      "profile refuses a build on another toolchain")
other = f"{KEY}--loogle-{'a' * 12}"
check(refused(lambda: J.loogle_argv(IDENT, merged, [other, "7"])), "profile refuses an index from another Loogle")
check(refused(lambda: J.loogle_argv(IDENT, merged, [f"lean4.36.0--{'b' * 40}--loogle-{COMMIT[:12]}", "7"])),
      "profile refuses a missing index")
check(refused(lambda: J.loogle_argv({**IDENT, "kind": "release"}, merged, [IKEY, "7"])), "profile refuses release workspaces")
# the memory figure in index.json is the indexing process's own (#518): a control of known size, after a larger child
spec = importlib.util.spec_from_file_location("loogle_corpus", REPO / "CascadeMemory/consolidation/loogle_corpus.py")
LC = importlib.util.module_from_spec(spec); spec.loader.exec_module(LC)
hold = "import sys; b = bytearray(int(sys.argv[1]) << 20); b[::4096] = b'x' * len(b[::4096]); print('held')"
LC.run_measured([sys.executable, "-c", hold, "300"], dict(os.environ))
code, text, peak = LC.run_measured([sys.executable, "-c", hold, "120"], dict(os.environ))
check(code == 0 and text.strip() == "held" and 120 << 20 <= peak < 200 << 20,
      "the memory peak is that one process's, not the largest child so far", (code, text, peak >> 20))
check(LC.run_measured([sys.executable, "-c", "raise SystemExit(3)"], dict(os.environ))[0] == 3, "its exit code is kept")
# the corpus profile: Cascade's own index, its corpus modules first on LEAN_PATH, the workspace build checked
(lb / "current.json").write_text(json.dumps({"bin": str(lb / "x/bin/loogle"), "commit": COMMIT, "toolchain": SEL}))
cd = lb / "corpus" / CKEY
(cd / "lib").mkdir(parents=True); (cd / "lib/CascadeLoogle.olean").write_text("")
(cd / "CascadeLoogle.loogle-index").write_text("")
(cd / "index.json").write_text(json.dumps({"foundation_build": CIDENT["build_id"]}))
argv, env = J.loogle_argv(CIDENT, merged, [CKEY, "9"])
lp = env[env.index("LEAN_PATH") + 1].split(":")
check(argv[argv.index("--module") + 1] == "CascadeLoogle"
      and argv[argv.index("--index-file") + 1] == str(cd / "CascadeLoogle.loogle-index")
      and lp[:2] == [str(cd / "lib"), "/lab/foundation/.lake/build/lib/lean"] and lp[-1].endswith("v4.36.0/lib/lean"),
      "corpus profile: CascadeLoogle over the corpus index; corpus modules, then the foundation build, packages, Lean", (argv, lp))
check(refused(lambda: J.loogle_argv(IDENT, merged, [CKEY, "9"])), "corpus profile refuses a workspace of another build")
check(refused(lambda: J.loogle_argv(CIDENT, merged, [CKEY.replace("c" * 12, "d" * 12), "9"])),
      "corpus profile refuses a missing corpus index")
check(refused(lambda: J.loogle_argv(CIDENT, merged, ["corpus--../../x-0123456789abcdef--" + "c" * 12 + "--loogle-" + COMMIT[:12], "9"])),
      "corpus profile refuses a key with a path in it")
(cd / "lib/CascadeLoogle.olean").unlink()
check(refused(lambda: J.loogle_argv(CIDENT, merged, [CKEY, "9"])), "corpus profile refuses an incomplete corpus index")
(lb / "current.json").write_text(json.dumps({"bin": "/usr/bin/env", "commit": COMMIT, "toolchain": SEL}))
check(refused(lambda: J.loogle_argv(IDENT, merged, [IKEY, "7"])), "profile refuses a binary outside shared/loogle")
check("loogle" in J.PROFILES and '"--ro-bind", str(LOOGLE), str(LOOGLE)' in (REPO / "CascadeServer/sbin/cascade-job").read_text(),
      "the profile is registered and shared/loogle is bound read-only")

print("fails:", fails)
sys.exit(1 if fails else 0)
