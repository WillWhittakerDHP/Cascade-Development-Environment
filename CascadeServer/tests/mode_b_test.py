"""Mode B (#251, #269): an unambiguous release_check receipt, the per-declaration axiom comparison with the adopted
build, the busy-slot reply, kept receipts, commission attribution and the 14-day idle retirement of probes.
    python3 CascadeServer/tests/mode_b_test.py   (no server, no Lean: jobs, git and lake are stand-ins)
"""
import asyncio, datetime, hashlib, importlib.util, json, os, shutil, stat, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="mode-b-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import core as C, release as RL  # noqa: E402
spec = importlib.util.spec_from_file_location("axiom_map", REPO / "CascadeServer/sandbox/axiom_map.py")
AM = importlib.util.module_from_spec(spec); spec.loader.exec_module(AM)
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""))


(T / "gw/workspaces").mkdir(parents=True)
prin = C.Principal("t1", "oauth:Claude", ["lean"])


def make_probe(ws, last_used="2026-12-08T00:00:00Z", probe=True, commission="CE-99"):
    (T / "workspaces" / ws / "repo").mkdir(parents=True, exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "kind": "release", "branch": "probe/x" if probe else "candidate/x",
                                       "repository": RL.RELEASE_REPO_URL, "probe": probe, "publishable": not probe,
                                       "commission": commission, "created_by_participant": "formalizer-1",
                                       "base": "tag:v1.0.1", "base_commit": "a" * 40,
                                       "created_at": last_used, "last_used_at": last_used})


# ---- stand-ins for the pieces that need the server: pins, git, the job, the receipt file
RL._pin = lambda ws: {"toolchain": "leanprover/lean4:v4.36.0", "shelf": "k", "mathlib_rev": "m", "packages": {}}
C.git = lambda ws, *a, **k: "b" * 40 if a[:1] == ("rev-parse",) else ""
RL.lean_tree_digest = lambda d: ("d", 1)
WRITTEN = {}
C.write_file = lambda ws, path, text: WRITTEN.__setitem__((ws, path), text)
RESULT = {}


async def fake_job(ws, profile, args, stdin=None, timeout=3600):
    return {"job": f"{ws}-j", "exit": 0}, json.dumps(RESULT), ""
C.run_job = fake_job

# the adopted build's baseline, as deploy step 55 writes it
BID = "1.0.1+lean4.36.0-x"
C.ordinary_build_name = lambda release=None: "1.0.1+lean4.36.0"
C.foundation_identity = lambda name: {"build_id": BID, "release": "1.0.1"}
STD = "Classical.choice,Quot.sound,propext"
BASE = {"Cascade.a": STD, "Cascade.b": "propext", "Cascade.c": "", "Cascade.gone": STD}
tsv = "".join(f"{n}\t{a}\n" for n, a in BASE.items())
axd = T / "shared/directory" / BID / "axioms"; axd.mkdir(parents=True)
(axd / "axioms.tsv").write_text(tsv)
(T / "ident.json").write_text(json.dumps({"build_id": BID, "release": "1.0.1", "lean_version": "4.36.0"}))
(axd / "META.json").write_text(json.dumps(AM.meta(axd / "axioms.tsv", T / "ident.json")))

PASS_RULE = {"checked": True, "ok": True}


def result(build_ok=True, imports=PASS_RULE, books=PASS_RULE, sorry=0, amap="default"):
    if amap == "default":
        amap = {"checked": True, "extractor_sha256": AM.extractor_sha256(), "declarations": 4,
                "by_axioms": {STD: ["Cascade.a"], "propext": ["Cascade.b"], "": ["Cascade.c"], "propext,sorryAx": []}}
    return {"build_ok": build_ok, "ok": build_ok, "imports": imports, "books": books,
            "partition": {"checked": True, "ok": True, "modules": {}}, "sorry_warnings": sorry, "axiom_map": amap,
            "resources": {"largest_process_rss_mb": 2100, "cpu_secs": 900.0}, "build_secs": 431.0}


def run(ws="prb-1"):
    return asyncio.run(RL.check(prin, ws))


make_probe("prb-1")
RESULT.update(result())
r = run()
check(r["ok"] is True and r["build_ok"] is True and r["outcome"].startswith("passed"),
      "a clean build with every rule passing: ok, and the outcome says so", {k: r[k] for k in ("ok", "outcome")})
check(all(v["status"] == "passed" for v in r["rules"].values()) and set(r["rules"]) == {"imports", "books", "no_sorry"},
      "each rule reports passed", r["rules"])
ac = r["axiom_comparison"]
check(ac["checked"] and ac["changed"] == 0 and ac["absent_declarations"] == 1 and ac["absent_listed"] == ["Cascade.gone"],
      "an unchanged build: no declaration's axioms changed; a declaration the substitution removed is listed", ac)
check(r["resources"]["largest_process_rss_mb"] == 2100 and r["build_secs"] == 431.0, "the receipt records memory and time")
check(r["commission"] == "CE-99" and r["created_by_participant"] == "formalizer-1" and r["probe"],
      "the receipt carries the probe's commission and participant")
kept = RL.RECEIPTS / r["kept_receipt"]
check(kept.is_file() and json.loads(kept.read_text())["ok"] is True, "the receipt is kept in the gateway's state", r["kept_receipt"])
check(json.loads(WRITTEN[("prb-1", RL.RECEIPT)])["outcome"] == r["outcome"], "RELEASE_CHECK.json carries the outcome")

RESULT.clear(); RESULT.update(result(imports={"checked": True, "ok": False, "violations": 3}))
r = run()
check(r["ok"] is False and r["build_ok"] is True and r["rules"]["imports"] == {"status": "failed", "violations": 3}
      and "failed: imports" in r["outcome"] and "build succeeded" in r["outcome"],
      "the build succeeds and the import rules fail: ok is false and the outcome names the failed rule", r["outcome"])

RESULT.clear(); RESULT.update(result(books={"checked": False, "why": "no scripts/check_books.py"}))
r = run()
check(r["ok"] is False and r["rules"]["books"]["status"] == "unchecked" and "unchecked: books" in r["outcome"],
      "a rule that could not run is unchecked, never passed, and ok is false", r["outcome"])

RESULT.clear(); RESULT.update(result(sorry=2))
r = run()
check(r["ok"] is False and r["rules"]["no_sorry"] == {"status": "failed", "sorry_warnings": 2},
      "a build with a known sorry warning: no_sorry fails", r["rules"])

RESULT.clear(); RESULT.update(result(build_ok=False, imports={"checked": False, "why": "the build failed"},
                                     amap={"checked": False, "why": "the build failed"}))
r = run()
check(r["ok"] is False and r["build_ok"] is False and r["outcome"].startswith("failed: the build failed")
      and all(v["status"] == "unchecked" for v in r["rules"].values()) and not r["axiom_comparison"]["checked"],
      "a failed build: every rule unchecked, no axiom comparison", r["outcome"])

# ---- the substitution changed axioms
amap = {"checked": True, "extractor_sha256": AM.extractor_sha256(), "declarations": 4,
        "by_axioms": {STD: ["Cascade.a", "Cascade.b"], "": ["Cascade.c"], "propext,sorryAx": ["Cascade.new"]}}
RESULT.clear(); RESULT.update(result(amap=amap))
ac = run()["axiom_comparison"]
ch = {c["decl"]: c for c in ac["changed_listed"]}
check(ac["changed"] == 1 and ch["Cascade.b"]["added"] == ["Classical.choice", "Quot.sound"] and ch["Cascade.b"]["removed"] == []
      and ac["gained_axioms"] == 1 and ac["lost_axioms"] == 0,
      "a declaration that gained axioms is listed with what it gained", ac)
check(ac["new_listed"] == [{"decl": "Cascade.new", "axioms": ["propext", "sorryAx"]}] and ac["axioms_beyond_the_standard_three"] == ["sorryAx"],
      "a new declaration and any axiom beyond the standard three are named", ac)
check(ac["baseline"]["build_id"] == BID and ac["baseline"]["declarations"] == 4, "the comparison names its baseline", ac)

amap2 = dict(amap, extractor_sha256="other")
RESULT.clear(); RESULT.update(result(amap=amap2))
ac = run()["axiom_comparison"]
check(not ac["checked"] and "extractor" in ac["why"], "a baseline made by another extractor version is not compared", ac)
(axd / "axioms.tsv").write_text(tsv + "Cascade.tampered\t\n")
RESULT.clear(); RESULT.update(result())
ac = run()["axiom_comparison"]
check(not ac["checked"] and "digest" in ac["why"], "a baseline that doesn't match its digest is not used", ac)
(axd / "axioms.tsv").write_text(tsv)

# ---- one build at a time: the busy reply names what is running
held = RL._build_slot({"workspace": "prb-other", "probe": True, "by": "oauth:Other", "commission": "B3-A14",
                       "started_at": "2026-12-08T17:00:00Z"})
try:
    run(); check(False, "a second build is refused while the slot is held")
except RL.SlotsBusy as e:
    check("prb-other" in str(e) and "B3-A14" in str(e) and "not queued" in str(e) and "Nothing was built" in str(e),
          "a second build is refused at once, naming the running build, its commission and when it started", e)
held.close()
check(run()["ok"], "the slot is free again once the build ends")

# ---- 14 days idle
now = datetime.datetime(2026, 12, 30, tzinfo=datetime.timezone.utc)
# release_check touches last_used_at using the wall clock. Anchor it to fixture time.
checked = C.get_ws("prb-1")
checked["last_used_at"] = "2026-12-08T00:00:00Z"
C.atomic_json(C.ws_meta_path("prb-1"), checked)
make_probe("prb-old", "2026-12-15T00:00:00Z")
make_probe("prb-recent", "2026-12-17T00:00:00Z")
make_probe("rel-old", "2026-11-01T00:00:00Z", probe=False)
make_probe("prb-c", "2026-11-01T00:00:00Z", commission="CT-01")     # a Phase C candidate foundation
RETIRED = []


def fake_retire(principal, ws, bound=None, *, reason=None):
    RETIRED.append(ws)
    m = C.get_ws(ws); m["retired_at"] = C.now(); m["retired_because"] = reason; C.atomic_json(C.ws_meta_path(ws), m)
    return {"retired": ws}
C.retire_ws = fake_retire
done = RL.retire_idle_probes(now)
# prb-1 (checked above, today) is 22 days before this `now`; prb-old 15 days; prb-recent 13; rel-old is no probe
check("prb-c" not in RETIRED, "a Phase C commission's probe is not retired for idleness (CE-23)", done)
check(sorted(d["ws"] for d in done) == ["prb-1", "prb-old"] and "prb-recent" not in RETIRED and "rel-old" not in RETIRED,
      "probes unused for 14 days or more are retired; one unused for 13 days and a release workspace are not", done)
check("14 days" in json.loads(C.ws_meta_path("prb-old").read_text())["retired_because"], "the retirement says why")
check(RL.retire_idle_probes(now) == [], "a retired probe is not retired again")
check((RL.RECEIPTS / "prb-1").is_dir() and len(list((RL.RECEIPTS / "prb-1").iterdir())) >= 1,
      "receipts stay after retirement")

# ---- the sandbox side: elab's axiom map, with a stand-in lake that 'builds' and writes the extractor's output
E_DIR = T / "sb"; E_DIR.mkdir()
for f in ("elab.py", "axiom_map.py"):
    shutil.copy(REPO / "CascadeServer/sandbox" / f, E_DIR / f)
shutil.copy(REPO / "scripts/research-lean.py", E_DIR / "research_lean.py")
FD = T / "foundation"; (FD / ".lake/build/lib/lean/Cascade").mkdir(parents=True)
(FD / ".lake/build/lib/lean/Cascade/A.olean").write_text(""); (FD / ".lake/build/lib/lean/Main.olean").write_text("")
B = T / "bin"; B.mkdir()


def tool(name, body):
    f = B / name; f.write_text("#!/bin/sh\n" + body); f.chmod(f.stat().st_mode | stat.S_IXUSR)


tool("lean", 'echo "Lean (version 4.36.0)"\n')
tool("lake", 'if [ "$1" = build ]; then echo "Build completed successfully (2 jobs)."; exit 0; fi\n'
             'if [ "$1" = env ]; then grep -q "import Cascade.A" "$3" && ! grep -q "import Main" "$3" || exit 3\n'
             '  printf "Cascade.x\\tClassical.choice,Quot.sound,propext\\nCascade.y\\t\\n" > "$CASCADE_AXMAP_OUT"; exit 0; fi\n'
             'exit 1\n')
os.environ.update(PATH=f"{B}:{os.environ['PATH']}", CASCADE_FOUNDATION=str(FD), CASCADE_WS_KIND="release", HOME=str(T))
spec = importlib.util.spec_from_file_location("elab", E_DIR / "elab.py")
E = importlib.util.module_from_spec(spec); spec.loader.exec_module(E)
r = E.release_check([])
am = r["axiom_map"]
check(r["build_ok"] and am["checked"] and am["declarations"] == 2 and am["by_axioms"] == {STD: ["Cascade.x"], "": ["Cascade.y"]}
      and am["extractor_sha256"] == AM.extractor_sha256(),
      "elab: after a build, every own module is imported (executables excluded) and the map is grouped by axiom set", am)
check(r["imports"]["checked"] is False and r["books"]["checked"] is False and r["partition"]["checked"] is False,
      "elab: without Cascade's scripts every rule is reported unchecked (never None, never passed)",
      {k: r[k] for k in ("imports", "books", "partition")})
check(isinstance(r["resources"]["largest_process_rss_mb"], int) and "cpu_secs" in r["resources"], "elab: resources measured")
tool("lake", 'echo "error: Cascade/A.lean:1:0: unknown identifier"; exit 1\n')
r = E.release_check([])
check(not r["build_ok"] and not r["ok"] and r["axiom_map"] == {"checked": False, "why": "the build failed"},
      "elab: a failed build runs neither the rules nor the extractor")

shutil.rmtree(T, ignore_errors=True)
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
