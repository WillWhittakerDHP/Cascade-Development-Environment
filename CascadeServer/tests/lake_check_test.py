"""`lake check` in a workspace (E1, 5 Dec): the lake tool accepts exactly `check`, and the job sandbox has the empty
mount points Lake's own sandbox needs.   python3 CascadeServer/tests/lake_check_test.py   (gateway requirements)"""
import asyncio, os, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = tempfile.mkdtemp(prefix="lake-check-test-")
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C  # noqa: E402
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["lean"]))
seen = {}


async def fake_job(ws, profile, args, timeout=0, ticket=None):
    seen["args"] = (profile, list(args)); return {"exit": 0}, "ok", ""
C.run_job, C.stamp_currency = fake_job, (lambda ws, r: r)
KIND = {"w": "release", "r": "research", "old": None}
C.get_ws = lambda ws, principal=None: {"ws": ws, "kind": KIND[ws]}
asyncio.run(A.op_lake("w", ["check"]))
check(seen["args"] == ("lake", ["check"]), "lake check runs as a lake job in a release workspace", seen)
for ws in ("r", "old"):                                   # research workspaces use lean_verify instead
    seen.clear()
    try:
        asyncio.run(A.op_lake(ws, ["check"])); check(False, f"refuses lake check in a {KIND[ws] or 'legacy'} workspace")
    except C.GatewayError as e:
        check("lean_verify" in str(e) and not seen, f"refuses lake check in a {KIND[ws] or 'legacy'} workspace, "
              "pointing at lean_verify", e)
seen.clear(); asyncio.run(A.op_lake("r", ["build"]))
check(seen["args"] == ("lake", ["build"]), "other lake commands still run in research workspaces", seen)
for bad in (["check", "--paranoid"], ["check", "--inadvisably-no-sandbox"], ["check", "--from-export", "x"], ["exe", "x"]):
    try:
        asyncio.run(A.op_lake("w", bad)); check(False, f"refuses {bad}")
    except C.GatewayError:
        check(True, f"refuses {bad}")

src = (REPO / "CascadeServer/sbin/cascade-job").read_text()
check(src.count('"--dir", "/root", "--dir", "/run/user", "--dir", "/var"') == 2,
      "both job sandboxes create /root, /run/user and /var for Lake's nested sandbox (/home, /run, /tmp exist)")
check(src.count('str(SANDBOX_CODE / "gitconfig"), "/etc/gitconfig"') == 2
      and "directory = *" in (REPO / "CascadeServer/sandbox/gitconfig").read_text()
      and 'sandbox/gitconfig' in (REPO / "CascadeServer/deploy/60-services.sh").read_text(),
      "both job sandboxes see a system gitconfig trusting the shared checkouts (lake check clears the environment)")
# release workspaces get their own memory ceiling; research jobs keep CASCADE_JOB_MEM
import importlib.machinery, importlib.util  # noqa: E402
ld = importlib.machinery.SourceFileLoader("cascade_job", str(REPO / "CascadeServer/sbin/cascade-job"))
J = importlib.util.module_from_spec(importlib.util.spec_from_loader("cascade_job", ld)); ld.exec_module(J)
J.ENV_FILE = Path(T) / "server.env"
check(J.limits()["CASCADE_JOB_MEM"] == "6G" and J.limits(release=True)["CASCADE_JOB_MEM"] == "8G",
      "defaults: research jobs 6G, release jobs 8G", (J.limits(), J.limits(release=True)))
J.ENV_FILE.write_text("CASCADE_JOB_MEM=5G\nCASCADE_RELEASE_JOB_MEM=7G\n")
check(J.limits()["CASCADE_JOB_MEM"] == "5G" and J.limits(release=True)["CASCADE_JOB_MEM"] == "7G",
      "server.env overrides both", (J.limits(), J.limits(release=True)))
check('limits(release=ident.get("kind") == "release")' in src, "a job takes the release limit from its pin's kind")
# a job is given the edition served now and what the gateway names for it, not the ones kept beside them
J.SHARED = Path(T) / "shared"
now_, old, named = ("corpus--" + k for k in ("now", "old", "named"))
r1, r2 = "1" * 40, "2" * 40
for d in (*(f"editions/{k}" for k in (now_, old, named)), "tool", f"readings/{r1}", f"readings/{r2}"):
    (J.SHARED / "corpus" / d).mkdir(parents=True)
(J.SHARED / "corpus/current").symlink_to(f"editions/{now_}")
seen = lambda *a: {x.split("/lab/corpus/", 1)[1] for x in J.corpus_binds(*a) if x.startswith("/lab/corpus/")}  # noqa: E731
check(seen() == {"tool", f"editions/{now_}", "current"}, "a job sees the edition served now and its reader", seen())
check(seen(named) == {"tool", f"editions/{now_}", f"editions/{named}", "current"}, "and the edition its check is looked up in", seen(named))
check(seen("../readings") == seen() and seen("corpus--none") == seen(), "which has to be an edition's key")
check(seen(None, (r1,)) == seen() | {f"readings/{r1}"}, "a sync sees the readings it was given, and no other", seen(None, (r1,)))
check(J.READINGS_RE.match(f"{r1},{r2}") and not J.READINGS_RE.match("../editions"), "named as full revisions")
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
