"""cascade-job's workspace uid/gid range (#400): allocation stays in WS_ID_MIN..WS_ID_MAX, and anything else found
inside that range (an account that is not a workspace user, or a subordinate-id range) refuses allocation.
Pure: loads cascade-job as a module and replaces its account databases; changes nothing on the machine."""
import importlib.machinery, importlib.util, sys, tempfile, types
from pathlib import Path

HERE = Path(__file__).resolve().parent
loader = importlib.machinery.SourceFileLoader("cascade_job", str(HERE.parent / "sbin" / "cascade-job"))
spec = importlib.util.spec_from_loader("cascade_job", loader)
J = importlib.util.module_from_spec(spec); loader.exec_module(J)
fails = 0
def check(ok, what):
    global fails
    print(("PASS " if ok else "FAIL ") + what); fails += not ok

P = lambda n, u: types.SimpleNamespace(pw_name=n, pw_uid=u)
G = lambda n, g: types.SimpleNamespace(gr_name=n, gr_gid=g)
tmp = Path(tempfile.mkdtemp())
sub_u, sub_g = tmp / "subuid", tmp / "subgid"
J.SUBID_FILES = (sub_u, sub_g)
def world(users, groups, subuid="cascadeadmin:100000:65536\n", subgid="cascadeadmin:100000:65536\n"):
    J.pwd.getpwall = lambda: [P(*u) for u in users]
    J.grp.getgrall = lambda: [G(*g) for g in groups]
    sub_u.write_text(subuid); sub_g.write_text(subgid)

check(J.WS_ID_MIN >= 1000 and J.WS_ID_MAX < 60000, "range lies in the login range, below Debian's reserved 60000+")
check(J.WS_ID_MAX < 100000, "range lies below the subordinate ids useradd hands out from 100000")
world([("root", 0), ("cascade-gw", 990), ("cascade-w-old", 500), ("cascadeadmin", 1000),
       ("cascade-w-new", 20000), ("cascade-h-" + "a" * 22, 20001)],
      [("root", 0), ("cascade-run", 991), ("cascade-w-new", 20000), ("cascade-h-" + "a" * 22, 20001)])
check(J.ids_in_range_conflicts() == [] and J.others_in_range() == [],
      "workspace users and groups in the range, others outside: nothing to report")
world([("cascadeadmin", 1000), ("nixbld1", 30001)], [("nixbld", 30000)])
o = J.others_in_range()
check(any("uid 30001 nixbld1" in x for x in o) and any("gid 30000 nixbld" in x for x in o)
      and J.ids_in_range_conflicts() == [], "another account inside the range is reported, not a conflict")
world([("cascadeadmin", 1000)], [], subuid="cascadeadmin:50000:65536\n")
check(any("subuid" in x for x in J.ids_in_range_conflicts()), "an overlapping subordinate-id range is a conflict")
world([("cascadeadmin", 1000)], [], subuid="", subgid="")
check(J.ids_in_range_conflicts() == [], "missing or empty subordinate-id files are no conflict")

# make_tree refuses rather than allocate when the range is not free, and passes the range to useradd when it is.
calls = []
J.sh = lambda *a, **k: calls.append([str(x) for x in a])
class Died(Exception): pass
def die(msg, code=2): raise Died(msg)
J.die = die
world([("cascadeadmin", 1000)], [], subuid="cascadeadmin:50000:65536\n")
def getpwnam(n): raise KeyError(n)
J.pwd.getpwnam = getpwnam
try:
    J.make_tree("probe"); check(False, "make_tree refuses when a subordinate-id range overlaps")
except Died as e:
    check("not free" in str(e) and not calls, "make_tree refuses when a subordinate-id range overlaps, before useradd")
world([("cascadeadmin", 1000)], [])
try:
    J.make_tree("probe")
except Exception:
    pass   # getpwnam still fails after the stubbed useradd; only the useradd argv matters here
ua = next((c for c in calls if c and c[0] == "useradd"), None)
check(ua is not None and "--system" in ua and f"SYS_UID_MIN={J.WS_ID_MIN}" in ua and f"SYS_UID_MAX={J.WS_ID_MAX}" in ua
      and f"SYS_GID_MIN={J.WS_ID_MIN}" in ua and f"SYS_GID_MAX={J.WS_ID_MAX}" in ua and ua[-1] == "cascade-w-probe",
      "useradd is given the workspace range for both uid and gid")
check("--groups" in ua and "cascade-run" in ua and "/usr/sbin/nologin" in ua, "the account's other properties are unchanged")
step60 = (HERE.parent / "deploy" / "60-services.sh").read_text()
check("cascade-job id-census" in step60, "deploy step 60 logs the census after installing cascade-job")
print("== %d failed" % fails); sys.exit(1 if fails else 0)
