"""Housekeeping (cascade-tidy) and the way back (cascade-ops recover): what each deletes, shows, restarts and refuses.
python3 CascadeServer/tests/tidy_test.py     Real Git repositories in a throwaway directory; GitHub, systemctl and
journalctl are fakes in it. No root, no network."""
import fcntl, http.server, json, os, shutil, subprocess, sys, tempfile, threading, time
from pathlib import Path

SERVER = Path(__file__).resolve().parents[1]
T = Path(tempfile.mkdtemp(prefix="tidy-test-")).resolve()
sys.dont_write_bytecode = True
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:600]}]" if not c else ""))


# ---- the places and the fakes
SBIN, ROOT, BIN, GH = T / "sbin", T / "srv", T / "bin", T / "gh"
for d in (SBIN, ROOT / "state/gateway/workspaces", BIN, GH / "WillWhittakerDHP", T / "run", T / "office", T / "land", T / "apt", T / "ops"):
    d.mkdir(parents=True)
shutil.copy(SERVER / "sbin/cascade-ops", SBIN / "cascade-ops")
(SBIN / "cascade-github").write_text(f'''
import json
from pathlib import Path
WORLD, ASKED = Path({str(T / "world.json")!r}), Path({str(T / "asked")!r})
class Refused(Exception):
    def __init__(self, why, code=None):
        super().__init__(why); self.code = code
def token(slug, repo_id, permissions):
    with open(ASKED, "a") as f: f.write(json.dumps([slug, repo_id, permissions]) + "\\n")
    return "ghs_" + "S3cret" * 6
def call(method, path, token=None, body=None):
    assert method == "GET" and token
    w = json.loads(WORLD.read_text())
    for prefix, answer in w.items():
        if path.startswith(prefix):
            if isinstance(answer, dict) and "refuse" in answer: raise Refused(answer["refuse"], answer["code"])
            return answer
    raise Refused("GitHub: 404 " + path, 404)
''')
(BIN / "systemctl").write_text(f'''#!/bin/sh
echo "$@" >> {T}/systemctl.log
case "$1" in show) cat {T}/unit;; restart) cat {T}/after > {T}/unit; [ -f {T}/on-restart ] && sh {T}/on-restart; exit 0;; esac
''')
(BIN / "journalctl").write_text(f'#!/bin/sh\ncat {T}/journal\n')
for f in BIN.iterdir():
    f.chmod(0o755)
UP = "LoadState=loaded\nActiveState=active\nSubState=running\nResult=success\nNRestarts=0\nMemoryCurrent=1048576\n"
(T / "unit").write_text(UP); (T / "after").write_text(UP)


class Health(http.server.BaseHTTPRequestHandler):
    ok = True

    def do_GET(self):
        self.send_response(200 if Health.ok and self.path == "/healthz" else 503); self.end_headers()

    def log_message(self, *a):
        pass


web = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Health)
threading.Thread(target=web.serve_forever, daemon=True).start()
PORT = web.server_address[1]
JOBS = T / "jobs.json"
SECRET_ENV = {"PATH": f"{BIN}:/usr/bin:/bin", "HOME": str(T), "CASCADE_TIDY_TEST": "1", "CASCADE_TIDY_SBIN": str(SBIN),
              "CASCADE_TIDY_STATE": str(T / "state"), "CASCADE_TIDY_ROOT": str(ROOT), "CASCADE_TIDY_OFFICE": str(T / "office"),
              "CASCADE_TIDY_APT": str(T / "apt"), "CASCADE_TIDY_RUN": str(T / "run"), "CASCADE_TIDY_LANDING": str(T / "landing.json"),
              "CASCADE_TIDY_LOG": str(T / "tidy.log"), "CASCADE_TIDY_REMOTE": f"file://{GH}/", "CASCADE_TIDY_GATEWAY": f"127.0.0.1:{PORT}",
              "CASCADE_TIDY_HEALTH_SECS": "0.3", "CASCADE_TIDY_LAND": str(T / "land"), "CASCADE_OPS_TEST": "1",
              "CASCADE_OPS_DIR": str(T / "ops"), "CASCADE_OPS_JOBS_ACTIVE": str(JOBS)}


def tidy(*a, **env):
    r = subprocess.run([sys.executable, "-I", str(SERVER / "sbin/cascade-tidy"), *a], capture_output=True, text=True, env={**SECRET_ENV, **env})
    out = json.loads(r.stdout.strip().splitlines()[-1])
    assert (r.returncode == 0) == out["ok"], r
    return out


def refused(r, why, name):
    check(not r["ok"] and why in r["error"], name, r)


# ---- branches
GITENV = {"PATH": "/usr/bin:/bin", "HOME": str(T), "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
          "GIT_COMMITTER_EMAIL": "t@t"}
CDE, CASCADE, SCHED = "WillWhittakerDHP/Cascade-Development-Environment", "WillWhittakerDHP/Cascade", "WillWhittakerDHP/DHP_Differential_Scheduler"
IDS = {CDE: 1511627819, CASCADE: 1511627868, SCHED: 1131224140}
(T / "landing.json").write_text(json.dumps({"repositories": {
    "cascade": {"slug": CDE, "id": IDS[CDE], "main": "main", "protected": ["main", "atlas"], "release_refs": [], "in_use": "workspaces"},
    "scheduler": {"slug": SCHED, "id": IDS[SCHED], "main": "main", "protected": ["main", "develop"], "release_refs": ["pinned/*"], "in_use": None},
    "cascade-publication": {"slug": CASCADE, "id": IDS[CASCADE], "main": "main", "protected": ["main"], "release_refs": ["candidate/*", "port/*"], "in_use": "releases"}}}))
work = T / "work"
subprocess.run(["git", "init", "-q", "-b", "main", str(work)], check=True)


def g(*a):
    return subprocess.run(["git", "-C", str(work), *a], check=True, capture_output=True, text=True, env=GITENV).stdout.strip()


def commit(files, message="x"):
    for name, body in files.items():
        (work / name).parent.mkdir(parents=True, exist_ok=True)
        (work / name).write_bytes(body if isinstance(body, bytes) else body.encode())
    g("add", "-A"); g("commit", "-q", "--allow-empty", "-m", message)
    return g("rev-parse", "HEAD")


def branch(name, *commits, at="base"):
    g("checkout", "-q", "-B", name, at)
    for c in commits:
        commit(c)


text = "".join(f"line {i}\n" for i in range(40))
commit({"a.txt": text, "b.txt": text}); g("tag", "base")
branch("merged", {"m.txt": "m\n"}); branch("squashed", {"s.txt": "1\n"}, {"s.txt": "1\n2\n"})
branch("squashed-then-changed", {"t.txt": "1\n"}, {"t.txt": "1\n2\n"}); branch("picked", {"p.txt": "p\n"}, {"q.txt": "q\n"})
branch("unique", {"u.txt": "u\n"}); branch("half", {"p.txt": "p\n"}, {"half.txt": "h\n"}); branch("undone", {"z.txt": "z\n"}, {"z2.txt": "2\n"})
g("rm", "-q", "z.txt", "z2.txt"); g("commit", "-q", "-m", "undo")
branch("binary", {"x.bin": b"\0\1\2"}); branch("space", {"a.txt": text.replace("line 5\n", "  line 5\n")})
branch("gave-up", {"s.txt": "1\n"}, {"notes.md": "the only copy\n"}); g("rm", "-q", "notes.md"); g("commit", "-q", "-m", "notes out"); commit({"s.txt": "1\n2\n"})
branch("tried", {"s.txt": "1\n2\n"}, {"b.txt": text + "an idea\n"}, {"b.txt": text})
branch("atlas"); branch("held"); branch("ruled"); branch("open-pr"); branch("pr-base"); branch("ws-base"); branch("lab/live"); branch("fresh")
branch("odd#name%1"); branch("moves"); branch("comes-into-use"); branch("pinned/x"); branch("late-unique")
g("checkout", "-q", "--orphan", "stranger"); g("rm", "-rfq", "."); commit({"other.txt": "o\n"})
g("checkout", "-q", "main"); g("merge", "-q", "--no-ff", "-m", "merge", "merged")
g("merge", "-q", "--squash", "squashed"); g("commit", "-q", "-m", "s")
g("merge", "-q", "--squash", "squashed-then-changed"); g("commit", "-q", "-m", "t"); commit({"t.txt": "9\n"})
commit({"p.txt": "p\n"}); commit({"q.txt": "q\n"}); commit({"p.txt": "p2\n"}); commit({"q.txt": "q2\n"})
commit({"x.bin": b"\0\1\3"}); commit({"a.txt": text.replace("line 5\n", "line 5 \n")})
for slug in IDS:
    subprocess.run(["git", "clone", "-q", "--bare", str(work), str(GH / f"{slug}.git")], check=True)
bare = GH / f"{CDE}.git"


def remote(*a, repo=bare):
    return subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True, env=GITENV).stdout.strip()


def world(slug=CDE, **more):
    b = f"/repos/{slug}"
    now = {f"{b}/activity?ref=refs/heads/fresh&": [{"timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}],
           f"{b}/activity": [{"timestamp": "2026-01-01T00:00:00Z"}], f"{b}/branches?protected=true": [{"name": "held"}],
           f"{b}/pulls?state=open": [{"number": 7, "head": {"ref": "open-pr", "repo": {"id": IDS[slug]}}, "base": {"ref": "pr-base"}},
                                     {"number": 8, "head": {"ref": "moves", "repo": {"id": 1}}, "base": {"ref": "main"}}],
           f"{b}/rules/branches/ruled": [{"type": "deletion"}], f"{b}/rules/branches/": []}
    now.update(more.pop("over", {}))
    now[b] = {"id": IDS[slug], "default_branch": "main", **more}           # last: it is the prefix of the others
    (T / "world.json").write_text(json.dumps(now))


world()
ws = ROOT / "state/gateway/workspaces"
(ws / "live.json").write_text(json.dumps({"ws": "live", "branch": "lab/live", "base": "ws-base", "kind": "research"}))
(ws / "old.json").write_text(json.dumps({"ws": "old", "branch": "merged", "kind": "research", "retired_at": 1}))
(ws / "rel.json").write_text(json.dumps({"ws": "rel", "branch": "moves", "kind": "release"}))
r = tidy("branches", "cascade", "claude:1")
seen = {x["branch"]: (x["verdict"], x["why"]) for x in r["branches"]}
for name, verdict, why in (
        ("main", "protected", ""), ("atlas", "protected", "policy"), ("held", "protected", "GitHub protects"), ("ruled", "protected", "deletion"),
        ("open-pr", "in use", "pull request 7"), ("pr-base", "in use", "pull request 7"), ("lab/live", "in use", "workspace live"),
        ("ws-base", "in use", "workspace live"), ("fresh", "in use", "last day"), ("merged", "integrated", "contains its tip"),
        ("squashed", "integrated", "changes nothing"), ("squashed-then-changed", "integrated", "whole change is commit"),
        ("picked", "integrated", "another commit"), ("unique", "unique work", "1 commit"), ("half", "unique work", "2 commits"),
        ("undone", "unique work", "undo each other"),
        ("gave-up", "unique work", "for a time in notes.md"), ("tried", "unique work", "for a time in b.txt"), ("binary", "unique work", ""), ("space", "unique work", ""),
        ("stranger", "unique work", "no history in common"), ("moves", "integrated", ""), ("odd#name%1", "integrated", "")):
    check(seen[name][0] == verdict and why in seen[name][1], f"inventory: {name} is {verdict}", seen[name])
check(all(len(x["tip"]) == 40 and x["age_days"] == 0 for x in r["branches"]), "inventory: each has its tip and age", r["branches"][:2])
check(r["main"] == g("rev-parse", "main") and set(r["would_delete"]) == {b for b, v in seen.items() if v[0] == "integrated"},
      "the plan holds the integrated branches and no other", r.get("would_delete"))
plan = T / "state/plans" / f"{r['plan']}.json"
check(plan.stat().st_mode & 0o777 == 0o600 and json.loads(plan.read_text())["connection"] == "claude:1", "a plan is a private file naming its connection")
before = remote("for-each-ref")
refused(tidy("branches-apply", r["plan"], "chatgpt:2"), "another connection", "another connection cannot use the plan")
check(plan.exists() and remote("for-each-ref") == before, "and neither spends it nor deletes anything")
old = json.loads(plan.read_text()); plan.write_text(json.dumps({**old, "at": time.time() - 1801}))
refused(tidy("branches-apply", r["plan"], "claude:1"), "older than 30 minutes", "a plan runs out after 30 minutes")
for bad in ("../../x", "disk-20260101T000000Z-00000000", "branches-cascade-20260101T000000Z-00000000"):
    check(not tidy("branches-apply", bad, "claude:1")["ok"], f"no plan, no deletion: {bad}")
r = tidy("branches", "cascade", "claude:1", "merged", "squashed", "moves", "comes-into-use", "odd#name%1", "unique", "nowhere", "late-unique")
check(r["no_such_branch"] == ["nowhere"] and [x["branch"] for x in r["not_deletable"]] == ["unique"], "named branches: those that cannot go are said", r)
# between the preview and the act: one moves, one comes into use, one is gone already
moved = remote("rev-parse", "unique"); remote("update-ref", "refs/heads/moves", moved); remote("update-ref", "-d", "refs/heads/late-unique")
(ws / "new.json").write_text(json.dumps({"ws": "new", "branch": "comes-into-use", "kind": "research"}))
a = tidy("branches-apply", r["plan"], "claude:1")
why = {x["branch"]: x["why"] for x in a["refused"]}
check(sorted(x["branch"] for x in a["deleted"]) == ["merged", "odd#name%1", "squashed"] and not remote("rev-parse", "-q", "--verify", "refs/heads/merged"),
      "the plan's branches are deleted on the remote", a)
check("moved to" in why["moves"] and "workspace new" in why["comes-into-use"] and "already gone" in why["late-unique"] and remote("rev-parse", "moves") == moved,
      "one that moved, came into use or is gone since is refused, each with its reason", why)
check(not tidy("branches-apply", r["plan"], "claude:1")["ok"], "a plan works once")
log = [json.loads(x) for x in (T / "tidy.log").read_text().splitlines()]
check(any(x["did"] == "branch deleted" and x["branch"] == "merged" and x["by"] == "claude:1" and len(x["tip"]) == 40 for x in log), "each deletion is recorded with its tip and who asked")
# the lease itself: the branch moves after the last look, just before the push reaches GitHub
r = tidy("branches", "cascade", "claude:1", "picked")
hook = bare / "hooks/pre-receive"; hook.write_text("#!/bin/sh\nexit 1\n"); hook.chmod(0o755)
a = tidy("branches-apply", r["plan"], "claude:1")
check(not a["deleted"] and "did not delete" in a["refused"][0]["why"] and remote("rev-parse", "picked"), "a deletion GitHub refuses is reported, not forced", a)
hook.unlink()
asked = [json.loads(x) for x in (T / "asked").read_text().splitlines()]
check(all(p == {"contents": "write"} or "write" not in p.values() for _, _, p in asked) and {i for _, i, _ in asked} == {IDS[CDE]}, "a look asks GitHub for reading only; a deletion for one repository's contents")
src = (SERVER / "sbin/cascade-tidy").read_text()
check("--force-with-lease={ref}:{tip}" in src and '"--force"' not in src, "a push names the exact tip and never plain force")
world(id=5)
refused(tidy("branches", "cascade", "claude:1"), "not 1511627819", "a repository with another numeric id is not touched")
world(default_branch="trunk"); refused(tidy("branches", "cascade", "claude:1"), "default branch", "nor one whose main is another")
world(over={f"/repos/{CDE}/rules/branches/": {"refuse": "GitHub: 502", "code": 502}})
refused(tidy("branches", "cascade", "claude:1"), "502", "rules that cannot be read stop it")
world(); (ws / "bad.json").write_text("{"); refused(tidy("branches", "cascade", "claude:1"), "cannot be read", "a workspace record that cannot be read stops it")
(ws / "bad.json").unlink()
world(SCHED, over={f"/repos/{SCHED}/rules/branches/": {"refuse": "GitHub: 403 Upgrade to GitHub Pro or make this repository public to enable this feature.", "code": 403}})
r = tidy("branches", "scheduler", "claude:1"); seen = {x["branch"]: x["verdict"] for x in r["branches"]}
check(r["ok"] and seen["merged"] == "integrated" and seen["pinned/x"] == "release", "the private repository, which can have no rules, is read; its release branch is kept", r)
world(CASCADE); r = tidy("branches", "cascade-publication", "claude:1"); seen = {x["branch"]: x["verdict"] for x in r["branches"]}
check(seen["moves"] == "in use" and seen["lab/live"] == "integrated", "the published repository counts release workspaces as use", seen)
for bad in ("other", "--all", "../x"):
    check(not tidy("branches", bad, "claude:1")["ok"], f"no other repository: {bad}")

# ---- diagnostics
SECRETS = ["cgw_t0123abcd_abcdefghijkl", "crt_abcdefghijklmnop", "ghs_abcdefghijklmnop1234", "ghp_abcdefghijklmnop1234", "github_pat_11ABCDEFG0123456789",
           "ABCD-EFGH-JKLM", "hunter2pass", "MIIEvQIBADANBgkqh", "topsecretbearer", "AGE-SECRET-KEY-1QQQQQQQQ", "dXNlcjpwYXNz", "sess10nvalue", "0therc00kie", "correct horse", "sk-ant-api03-abcdefghij", "eyJhbGciOiJI.eyJzdWIiOiIx.c2ln", "s3cr3tvalue"]


def journal(*lines, who="cascade"):
    (T / "journal").write_text("".join(json.dumps({"__REALTIME_TIMESTAMP": "1790000000000000", "SYSLOG_IDENTIFIER": w, "MESSAGE": m}) + "\n"
                                       for w, m in ((x if isinstance(x, tuple) else (who, x)) for x in lines)))


leaky = ['{"Authorization": "Basic dXNlcjpwYXNz", "x": 1}', "'Proxy-Authorization': 'Digest username=dXNlcjpwYXNz, uri=dXNlcjpwYXNz'",
         "Cookie: a=sess10nvalue; b=0therc00kie", '"set-cookie": "a=sess10nvalue; Path=/; b=0therc00kie"', "login with password hunter2pass", "the passphrase is hunter2pass",
         '"password": "correct horse"', "key sk-ant-api03-abcdefghij used", f"token {SECRETS[0]} and {SECRETS[1]}", f"push {SECRETS[2]} {SECRETS[3]} {SECRETS[4]}", f"code {SECRETS[5]}", f"clone https://bob:{SECRETS[6]}@github.com/x.git",
         f"-----BEGIN RSA PRIVATE KEY-----\n{SECRETS[7]}\n-----END RSA PRIVATE KEY-----", "-----BEGIN PRIVATE KEY-----", SECRETS[7], "-----END PRIVATE KEY-----",
         f"Authorization: Bearer {SECRETS[8]}", f"authorization=Basic {SECRETS[8]}", SECRETS[9], SECRETS[-2], f"PASSWORD='{SECRETS[-1]}' client_secret={SECRETS[-1]}",
         f"GET /x?code={SECRETS[-1]}", "an ordinary line about commit " + "a1" * 20]
journal(*leaky); r = tidy("diagnose", "cascade-corpus-refresh", "50"); shown = json.dumps(r)
check(not [s for s in SECRETS if s in shown] and "an ordinary line about commit " + "a1" * 20 in shown, "credentials of every kind are taken out, and ordinary lines stay", [s for s in SECRETS if s in shown])
case = "The patient told the magistrate that the bridge had been closed"
journal('INFO:     127.0.0.1:1234 - "GET /oauth/authorize?state=abc123&code=zzz HTTP/1.1" 200 OK', 'bank "POST /open HTTP/1.1" 200 -', "Traceback (most recent call last):",
        '  File "/opt/cascade/bank/x.py", line 12, in open_case', f"    raise ValueError('{case}')", f"ValueError: {case}", f"KeyError: '{case}'", case,
        f"library: {case}", ("sudo", f"cascade-gw : COMMAND=/usr/local/sbin/cascade-job {case}"), ("systemd", "Started cascade-bank.service"))
for unit in ("cascade-gateway", "cascade-bank", "cascade-research", "cascade-library", "cascade-lessons"):
    r = tidy("diagnose", unit); shown = json.dumps(r)
    check("bridge" not in shown and "abc123" not in shown and "127.0.0.1:1234" not in shown, f"{unit}: no case text, query or address is shown", shown)
check("ValueError (its message is withheld)" in shown and "line 12, in open_case" in shown and "POST /open" in shown and "Started cascade-bank" in shown and r["withheld_lines"] == 4,
      "what was asked, where an error arose and its kind are shown, and what is left out is counted", r)
for unit in ("dhp-office", "dhp-office-db", "caddy", "cascade-alerts"):
    journal("sign in at https://scheduler.example/magic/abcdef"); r = tidy("diagnose", unit)
    check(r["ok"] and r["log"] is None and "magic" not in json.dumps(r) and r["state"], f"{unit}: its state only", r)
journal("[cascade-backup] pushed", f"unpublished-file-name {case}", "fatal: could not read"); r = tidy("diagnose", "cascade-backup")
check(len(r["log"]) == 2 and r["withheld_lines"] == 1, "the backup shows its own lines and its tools' errors", r)
# the same rules for what cascade-ops shows: the backup's journal in ops_health, and the end of an operation's log
import importlib.machinery, importlib.util  # noqa: E401,E402
os.environ.update({k: v for k, v in SECRET_ENV.items() if k != "PATH"}, PATH=f"{BIN}:{os.environ['PATH']}")
loader = importlib.machinery.SourceFileLoader("ops_code", str(SBIN / "cascade-ops"))
O = importlib.util.module_from_spec(importlib.util.spec_from_loader("ops_code", loader)); loader.exec_module(O)
O.TIDY, O.TEST = str(SERVER / "sbin/cascade-tidy"), False
journal("[cascade-backup] pushed", f"unpublished-file-name {case}", f"fatal: Authentication failed for 'https://bob:{SECRETS[6]}@github.com/x.git'", f"error: password {SECRETS[6]}")
r = O.unit_last_run("cascade-backup.service"); text_ = json.dumps(r)
check(len(r["journal_tail"]) == 3 and r["withheld_lines"] == 1 and SECRETS[6] not in text_ and "bridge" not in text_ and "Authentication failed" in text_ and r["result"] == "success", "ops_health shows a backup's journal by the same rules", r)
O.TEST = True


def status_of(kind, *lines):
    name = f"{kind}-20260101T000000Z-bbbbbb"
    (T / "ops" / f"{name}.json").write_text(json.dumps({"op": name, "kind": kind, "state": "done", "argv": []})); (T / "ops" / f"{name}.log").write_text("\n".join(lines))
    q = subprocess.run([sys.executable, "-I", str(SBIN / "cascade-ops"), "status", name], capture_output=True, text=True, env={**SECRET_ENV, "CASCADE_OPS_TIDY": O.TIDY, "CASCADE_OPS_DRILL_JSON": str(T / "none")})
    (T / "ops" / f"{name}.json").unlink(); return json.loads(q.stdout)["log_tail"]


t = status_of("backup", "[cascade-backup] drill", case, f"error: token={SECRETS[6]}"); check(t == ["[cascade-backup] drill", "error: token=[withheld]"], "and so does ops_status of a drill", t)
t = status_of("deploy", "[apply] at x", *leaky); check(t[0] == "[apply] at x" and not [x for x in SECRETS if x in json.dumps(t)], "and of any other operation, without credentials", t)
for bad in (("sshd",), ("cascade-gateway; id",), ("--system",), ("cascade-gateway", "301"), ("cascade-gateway", "-f")):
    check(not tidy("diagnose", *bad)["ok"], f"diagnose refuses {bad}")
r = tidy("diagnose"); check(set(r["units"]) >= {"cascade-gateway", "dhp-office"}, "without a unit, the state of each", r)

# ---- restarts
IDLE = {"running": 0, "queued": 0, "running_by_class": {}, "queued_by_class": {}, "jobs": []}
BUSY = {"running": 1, "queued": 0, "running_by_class": {"research": 1}, "queued_by_class": {}, "jobs": [{"class": "research", "commission": "B070"}]}


def restarts():
    f = T / "systemctl.log"
    n = f.read_text().count("restart cascade-gateway.service") if f.exists() else 0
    f.write_text(""); return n


JOBS.write_text(json.dumps(IDLE)); restarts()
check(tidy("restart", "cascade-gateway", "claude:1", "--check")["ok"] and not restarts(), "asking whether it may restarts nothing")
r = tidy("restart", "cascade-gateway", "claude:1"); check(r["ok"] and r["healthy"] and restarts() == 1, "a restart waits until the service answers", r)
check(json.loads((T / "tidy.log").read_text().splitlines()[-1]) ["by"] == "claude:1", "and records who asked")
Health.ok = False; r = tidy("restart", "cascade-gateway", "claude:1"); refused(r, "does not answer", "one that does not come back is reported"); Health.ok = True; restarts()
JOBS.write_text(json.dumps(BUSY)); r = tidy("restart", "cascade-gateway", "claude:1"); refused(r, "B070", "refused while research jobs run, naming their commissions")
(T / "unit").write_text(UP.replace("=active", "=failed")); check(tidy("restart", "cascade-gateway", "claude:1")["ok"], "but a service that is down interrupts nothing"); restarts()
(T / "unit").write_text(UP); JOBS.write_text(json.dumps(IDLE))
(T / "ops/deploy-20260101T000000Z-aaaaaa.json").write_text(json.dumps({"state": "running"}))
refused(tidy("restart", "cascade-gateway", "claude:1", CASCADE_OPS_TEST_BUSY="1"), "is running", "refused while a deploy or e2e runs"); (T / "ops/deploy-20260101T000000Z-aaaaaa.json").unlink()
for path, why in ((T / "run/cascade-deploy.lock", "deploy lock"), (T / "land/cascade.lock", "landing on cascade")):
    with open(path, "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX); refused(tidy("restart", "cascade-gateway", "claude:1"), why, f"refused while the {why} is held")
(T / "office/upgrade-pending").touch(); refused(tidy("restart", "dhp-office", "claude:1"), "upgrade", "the Scheduler is not restarted in the middle of an upgrade"); (T / "office/upgrade-pending").unlink()
for bad in ("ssh", "caddy", "dhp-office-db", "cascade-gateway.service", "-H"):
    check(not tidy("restart", bad, "claude:1")["ok"], f"no restart of {bad}")
check(not restarts(), "no refusal restarted anything")

# ---- the watch
state = T / "state/watch.json"


def ticks(n):
    for _ in range(n):
        last = tidy("watch")
    return last


state.unlink(missing_ok=True); ticks(1); check(not state.exists() and not restarts(), "a gateway that answers: nothing done or written")
Health.ok = False; ticks(2); check(not restarts(), "two misses are not an outage")
ticks(1); check(restarts() == 1, "the third restarts it, though systemd counts it as running")
ticks(3); check(not restarts(), "the next try waits")
for _ in range(2):
    s = json.loads(state.read_text()); s["tries"] = [t - 400 for t in s["tries"]]; state.write_text(json.dumps(s)); ticks(1)
check(restarts() == 2, "three tries in all")
s = json.loads(state.read_text()); s["tries"] = [t - 400 for t in s["tries"]]; state.write_text(json.dumps(s))
r = ticks(5); check(not restarts() and "stopped trying" in r["alert"], "then it stops and leaves an alert", r)
r = subprocess.run([sys.executable, "-I", str(SBIN / "cascade-ops"), "alerts"], capture_output=True, text=True, env={**SECRET_ENV, "CASCADE_OPS_WATCH": str(state), "CASCADE_OPS_ALERTS": str(T / "alerts.json"), "CASCADE_OPS_DRILL_JSON": str(T / "none")})
check('"gateway-down"' in r.stdout, "which the alert check reports", r.stdout + r.stderr)
Health.ok = True; r = ticks(1); check("alert" not in r and json.loads(state.read_text())["alert"] is None, "the alert goes when the gateway answers", r)
state.unlink(); Health.ok = False
with open(T / "run/cascade-deploy.lock", "a") as f:
    fcntl.flock(f, fcntl.LOCK_EX); ticks(5)
check(not restarts() and not state.exists(), "a deploy in progress is left alone, and its misses are not counted")
(T / "unit").write_text(UP.replace("=active", "=inactive")); ticks(8); check(not restarts(), "a gateway someone stopped is not started")
r = ticks(25); check(not restarts() and "stopped by hand" in r["alert"], "but is reported after half an hour", r)
(T / "unit").write_text(UP); Health.ok = True; state.unlink()

# ---- disk
OLD = time.time() - 40 * 86400


def make(path, when=OLD, size=5000):
    p = ROOT / path if not Path(path).is_absolute() else Path(path)
    p.mkdir(parents=True); (p / "f").write_bytes(b"x" * size); os.utime(p, (when, when)); return p


def when(days):
    return time.strftime("%Y%m%dT%H%M%SZ", time.gmtime(time.time() - days * 86400))


native = ROOT / "scratch/native-check/native-20260101T000000Z-aaaaaa"
for part in ("upper", "merged", "home", "nc"):
    make(native / part)
os.utime(native, (OLD, OLD))
stage, fresh = make("shared/foundations/.stage-x-1"), make("shared/foundations/.stage-y-2", time.time())
keep = [make("shared/foundations/1.0.1"), make("bank/repo"), make("state/evidence/E1"), make("state/gateway/test-history/cascade-1/u"), make("state/gateway/handed-on/x/u"),
        make(T / "office/build.1"), native / "nc", fresh]
hist = make("state/gateway/test-history/e2e-pool-a/u1"); work_dir = make(T / "office/work.abcdefgh"); deb = T / "apt/x.deb"; deb.write_bytes(b"d" * 5000); os.utime(deb, (OLD, OLD))
slot = make(f"workspaces/.retired/e2e-pool-a-{when(9)}"); pin = slot.with_name(slot.name + ".json"); pin.write_text('{"ws": 1}')
real = make("bank/elsewhere"); link = ROOT / "shared/foundations/.stage-link"; link.symlink_to(real)
(T / "office/release").symlink_to(T / "office/build.1")


def retired(name, days=20, published=True, dirty=False, meta=True):
    tree = ROOT / f"workspaces/.retired/{name}-{when(days)}"; (tree / "repo/.lake/build").mkdir(parents=True); (tree / "repo/.lake/build/o").write_bytes(b"o" * 9000)
    gd = ROOT / f"state/gateway/git/{name}.git"; gd.parent.mkdir(exist_ok=True)
    e = {**GITENV, "GIT_DIR": str(gd), "GIT_WORK_TREE": str(tree / "repo")}
    run = lambda *a: subprocess.run(["git", *a], check=True, env=e, capture_output=True)  # noqa: E731
    subprocess.run(["git", "init", "-q", "--bare", str(gd)], check=True, env=GITENV)
    (tree / "repo/A.lean").write_text("a\n"); run("add", "A.lean"); run("commit", "-qm", "a")
    if published:
        run("update-ref", "refs/remotes/origin/main", "HEAD")
    if dirty:
        (tree / "repo/B.lean").write_text("only here\n")
    if meta:
        (ws / f"{name}.json").write_text(json.dumps({"ws": name, "branch": f"lab/{name}", "kind": "research", "retired_at": 1}))
    return tree


done, unpub, dirty, lately, reused = retired("done"), retired("unpub", published=False), retired("dirty", dirty=True), retired("lately", days=2), retired("reused")
(ROOT / "workspaces/reused").mkdir()
r = tidy("disk", "claude:1"); paths = {x["path"] for x in r["largest"]}
want = {str(p) for p in (native / "upper", native / "merged", native / "home", stage, hist, work_dir, deb, slot, done / "repo/.lake/build")}
check(paths == want, "proposed: only what can be made again or belongs to nothing", {"more": paths - want, "less": want - paths})
check(r["groups"] and all(x["comes_back"] for x in r["groups"].values()) and r["would_free_mib"] > 0, "each kind says how it comes back", r["groups"])
check(all(p.exists() for p in map(Path, want)), "a preview deletes nothing")
(stage / "new").write_text("in use again"); (done / "repo/B.lean").write_text("work\n"); shutil.rmtree(hist); hist.symlink_to(real)
with open(T / "run/cascade-deploy.lock", "a") as f:
    fcntl.flock(f, fcntl.LOCK_EX); refused(tidy("disk-apply", r["plan"], "claude:1"), "deploy", "no cleanup beside a deploy")
again = tidy("disk", "claude:1")
want2 = {x["path"] for x in again["largest"]}
check(str(stage) not in want2 and str(done / "repo/.lake/build") not in want2 and str(hist) not in want2, "what changed is no longer proposed", want2)
(work_dir / "more").write_text("x"); a = tidy("disk-apply", again["plan"], "claude:1")
check(a["refused_count"] == 1 and "work.abcdefgh" in a["refused"][0]["path"] and work_dir.exists(), "what changed after the preview is left and reported", a)
check(a["deleted"] == len(want2) - 1 and not slot.exists() and not pin.exists() and not deb.exists() and not (native / "upper").exists(), "the rest is deleted, a retired test workspace with its registration", a)
check(all((p / "f").exists() for p in [*keep, real]) and unpub.exists() and (unpub / "repo/.lake/build/o").exists() and (dirty / "repo/.lake/build/o").exists()
      and (lately / "repo/.lake/build/o").exists() and (reused / "repo/.lake/build/o").exists() and (done / "repo/A.lean").exists(), "nothing else is touched, through links included")
check(not tidy("disk-apply", again["plan"], "claude:1")["ok"], "a disk plan works once too")

# ---- going back (cascade-ops recover)
OPS, SRC, LOG, LIVE = T / "rops", T / "src", T / "deploy.log", T / "live"
(T / "unfit").write_text(""); OPS.mkdir(); (SRC / "CascadeServer/deploy").mkdir(parents=True)
subprocess.run(["git", "init", "-q", "-b", "main", str(SRC)], check=True)


def release(*steps):
    for f in (SRC / "CascadeServer/deploy").iterdir():
        f.unlink()
    for s in ("apply.sh", *steps):
        # apply.sh's part here: to say which release this host cannot take (the real one is deploy_guard_test.py's)
        (SRC / "CascadeServer/deploy" / s).write_text(f'#!/bin/sh\n[ "$1" = --fits ] && {{ grep -q "$2" {T}/unfit && {{ echo "refused: it cannot read the registry" >&2; exit 1; }}; exit 0; }}\necho "$@" >> {T}/applied\n'); (SRC / "CascadeServer/deploy" / s).chmod(0o755)
    e = GITENV
    subprocess.run(["git", "-C", str(SRC), "add", "-A"], check=True, env=e); subprocess.run(["git", "-C", str(SRC), "commit", "-qm", "r", "--allow-empty"], check=True, env=e)
    return subprocess.run(["git", "-C", str(SRC), "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()


one, two, three, four = release("60-a.sh", "65-b.sh"), release("60-a.sh", "65-b.sh"), release("60-a.sh", "65-b.sh", "71-new.sh"), release("60-a.sh", "71-new.sh")


def op(n, commit, kind="deploy", e2e=0, **more):
    rec = {"kind": kind, "state": "done", "outcome": "ok" if e2e == 0 else "e2e failed", "then_e2e": True, "e2e_exit": e2e, "exit": 0, "live": commit, "argv": [], **more}
    (OPS / f"{kind}-2026010{n}T000000Z-aaaaa{n}.json").write_text(json.dumps(rec))


def logged(*rows):
    LOG.write_text("".join(f"t\tby=x\tcommit={c}\tprevious=p\tsteps={s}\tunmerged=-\trollback=-\tresult={r}\n" for c, s, r in rows))


BACK = {"CASCADE_OPS_DIR": str(OPS), "CASCADE_OPS_SRC": str(SRC), "CASCADE_DEPLOYED_FILE": str(LIVE), "CASCADE_DEPLOY_LOG": str(LOG)}


def recover(*a, **env):
    r = subprocess.run([sys.executable, "-I", str(SBIN / "cascade-ops"), "recover", "claude:1", *a], capture_output=True, text=True, env={
        **SECRET_ENV, **BACK, **env})
    return json.loads(r.stdout.strip().splitlines()[-1])


r = recover("cascade"); check(r["ok"] and r["possible"] is False, "with nothing recorded there is no way back, and it says so", r)
LIVE.write_text(four + "\n"); op(1, one); op(2, two); op(3, three, e2e=1); op(4, four)
logged((one, "all", "started"), (one, "all", "ok"), (two, "60 65", "started"), (two, "60 65", "ok"), (three, "71", "started"), (three, "71", "ok"),
       (three, "60", "refused: x"), (four, "60", "started"), (four, "60", "ok"))
r = recover("cascade")
check(r["possible"] and r["target"] == two and r["live"] == four, "the target is the last release that passed its checks, not the last one", r)
check(r["steps"] == ["60"] and r["steps_not_run"] == ["71"], "with the steps run since, those it has", r)
for other in (one, three, four):
    refused(recover("cascade", other), "the release to go back to is", "no other release can be named")
JOBS.write_text(json.dumps(BUSY)); refused(recover("cascade", two), "deploy guard", "research jobs hold it back as they do a deploy"); JOBS.write_text(json.dumps(IDLE))
r = recover("cascade", two); rec = json.loads((OPS / f"{r['op']}.json").read_text())
check(rec["argv"][1:] == ["--by", "claude:1 via gateway", "--rollback", "to the last release that passed its checks", two, "60"] and rec["then_e2e"] and rec["back"] == {"live": four, "target": two, "steps": ["60"]},
      "it goes through apply.sh with its refusals, then e2e", rec)
(OPS / f"{r['op']}.json").unlink()
for bad in (("other",), ("cascade", "main"), ("cascade", two, "--force"), ("cascade", two, "--unmerged")):
    check(not recover(*bad)["ok"], f"recover refuses {bad}")
n = len(list(OPS.iterdir()))
for bad in (("branches", "x", "a sentence"), ("branches", "x", "cascade", "a sentence"), ("branches", "x", "cascade", "--all"), ("branches-delete", "x", "a plan"),
            ("disk-cleanup", "x", "../../etc"), ("restart", "x", "a sentence"), ("restart", "x", "--check"), ("disk", "x y")):
    q = subprocess.run([sys.executable, "-I", str(SBIN / "cascade-ops"), *bad], capture_output=True, text=True, env={**SECRET_ENV, "CASCADE_OPS_DIR": str(OPS), "CASCADE_OPS_TIDY": "/bin/true"})
    check(q.returncode and len(list(OPS.iterdir())) == n, f"cascade-ops records nothing for {bad}", q.stdout + q.stderr)
# a release this host cannot take is not offered, and an older one that it can is
(T / "unfit").write_text(two); r = recover("cascade"); check(r["target"] == one, "a release apply.sh would refuse is passed over", r)
(T / "unfit").write_text(two + one); r = recover("cascade"); check(r["possible"] is False and "cannot read the registry" in r["why"], "and with none left the preview says why", r); (T / "unfit").write_text("")


def run_waiting(meanwhile, *how):
    """A way back asked for with when_idle; what happens before its turn; then its turn."""
    (T / "applied").unlink(missing_ok=True); r = recover("cascade", two, "--when-idle"); meanwhile()
    subprocess.run([sys.executable, "-I", str(SBIN / "cascade-ops"), "_run", r["op"]], capture_output=True, env={**SECRET_ENV, **BACK})
    rec = json.loads((OPS / f"{r['op']}.json").read_text()); (OPS / f"{r['op']}.json").unlink()
    return rec, (T / "applied").read_text() if (T / "applied").exists() else ""


rec, ran = run_waiting(lambda: None); check(two in ran and rec["outcome"] != "stopped", "going back runs when its turn comes and nothing has changed", (rec, ran))
kept_log = LOG.read_text()
def deployed_meanwhile():  # noqa: E302
    with open(LOG, "a") as f:
        f.write("".join(f"t\tby=y\tcommit={five}\tprevious=p\tsteps=60\tunmerged=-\trollback=-\tresult={x}\n" for x in ("started", "ok")))
    LIVE.write_text(five + "\n")
five = release("60-a.sh", "71-new.sh")
rec, ran = run_waiting(deployed_meanwhile); check(not ran and rec["outcome"].startswith("stopped") and rec["state"] == "done", "but not over a deploy that came first", (rec, ran))
LOG.write_text(kept_log); LIVE.write_text(four + "\n")
# one damaged record
for text_ in ("{", "[]", ""):
    (OPS / "deploy-20260108T000000Z-aaaaa8.json").write_text(text_); r = recover("cascade")
    q = {c: subprocess.run([sys.executable, "-I", str(SBIN / "cascade-ops"), *c.split()], capture_output=True, text=True, env={**SECRET_ENV, **BACK}) for c in
         ("status", "status deploy-20260108T000000Z-aaaaa8", f"deploy x {four} 71", "backup-drill x", "native-check x 1.0.1+lean4.36.0", f"scheduler-deploy x {four}")}
    check(r.get("target") == two and all(x.returncode == 0 for x in q.values()), f"a damaged operation record ({text_!r}) stops nothing", {c: x.stdout + x.stderr[-300:] for c, x in q.items() if x.returncode})
    for f in OPS.glob("*.json"):
        if json.loads(f.read_text() or "null") if f.name[-11:] != "aaaaa8.json" else True:
            f.unlink() if f.name[-11:-5] not in ("aaaaa1", "aaaaa2", "aaaaa3", "aaaaa4") else None
(T / "ops/e2e-20260101T000000Z-cccccc.json").write_text("{"); refused(tidy("restart", "cascade-gateway", "claude:1", CASCADE_OPS_TEST_BUSY="1"), "is running", "one whose unit still runs counts as running")
Health.ok = False; r = ticks(3); check(restarts() == 1, "and does not stop the watch", r); Health.ok = True; (T / "ops/e2e-20260101T000000Z-cccccc.json").unlink(); state.unlink()
# a deploy that fails: the record of what is live still names the release before it, which passed no end-to-end test
three_live = [(two, "all", "started"), (two, "all", "ok"), (three, "71", "started"), (three, "71", "ok")]
LIVE.write_text(three + "\n"); logged(*three_live, (four, "60 71", "started"), (four, "60 71", "failed (step 71-new)"))
(OPS / "deploy-20260104T000000Z-aaaaa4.json").unlink()
r = recover("cascade"); check(r["target"] == three and r["live"] == four and r["failed_deploy"] and r["steps"] == ["60", "71"], "after a failed deploy, the way back is the release that was whole before it", r)
logged(*three_live, (four, "60", "refused: not merged")); r = recover("cascade"); check(r["target"] == two and r["live"] == three, "a refused deploy changed nothing", r)
LOG.write_text(LOG.read_text() + f"t\tby=x\tcommit={two}\tprevious=p\tsteps=60\tunmerged=-\trollback=why\tresult=started\nt\tby=x\tcommit={two}\tprevious=p\tsteps=60\tunmerged=-\trollback=why\tresult=failed (step 60-a)\n")
r = recover("cascade"); check(r["target"] == two and r["failed_deploy"], "going back that failed can be tried again", r)
code = (SBIN / "cascade-ops").read_text()
check("--rollback" not in code[code.index("def _run("):], "nothing goes back to a whole release by itself")

# ---- the gateway a deploy replaces (deploy/gateway_swap.sh)
OPT, UNITS_DIR = T / "opt", T / "units"
UNITS_DIR.mkdir()
(BIN / "curl").write_text(f'#!/bin/sh\n[ "$(cat {T}/serving)" = good ] || [ -f {T}/always ]\n'); (BIN / "sudo").write_text("#!/bin/sh\nexit 1\n")
(BIN / "systemctl").write_text(f"#!/bin/sh\necho \"$@\" >> {T}/systemctl.log\ncase \"$1\" in restart) cat {OPT}/gateway/app {OPT}/venv/lib > {T}/both; if grep -q bad {T}/both; then echo bad; else echo good; fi > {T}/serving;; esac\n")
for f in ("curl", "sudo", "systemctl"):
    (BIN / f).chmod(0o755)


def installed():
    return {k: (OPT / k).read_text() for k in ("gateway/app", "gateway/COMMIT", "gateway/requirements.txt", "venv/lib")} | {"unit": (UNITS_DIR / "cascade-gateway.service").read_text()}


def swap(app, needs="one", lib="one", between="", unit="new unit", fresh=True):
    """A deploy of a gateway: what step 60 does, with its own functions."""
    if fresh:
        shutil.rmtree(OPT, ignore_errors=True); (OPT / "gateway").mkdir(parents=True); (OPT / "venv").mkdir()
        for k, v in {"gateway/app": "good old", "gateway/COMMIT": "old", "gateway/requirements.txt": "one", "gateway/only-old": "x", "venv/lib": "one"}.items():
            (OPT / k).write_text(v)
        (UNITS_DIR / "cascade-gateway.service").write_text("old unit"); (T / "serving").write_text("good")
    (T / "requirements").write_text(needs); restarts()
    script = f""". {SERVER}/deploy/lib.sh; . {SERVER}/deploy/gateway_swap.sh
gateway_keep {T}/requirements
printf %s "{lib}" > {OPT}/venv/lib
printf %s "{app}" > {OPT}/gateway/app; printf %s new > {OPT}/gateway/COMMIT; cp {T}/requirements {OPT}/gateway/requirements.txt; rm -f {OPT}/gateway/only-old
printf %s "{unit}" > {UNITS_DIR}/cascade-gateway.service
{between}
gateway_start
echo later steps"""
    r = subprocess.run(["bash", "-c", script], capture_output=True, text=True, env={**SECRET_ENV, "PATH": f"{BIN}:{os.environ['PATH']}", "CASCADE_OPT": str(OPT), "CASCADE_ROOT": str(ROOT),
                       "CASCADE_SYSTEMD_DIR": str(UNITS_DIR), "CASCADE_GATEWAY_SECS": "1", "CASCADE_GATEWAY_PAUSE": "0.1"})
    return r, installed(), (T / "systemctl.log").read_text().count("restart cascade-gateway")


OLD_ONE = {"gateway/app": "good old", "gateway/COMMIT": "old", "gateway/requirements.txt": "one", "venv/lib": "one", "unit": "old unit"}
q, now, n = swap("good new", needs="two", lib="two")
check(q.returncode == 0 and "later steps" in q.stdout and now["gateway/app"] == "good new" and now["venv/lib"] == "two" and n == 1 and not (OPT / "gateway.kept").exists(), "a new gateway that answers is kept", (q, now))
q, now, n = swap("bad new")
check(q.returncode and "later steps" not in q.stdout and now == OLD_ONE and (OPT / "gateway/only-old").exists() and n == 2 and (T / "serving").read_text().strip() == "good" and "ERROR" in q.stdout and "putting back old" in q.stdout,
      "one that does not answer is replaced by the one before it, running, and the step fails", (q, now, n))
q, now, n = swap("good new", needs="two", lib="bad"); check(q.returncode and now == OLD_ONE and (T / "serving").read_text().strip() == "good", "with the Python packages it had", (q, now))
q, now, n = swap("good new", between="false"); check(q.returncode and now == OLD_ONE and n == 0, "a step that fails before the restart puts the files back and interrupts nothing", (q, now, n))
q, now, n = swap("bad new", between="trap - EXIT; exit 9"); check(now["gateway/app"] == "bad new" and (OPT / "gateway.kept").exists(), "(a run cut short leaves what it replaced)", now)
q, now, n = swap("bad newer", needs="two", lib="bad", fresh=False); check(q.returncode and now == OLD_ONE, "and the next failure goes back to that one, the last that answered", (q, now))
step = (SERVER / "deploy/60-services.sh").read_text()
check(0 < step.index("gateway_keep ") < step.index("pip\" install") < step.index('"$CASCADE_OPT/gateway/"\n') < step.index("cascade-gateway.service\" \"$F/cascade-bank") < step.index("\ngateway_start") and "restart cascade-gateway" not in step,
      "step 60 keeps it before it touches anything of the gateway, and starts the new one through this")

# ---- the bank is restarted when it does not run what is installed (step 60's own lines)
BANK = OPT / "bank/cascade_bank_service.py"
BANK.parent.mkdir(parents=True, exist_ok=True); (T / "bank-root/wd").mkdir(parents=True); (T / "bank-root/wd/LEDGER.json").write_text("{}"); (T / "bank.started").unlink(missing_ok=True)
lines = step[step.index("bank_sum() {"):step.index('log "code: gateway')] + step[step.index("BANK_STARTED="):step.index("gateway_jobs_note\n")]


def bank_step():
    """How often one run of the step restarts the bank."""
    restarts()
    q = subprocess.run(["bash", "-c", f". {SERVER}/deploy/lib.sh\n{lines}"], capture_output=True, text=True, env={**SECRET_ENV, "PATH": f"{BIN}:{os.environ['PATH']}", "CASCADE_OPT": str(OPT),
                       "CASCADE_BANK_ROOT": str(T / "bank-root"), "CASCADE_BANK_STARTED": str(T / "bank.started")})
    check(q.returncode == 0, "(the bank's lines of step 60 run)", q)
    return (T / "systemctl.log").read_text().count("restart cascade-bank")


BANK.write_text("old"); bank_step()
check(bank_step() == 0, "a deploy that leaves the bank's code as it is leaves the bank running")
BANK.write_text("new")                                       # installed by a deploy that then failed, before it reached these lines
check(bank_step() == 1, "a deploy after one that was cut short restarts the bank, though it changes no file itself")
check(bank_step() == 0, "and once")
(T / "bank.started").unlink(); check(bank_step() == 1, "with no note of what it was started from, it is restarted")

shutil.rmtree(T)
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
