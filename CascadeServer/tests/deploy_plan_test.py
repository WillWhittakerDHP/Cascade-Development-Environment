#!/usr/bin/env python3
"""Deploy plans: what plan.py reads from a log, a repository and installed files, and when cascade-ops applies one.
Everything runs on repositories and files in a throwaway directory; no root, no systemd, nothing of the server."""
import json, os, re, subprocess, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
DEPLOY, OPS = "CascadeServer/deploy", REPO / "CascadeServer/sbin/cascade-ops"
failed = 0


def ok(good, what, seen=""):
    global failed
    failed += not good
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {str(seen)[:1500]}"))


# ---- steps.json is about this repository
M = json.loads((REPO / DEPLOY / "steps.json").read_text())
named = [*M["shared"], *M["checkout"], *M["corpus"], *M["none"],
         *(p.partition("#")[0] for v in M["steps"].values() for p in [*v.get("inputs", []), *v.get("installs", {})])]
under = lambda p, x: p.startswith(x) if x.endswith("/") else p == x  # noqa: E731
files = [f for f in subprocess.check_output(["git", "-C", str(REPO), "ls-files", "-co", "--exclude-standard", "-z"], text=True).split("\0") if f]
own = lambda f: re.match(rf"{DEPLOY}/(\d\d)[-.]", f)  # noqa: E731
lost = [f for f in files if not any(under(f, x) for x in named) and not (own(f) and own(f)[1] in M["steps"])]
ok(not lost, "every file of the repository has a place in steps.json", lost[:10])
ok(not [x for x in named if not any(under(f, x) for f in files)], "and steps.json names nothing that is gone", [x for x in named if not any(under(f, x) for f in files)])
scripts = {own(f)[1]: (REPO / f).read_text() for f in files if own(f)}
ok(set(scripts) == set(M["steps"]), "each step has a script and each script a step", set(scripts) ^ set(M["steps"]))
ok(set(M["order"]) == {s for s, v in M["steps"].items() if "by_decision" not in v}, "every step not run by decision has its turn")
dirs = {"$SERVER_DIR": "CascadeServer", "$REPO_DIR": "", "$DEPLOY_DIR": DEPLOY, "$REPO": "", "$F": DEPLOY + "/files"}
for s, text in scripts.items():
    takes = [*M["steps"][s].get("inputs", []), *M["steps"][s].get("installs", {}), *M["shared"], *M["checkout"]]
    used = {f"{dirs[v]}/{p}".strip("/") for v, p in re.findall(r"(\$(?:SERVER_DIR|REPO_DIR|DEPLOY_DIR|REPO|F))/([\w./-]+\w)", re.sub(r"(?m)^\s*#.*", "", text))}
    miss = [u for u in used if u in files and not any(under(u, t.partition("#")[0]) for t in takes)]
    ok(not miss, f"step {s}: the files its script names are its inputs", miss)
src = OPS.read_text()
ok(set(re.findall(r'"(\d\d)"', re.search(r"RESTART_STEPS = (.*)", src)[1])) == {s for s, v in M["steps"].items() if v.get("restarts")},
   "the deploy guard and steps.json agree on the steps that restart services")
e2e = (REPO / "CascadeServer/tests/e2e.sh").read_text()
steps = set(re.findall(r'"(\w+)"', re.search(r"E2E_STEPS = \((.*?)\)", src, re.S)[1]))
ok(steps == set(re.findall(r"(?m)^([a-z]+)\)$", e2e)), "ops_e2e offers the steps e2e.sh has", steps ^ set(re.findall(r"(?m)^([a-z]+)\)$", e2e)))

with tempfile.TemporaryDirectory() as d:
    T = Path(d); src, root, log, deployed = T / "src", T / "root", T / "deploy.log", T / "deployed"
    genv = {"PATH": os.environ["PATH"], "HOME": d, "GIT_CONFIG_COUNT": "3", "GIT_CONFIG_KEY_0": "safe.directory", "GIT_CONFIG_VALUE_0": "*",
            "GIT_CONFIG_KEY_1": "user.name", "GIT_CONFIG_VALUE_1": "t", "GIT_CONFIG_KEY_2": "user.email", "GIT_CONFIG_VALUE_2": "t@example.invalid"}

    def git(*a, at=src):
        return subprocess.run(["git", "-C", str(at), *a], check=True, capture_output=True, text=True, env=genv).stdout.strip()

    def write(**kw):
        for p, text in kw.pop("files", {}).items():
            (src / p).parent.mkdir(parents=True, exist_ok=True); (src / p).write_text(text)

    def commit(files):
        """A commit on main, at the origin; the checkout stays where it was, as on the server"""
        at = git("rev-parse", "HEAD") if (src / ".git/refs/heads/main").exists() else None
        if at:
            git("checkout", "-q", "main")
        write(files=files); git("add", "-A"); git("commit", "-qm", "x", "--allow-empty")
        new = git("rev-parse", "HEAD")
        if at:
            git("push", "-q", "origin", "main"); git("checkout", "-q", "--detach", at)
        return new

    subprocess.run(["git", "init", "-q", "-b", "main", str(src)], check=True, env=genv)
    installs = {s: p for v in M["steps"].values() for s, p in v.get("installs", {}).items()}
    first = {p + ("x.py" if p.endswith("/") else ""): f"{p} one\n" for p in installs}
    first |= {f"{DEPLOY}/{n}-x.sh": "true\n" for n in [*M["order"], "47"]}
    first |= {f"{DEPLOY}/{n}": (REPO / DEPLOY / n).read_text() for n in ("steps.json", "plan.py", "apply.sh")}
    first |= {"VERSIONS.json": json.dumps({"toolchains": {"a": 1}, "cascade": {"builds": {}, "active_release": "1"}, "lab": 1}),
              "CascadeServer/research/cascade_research_service.py": "REGISTRY.json one\n", "CascadeServer/gateway/cascade_gateway/access.py": "one\n", f"{DEPLOY}/lib.sh": "one\n", "README.md": "one\n"}
    A = commit(first)
    origin = T / "origin.git"
    subprocess.run(["git", "clone", "-q", "--bare", str(src), str(origin)], check=True, env=genv)
    git("remote", "add", "origin", str(origin)); git("fetch", "-q", "origin"); git("checkout", "-q", "--detach", A)

    def install(c, *steps):
        for s in steps:
            for p, dst in M["steps"][s].get("installs", {}).items():
                for f in [f for f in git("ls-tree", "-r", "--name-only", c).split("\n") if under(f, p)]:
                    t = Path(str(root) + dst + (f[len(p):] if p.endswith("/") else "")); t.parent.mkdir(parents=True, exist_ok=True)
                    t.write_bytes(subprocess.check_output(["git", "-C", str(src), "show", f"{c}:{f}"], env=genv))

    clock = iter(range(10, 60))

    def ran(c, steps, result="ok", start=True):
        for r in (["started"] if start else []) + ([result] if result else []):
            with log.open("a") as f:
                f.write(f"2026-12-26T00:{next(clock)}:00Z\tby=x\tcommit={c}\tprevious=-\tsteps={steps}\tunmerged=-\trollback=-\tresult={r}\n")

    args = ["--log", str(log), "--deployed", str(deployed), "--root", str(root)]

    def plan(c=None, *a):
        p = subprocess.run([sys.executable, "-I", "-B", str(src / DEPLOY / "plan.py"), *([c] if c else []), *a, *args], capture_output=True, text=True, env=genv)
        return json.loads(p.stdout.strip().splitlines()[-1]) if p.stdout.strip() else {"stderr": p.stderr}

    p = plan(A)
    ok(p["ok"] is False and "nothing to plan from" in p["error"], "without the deploy log there is no plan", p)
    ran(A, "all"); install(A, *M["order"]); deployed.write_text(A + "\n")
    p = plan(A)
    ok(p["steps"] == [] and p["decide"] == [] and p["unverified"] == [] and all(p["state"][s]["state"] == "current" for s in M["order"]),
       "just deployed in full: nothing to do", p)
    same = plan(A)["plan"] == p["plan"]
    ok(same, "the same state gives the same plan")

    B = commit({"README.md": "two\n"})
    p = plan(); ok(p["commit"] == B and p["steps"] == [] and p["plan"] != plan(A)["plan"], "a document needs no deploy", p)
    Cc = commit({"CascadeServer/gateway/x.py": "two\n", "CascadeServer/research/cascade_research_service.py": "REGISTRY.json two\n"})
    p = plan(Cc)
    ok(p["steps"] == ["65", "60"] and p["restarts"] == ["65", "60"] and "CascadeServer/gateway/" not in p["state"]["60"].get("changed", []),
       "a gateway and a service change: the service first", p)
    V = json.loads(first["VERSIONS.json"])
    D = commit({"VERSIONS.json": json.dumps({**V, "lab": 2})})
    ran(Cc, "65 60"); install(Cc, "65", "60"); deployed.write_text(Cc); git("checkout", "-q", "--detach", Cc)
    p = plan(D); ok(p["steps"] == ["70"] and p["from_checkout"] == ["VERSIONS.json"], "a file read from the checkout only: the step that restarts nothing", p)
    E = commit({"VERSIONS.json": json.dumps({**V, "lab": 2, "toolchains": {"a": 2}})})
    p = plan(E); ok(p["steps"] == ["40", "45"], "one value of the register changes: the steps that use that value", p)

    # evidence that is missing or contradicts the log
    ran(E, "40 45 60", "failed (step 45-x.sh)"); git("checkout", "-q", "--detach", E)
    p = plan(E)
    ok(p["steps"] == ["45"] and p["state"]["40"]["state"] == "current" and p["deployed"] == Cc, "a failed deploy: the steps before the failure ran, the one that failed is needed", p)
    ran(E, "70", None)
    ok("no recorded end" in plan(E)["state"]["70"]["why"] and "70" in plan(E)["steps"], "a deploy with no recorded end is not taken as done")
    ran(E, "45 70"); deployed.write_text(E)
    ok(plan(E)["steps"] == [], "until it is")
    unit = Path(str(root) + "/usr/local/sbin/cascade-job"); was = unit.read_bytes(); unit.write_text("edited on the host\n")
    p = plan(E); ok(p["steps"] == ["60"] and p["state"]["60"]["installed_differs"] == ["CascadeServer/sbin/cascade-job"], "an installed file that is not the commit's, whatever the log says", p)
    unit.write_bytes(was)
    ran("f" * 40, "66 52")
    p = plan(E)
    ok(p["steps"] == [] and p["unverified"] == ["52", "66"] and "does not hold" in p["state"]["52"]["why"], "a step last run at a commit that is gone is unverified, not current", p)
    ran(E, "20")
    F = commit({"CascadeServer/library/cascade_library_service.py": "two\n", "CascadeServer/new/tool.py": "x\n", f"{DEPLOY}/lib.sh": "two\n"})
    p = plan(F)
    ok("66" in p["steps"] and "66" not in p["unverified"], "though a change since the next commit that is held makes it needed", p)
    ok({x.get("path") for x in p["decide"]} == {"CascadeServer/new/tool.py", f"{DEPLOY}/lib.sh"}, "a path nobody has placed, and a shared helper, are left to decide", p["decide"])

    # ---- applying one
    env = {**os.environ, **genv, "CASCADE_OPS_TEST": "1", "CASCADE_OPS_DIR": d + "/ops", "CASCADE_OPS_SRC": str(src), "CASCADE_DEPLOYED_FILE": str(deployed),
           "CASCADE_OPS_JOBS_ACTIVE": d + "/jobs.json", "CASCADE_OPS_PLAN_ARGS": json.dumps(args)}
    (T / "jobs.json").write_text(json.dumps({"running": 0, "queued": 0}))

    def ops(*a, **kw):
        r = subprocess.run([sys.executable, "-I", "-B", str(OPS), *a], capture_output=True, text=True, env={**env, **kw})
        return json.loads(r.stdout.strip().splitlines()[-1]) if r.stdout.strip() else {"rc": r.returncode, "stderr": r.stderr}

    def record(op):
        return json.loads((T / "ops" / f"{op}.json").read_text())
    p = ops("deploy-plan", F)
    r = ops("deploy", "x", F, "--plan", p["plan"])
    ok(r["ok"] is False and "CascadeServer/new/tool.py" in r["error"], "a plan with something to decide is not applied as it stands", r)
    r = ops("deploy", "x", F, "--plan", p["plan"], "66")
    ok(r["ok"] and r["steps"] == ["66"] and record(r["op"])["argv"][1:] == ["--by", "x via gateway", "--expect", E, F, "66"], "it is with its steps named", r)
    ok("none" in p["e2e_of_deployed"], "no e2e is recorded for the deployed commit, and the plan says so", p["e2e_of_deployed"])

    G = commit({"CascadeServer/new/tool.py": "x\n"}); ran(F, "all"); install(F, *M["order"]); deployed.write_text(F); git("checkout", "-q", "--detach", F)
    r = ops("deploy", "x", F, "--plan", p["plan"], "66")
    ok(r["ok"] is False and "stale plan" in r["error"], "once another deploy has run, the plan is refused", r)
    H = commit({"CascadeServer/sbin/cascade-backup": "two\n", "CascadeServer/gateway/x.py": "three\n"})
    p = ops("deploy-plan"); ok(p["commit"] == H and p["steps"] == ["60", "70"], "main's head by default", p)
    ok("stale plan" in ops("deploy", "x", G, "--plan", p["plan"]).get("error", ""), "a plan is for its own commit")
    ok("plan:" in ops("deploy", "x", H, "--plan", "--no-e2e").get("error", ""), "its digest is not an option")
    r = ops("deploy", "x", ops("deploy-plan", A)["commit"], "--plan", ops("deploy-plan", A)["plan"], "60")
    ok(ops("deploy-plan", A)["refusals"] == [f"does not contain the deployed commit {F}"], "a plan says which rules a commit breaks")
    applied = subprocess.run(["bash", str(src / DEPLOY / "apply.sh"), A, "60"], capture_output=True, text=True, env={**genv, "CASCADE_DEPLOY_SRC": str(src), "CASCADE_DEPLOY_LOG": d + "/other.log", "CASCADE_DEPLOYED_FILE": str(deployed), "CASCADE_DEPLOY_LOCK": d + "/lock", "CASCADE_COMMISSIONS_ROOT": d})
    ok(applied.returncode == 1 and "does not contain the deployed" in applied.stderr, "and apply.sh refuses it itself", applied.stderr)

    (T / "jobs.json").write_text(json.dumps({"running": 1, "queued": 0, "running_by_class": {"research": 1}, "queued_by_class": {}}))
    r = ops("deploy", "x", H, "--plan", p["plan"]); ok("deploy guard" in r.get("error", ""), "a valid plan does not get past the deploy guard", r)
    r = ops("deploy", "x", H, "--when-idle", "--plan", p["plan"])
    ok(r["ok"] and r["steps"] == ["60", "70"] and record(r["op"])["when_idle"], "it can wait for research", r)
    (T / "jobs.json").write_text(json.dumps({"running": 0, "queued": 0}))
    unit = Path(str(root) + "/usr/local/sbin/cascade-library"); was = unit.read_bytes(); unit.write_text("changed while it waited\n")
    ops("_run", r["op"]); w = record(r["op"])
    ok(w["state"] == "done" and w["outcome"].startswith("refused: stale plan") and w["exit"] is None and "started_at" not in w, "and is made again when the wait ends: here it is refused, and nothing runs", w)
    unit.write_bytes(was)

    # a real apply.sh on the disposable checkout, from the plan to the record
    r = ops("deploy", "x", H, "--no-e2e", "--plan", p["plan"]); rec = record(r["op"])
    wrap = T / "apply"; wrap.write_text("#!/bin/bash\n" + "\n".join(f"export {k}='{v}'" for k, v in {**genv, "CASCADE_DEPLOY_SRC": src, "CASCADE_DEPLOY_LOG": log, "CASCADE_DEPLOYED_FILE": deployed, "CASCADE_DEPLOY_LOCK": d + "/lock", "CASCADE_COMMISSIONS_ROOT": d}.items()) + f"\nexec bash {REPO / DEPLOY}/apply.sh \"$@\"\n")
    wrap.chmod(0o755); rec["argv"][0] = str(wrap); (T / "ops" / f"{r['op']}.json").write_text(json.dumps(rec))
    ops("_run", r["op"]); w = record(r["op"])
    ok(w["outcome"] == "ok" and deployed.read_text().strip() == H and "steps=60 70" in log.read_text().splitlines()[-1], "a current plan is applied through apply.sh", (w, (T / "ops" / f"{r['op']}.log").read_text()))
    p2 = ops("deploy-plan", H)
    ok(p2["steps"] == ["60", "70"] and p2["state"]["60"]["installed_differs"], "steps that ran without installing are still seen, from the files", p2)
    install(H, "60", "70"); ok(ops("deploy-plan", H)["steps"] == [], "and are done once they have")
    late = subprocess.run([str(wrap), "--expect", F, H, "70"], capture_output=True, text=True)
    ok(late.returncode == 1 and "plan again" in late.stderr, "apply.sh refuses, under its lock, a deploy planned over another commit", late.stderr)

    # e2e evidence belongs to the commit it ran against
    git("checkout", "-q", "--detach", H)
    whole = record(ops("e2e", "x")["op"])["argv"]
    def e2e(commit, steps="all", outcome="ok"):
        op = f"e2e-20261226T0000{next(clock)}Z-abcdef"
        (T / "ops" / f"{op}.json").write_text(json.dumps({"op": op, "kind": "e2e", "state": "done", "outcome": outcome, "live": commit, "argv": whole if steps == "all" else [*whole, *steps], "finished_at": f"2026-12-26T01:{next(clock)}:00Z", "e2e_result": {"passed": 5, "failed": 0 if outcome == "ok" else 1}}))
        return op
    e2e(F); e2e(H, ["auth"])
    ok("none" in ops("deploy-plan")["e2e_of_deployed"], "e2e of another commit, or of some steps, is not evidence for this one")
    good = e2e(H); ok(ops("deploy-plan")["e2e_of_deployed"].get("op") == good, "a full run against it is")
    bad = e2e(H, outcome="e2e failed"); os.utime(T / "ops" / f"{bad}.json", (4e9, 4e9))
    ok(ops("deploy-plan")["e2e_of_deployed"]["ok"] is False, "and a later failure stands over an earlier pass")

    r = ops("e2e", "x"); n = record(r["op"]); n["argv"] = ["/bin/sh", "-c", "echo '== 5 passed, 0 failed'"]
    (T / "ops" / f"{r['op']}.json").write_text(json.dumps(n)); ops("_run", r["op"])
    ok(record(r["op"])["live"] == H, "an end-to-end run records the commit that is live")
    git("checkout", "-q", "--detach", G); n.update(state="starting"); (T / "ops" / f"{r['op']}.json").write_text(json.dumps(n)); ops("_run", r["op"])
    ok(record(r["op"])["live"] is None and record(r["op"])["outcome"] == "ok", "but none after a deploy that failed part way: its pass is no evidence for the commit recorded")
    git("checkout", "-q", "--detach", H)

    git("checkout", "-q", "main"); (src / "CascadeServer/new/tool.py").unlink(missing_ok=True); git("commit", "-qam", "gone"); git("push", "-q", "origin", "main"); W = git("rev-parse", "HEAD"); git("checkout", "-q", "--detach", H)
    ok(not plan(W)["decide"], "a path that the commit removes leaves nothing to decide", plan(W)["decide"])

    X = commit({f"{DEPLOY}/47-x.sh": "true # two\n"})
    ok({"47"} <= {x.get("step") for x in plan(X)["decide"]} and "47" not in plan(X)["steps"], "a change to a step run only by decision is left to decide")
    deployed.write_text(X); p = plan(X)
    ok(not p["decide"], "once: whoever deployed that commit settled it", p["decide"])

sys.exit(1 if failed else 0)
