#!/usr/bin/env python3
"""What apply.sh takes and refuses: a commit of main, one that holds the deployed commit, and none whose
commission service does not read the registry the host holds.

Runs apply.sh itself on repositories in a throwaway directory."""
import os
import pathlib
import subprocess
import sys
import tempfile

APPLY = pathlib.Path(__file__).resolve().parents[1] / "deploy/apply.sh"
failed = 0


def ok(good, what, seen=""):
    global failed
    failed += not good
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {seen}"))


with tempfile.TemporaryDirectory() as d:
    T = pathlib.Path(d); src, registry = T / "src", T / "commissions/repo"
    env = {"PATH": os.environ["PATH"], "HOME": d, "GIT_CONFIG_COUNT": "3", "GIT_CONFIG_KEY_0": "safe.directory", "GIT_CONFIG_VALUE_0": "*",
           "GIT_CONFIG_KEY_1": "user.name", "GIT_CONFIG_VALUE_1": "t", "GIT_CONFIG_KEY_2": "user.email", "GIT_CONFIG_VALUE_2": "t@t"}

    def git(*a):
        return subprocess.run(["git", "-C", str(src), *a], check=True, capture_output=True, text=True, env=env).stdout.strip()
    (src / "CascadeServer/deploy").mkdir(parents=True); (src / "CascadeServer/research").mkdir(); registry.mkdir(parents=True)
    subprocess.run(["git", "init", "-q", "-b", "main", str(src)], check=True, env=env)
    (src / "CascadeServer/deploy/60-x.sh").write_text("true\n")
    service = src / "CascadeServer/research/cascade_research_service.py"

    def commit(text):
        service.write_text(text); git("add", "-A"); git("commit", "-q", "--allow-empty", "-m", "x")
        return git("rev-parse", "HEAD")
    without, reads, later = commit("another store\n"), commit('REGISTRY = "REGISTRY.json"\n'), commit('REGISTRY = "REGISTRY.json"\n')
    git("checkout", "-q", "-b", "side"); side = commit('REGISTRY = "REGISTRY.json"\n# mine\n'); git("checkout", "-q", "main")
    origin = T / "origin.git"
    subprocess.run(["git", "clone", "-q", "--mirror", str(src), str(origin)], check=True, env=env)
    git("remote", "add", "origin", str(origin))

    def apply(commit, *how):
        p = subprocess.run(["bash", str(APPLY), *how, commit, *([] if "--fits" in how else ["60"])], capture_output=True, text=True, env={
            **env, "CASCADE_DEPLOY_SRC": str(src), "CASCADE_DEPLOY_LOG": str(T / "log"), "CASCADE_DEPLOYED_FILE": str(T / "deployed"),
            "CASCADE_DEPLOY_LOCK": str(T / "lock"), "CASCADE_COMMISSIONS_ROOT": str(registry.parent), "CASCADE_ROOT": str(T / "srv")})
        return p.returncode, p.stdout + p.stderr

    def taken(commit, what, *how):
        code, out = apply(commit, *how); ok(code == 0 and (T / "deployed").read_text().strip() == commit, what, out)

    def refused(commit, why, what, *how):
        code, out = apply(commit, *how); ok(code == 1 and why in out, what, out)
    taken(without, "a host without the registry takes any commit of main")
    (registry / "REGISTRY.json").write_text("{}")
    refused(without, "does not read the commission registry", "over the registry, one whose service does not read it is refused, rollback or not", "--rollback", "a reason")
    taken(reads, "one whose service reads it is taken, though main has moved on")
    taken(later, "and a later one")
    refused(reads, "does not contain the deployed commit", "going back needs its reason"); taken(reads, "and goes with one", "--rollback", "a reason"); taken(later, "and forward again")
    refused(side, "is not on origin/main", "a commit that is not merged is refused")
    taken(side, "an emergency commit goes with its reason", "--unmerged", "a reason")
    git("checkout", "-q", "main"); access = src / "CascadeServer/gateway/cascade_gateway/access.py"
    access.parent.mkdir(parents=True); access.write_text("grants\n"); grants = commit('REGISTRY = "REGISTRY.json"\n# grants\n'); after = commit('REGISTRY = "REGISTRY.json"\n# after\n')
    git("push", "-q", "origin", "main"); taken(grants, "a release that reads the Owner's permissions is taken", "--rollback", "a reason")
    refused(later, "withdrawn ones would work again", "one from before them is refused, rollback or not", "--rollback", "a reason")
    taken(after, "and a later one is taken"); taken(grants, "and between two that read them the way back is open", "--rollback", "a reason")

    # names that are not commits, and a tag called like the branch
    git("push", "-q", "origin", f"{side}:refs/tags/origin/main", f"{side}:refs/tags/{after[:9]}", f"{side}:refs/heads/{after[:8]}")
    git("tag", "origin/main", side); git("tag", after[:9], side); git("tag", "-a", "-m", "x", "noted", side)
    refused(side, "is not on origin/main", "a tag called origin/main does not make a commit merged")
    ok(not git("for-each-ref", "refs/tags/origin"), "and is not kept")
    code, out = apply(after[:9]); ok(code == 0 and (T / "deployed").read_text().strip() == after, "a short id is that commit, whatever tag or branch has its name", out)
    for name in ("main", "origin/main", "noted", "HEAD", after + "^", after[:6], git("rev-parse", "noted"), "f" * 40):
        code, out = apply(name); ok(code == 1 and "refused:" in out and (T / "deployed").read_text().strip() == after, f"{name} is no commit id", out)

    # whether a way back is open, asked without changing anything
    def fits(commit):
        logged = (T / "log").read_text(); code, out = apply(commit, "--fits"); ok((T / "log").read_text() == logged and (T / "deployed").read_text().strip() == now, "asking changes and records nothing")
        return code == 0, out
    now = after
    ok(fits(grants)[0], "the release before fits"); good, out = fits(later); ok(not good and "withdrawn" in out, "one that cannot read the permissions does not", out)
    ok(not fits(side)[0], "nor one that is not merged")

    # the first deploy of the permissions fails after its gateway has made the store: the record still names the one before it
    store = T / "srv/state/gateway/access.json"; store.parent.mkdir(parents=True)
    BASE = ("read", "check", "deploy:cascade", "deploy:scheduler")
    held = lambda *keys, end=None: {"connections": {"a": {"grants": {k: {"expires_at": end, "by": "migration"} for k in BASE}}, "b": {"grants": {k: {"expires_at": end} for k in keys}}}}  # noqa: E731
    now = later; (T / "deployed").write_text(later + "\n")
    import json
    for what, text, good in (("as the first gateway made it", json.dumps(held(*BASE)), True), ("with a permission added", json.dumps(held(*BASE, "recover:cascade")), True),
                             ("with one withdrawn", json.dumps(held(*BASE[:3])), False), ("with all withdrawn", json.dumps(held()), False), ("with an end set", json.dumps(held(*BASE, end=9e9)), False),
                             ("that cannot be read", "{", False)):
        store.write_text(text); got, out = fits(later); ok(got == good, f"permissions {what}: an earlier release is {'taken' if good else 'refused'}", out)
    store.unlink()

    # without GitHub
    (T / "deployed").write_text(after + "\n"); origin.rename(T / "away"); now = after
    code, out = apply(grants, "--rollback", "a reason"); ok(code == 0 and "GitHub could not be read" in out, "going back to a full id that is here needs no GitHub", out)
    refused(after, "GitHub could not be read", "a deploy does"); refused(after[:12], "GitHub could not be read", "so does a short id", "--rollback", "a reason")
    refused(side, "GitHub could not be read", "and one that is not on this server's main", "--rollback", "a reason", "--unmerged", "a reason")
    (T / "away").rename(origin)
    (T / "deployed").write_text("0" * 40 + "\n")
    refused(later, "does not contain the deployed commit", "a deployed commit this checkout does not hold is no reason to take less")
sys.exit(1 if failed else 0)
