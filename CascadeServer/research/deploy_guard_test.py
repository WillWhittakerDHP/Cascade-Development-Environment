#!/usr/bin/env python3
"""What apply.sh takes and refuses: a commit of main, one that holds the deployed commit, main's tip alone where main
has no history in common with it, and none whose commission service does not read the registry the host holds.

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
        p = subprocess.run(["bash", str(APPLY), *how, commit, "60"], capture_output=True, text=True, env={
            **env, "CASCADE_DEPLOY_SRC": str(src), "CASCADE_DEPLOY_LOG": str(T / "log"), "CASCADE_DEPLOYED_FILE": str(T / "deployed"),
            "CASCADE_DEPLOY_LOCK": str(T / "lock"), "CASCADE_COMMISSIONS_ROOT": str(registry.parent)})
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

    # main becomes a history of its own: the same files in one commit, then one more
    root = git("commit-tree", "main^{tree}", "-m", "root"); git("push", "-q", "--force", "origin", f"{root}:refs/heads/main", ":refs/heads/side")
    tip = git("commit-tree", "main^{tree}", "-p", root, "-m", "next"); other = git("commit-tree", "main^{tree}", "-m", "not merged")
    git("push", "-q", "origin", f"{tip}:refs/heads/main")
    refused(root, "is not main's tip", "where main shares no history with the deployed commit, one behind its tip is refused")
    refused(other, "is not on origin/main", "and so is a root that is not main's")
    refused(later, "is not on origin/main", "and the deployed commit itself, no longer merged")
    taken(tip, "main's tip is taken")
    refused(root, "does not contain the deployed commit", "after which the ordinary rules hold")
    taken(side, "an emergency commit goes with its reason", "--unmerged", "a reason", "--rollback", "a reason")
    git("push", "-q", "origin", f"{git('commit-tree', 'main^{tree}', '-p', tip, '-m', 'after')}:refs/heads/main")
    (T / "deployed").write_text("0" * 40 + "\n")
    refused(tip, "does not contain the deployed commit", "a deployed commit this checkout does not hold is no reason to take less")
sys.exit(1 if failed else 0)
