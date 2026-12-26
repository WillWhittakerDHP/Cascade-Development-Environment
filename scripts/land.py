#!/usr/bin/env python3
"""Put a change on main as one checked commit. There are no pull requests.

    land.py [-F FILE] [--check]       run in a checkout whose HEAD holds the change, committed
    land.py plan --base REV           which workflows of ci/checks.json the change since REV needs (checks.yml asks)

What stands between main and HEAD becomes one commit on the present main. It is pushed to a temporary branch, which
starts .github/workflows/checks.yml. When the checks have passed, that workflow moves main to the commit. It deletes the
temporary branch whatever the outcome. If main has moved meanwhile, the change is put on the new main and checked
again. A conflict, a failed check or a refusal by GitHub stops the command and leaves main as it was.

-F FILE   the commit message (`-` reads it from standard input). It may be left out when HEAD is one commit ahead:
          that commit's message is used.
--check   run the checks and stop there. main is not touched.

Nothing in the checkout changes. A run can take from two minutes to an hour (Lean), so start it in the background.
The checks and the landing go on without it: started again, it takes up where it was. It needs `git push` to a new branch
and reads the outcome with `gh api`.
"""
import argparse
import json
import os
import pathlib
import re
import subprocess
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
WORKFLOW, FINISH = ".github/workflows/checks.yml", "finish"        # `finish` is its job that moves main
WAIT, EVERY, MOVES = 3 * 3600, 20, 5


class Stop(Exception):
    """Why nothing was landed."""


def run(*cmd, repo=None, ok=(0,), **kw):
    r = subprocess.run(cmd, cwd=repo or REPO, capture_output=True, text=True, **kw)
    if r.returncode not in ok:
        raise Stop(f"{' '.join(cmd[:3])}: {(r.stderr or r.stdout).strip()}")
    return r


def git(*a, **kw):
    return run("git", *a, **kw).stdout.strip()


def touches(paths, table):
    """The workflows of `table` that a change of `paths` needs."""
    def hit(path, pattern):
        return path.startswith(pattern[:-2]) if pattern.endswith("/**") else path == pattern
    return [w for w, patterns in table.items()
            if any(hit(p, q) for p in paths for q in [*patterns, f".github/workflows/{w}.yml"])]


def plan(base):
    paths = [p for p in git("diff", "-z", "--name-only", "--no-renames", f"{base}...HEAD").split("\0") if p]
    return touches(paths, json.loads((REPO / "ci/checks.json").read_text())["workflows"])


def one_commit(main, head, message, repo=None):
    """The change from main to `head`, as one commit on `main`; None when it changes nothing.  Dated as `head` is, so
    that the same change on the same main is the same commit."""
    r = run("git", "merge-tree", "--write-tree", "--name-only", "--no-messages", main, head, repo=repo, ok=(0, 1))
    tree, *conflicts = r.stdout.split("\n")
    if r.returncode:
        raise Stop("conflicts with main; merge origin/main into your branch, resolve and run this again:\n  " + "\n  ".join(filter(None, conflicts)))
    if tree == git("rev-parse", f"{main}^{{tree}}", repo=repo):
        return None
    date = git("log", "-1", "--format=%cI", head, repo=repo)
    return git("commit-tree", tree, "-p", main, "-F", "-", repo=repo, input=message,
               env={**os.environ, "GIT_AUTHOR_DATE": date, "GIT_COMMITTER_DATE": date})


def branch_for(commit, message, only_check):
    slug = re.sub(r"[^a-z0-9]+", "-", message.strip().splitlines()[0].lower()).strip("-")[:40].strip("-") or "change"
    return f"{'check' if only_check else 'land'}/{slug}-{commit[:8]}"


def on_remote(ref):
    return git("ls-remote", "origin", f"refs/heads/{ref}").split("\t")[0]


def api(path):
    return json.loads(run("gh", "api", path).stdout)


def runs_of(slug, commit, branch):
    return [r for r in api(f"repos/{slug}/actions/runs?head_sha={commit}&per_page=100")["workflow_runs"]
            if r["path"].split("@")[0] == WORKFLOW and r["head_branch"] == branch]


def outcome(slug, commit, branch, earlier):
    """Wait for the run that is not one of `earlier`: the names of its failed jobs, with where to read them."""
    until = time.monotonic() + WAIT
    while time.monotonic() < until:
        try:
            now = [r for r in runs_of(slug, commit, branch) if r["id"] not in earlier]
            if now and now[0]["status"] == "completed":
                if now[0]["conclusion"] == "success":
                    return {}
                jobs = api(f"repos/{slug}/actions/runs/{now[0]['id']}/jobs?per_page=100")["jobs"]
                return ({j["name"]: j["html_url"] for j in jobs if j["conclusion"] not in ("success", "skipped")}
                        or {f"checks.yml: {now[0]['conclusion']}": now[0]["html_url"]})
        except Stop as e:                              # GitHub may fail to answer once in an hour
            print(f"  {e}", file=sys.stderr)
        time.sleep(EVERY)
    raise Stop(f"no result after {WAIT // 3600} hours; run this again to go on waiting")


def land(message, only_check):
    if git("status", "--porcelain", "--untracked-files=no"):
        raise Stop("commit your changes first")
    slug = re.sub(r"\.git$", "", "/".join(re.split(r"[/:]", git("remote", "get-url", "origin"))[-2:]))
    head = git("rev-parse", "HEAD")
    for _ in range(MOVES):
        git("fetch", "-q", "origin", "main")
        main = git("rev-parse", "FETCH_HEAD")
        if message is None:
            ahead = git("rev-list", "--no-merges", f"{main}..{head}").splitlines()
            if len(ahead) != 1:
                raise Stop(f"{len(ahead)} commits become one: give its message with -F")
            message = git("log", "-1", "--format=%B", ahead[0])
        if not message.strip():
            raise Stop("the message is empty")
        message = message.strip() + "\n"
        commit = one_commit(main, head, message)
        if commit is None:
            print("main already holds this change")
            return 0
        branch = branch_for(commit, message, only_check)
        earlier = set()
        if not on_remote(branch):
            earlier = {r["id"] for r in runs_of(slug, commit, branch)}
            git("push", "-q", "origin", f"{commit}:refs/heads/{branch}")
        print(f"checking {commit} on {branch}", flush=True)
        failed = outcome(slug, commit, branch, earlier)
        git("fetch", "-q", "origin", "main")
        landed = run("git", "merge-base", "--is-ancestor", commit, "FETCH_HEAD", ok=(0, 1)).returncode == 0
        if landed or only_check and not failed:
            print(f"landed {commit}" if landed else "all checks passed; main is untouched")
            return 0
        if set(failed) == {FINISH} and not only_check and git("rev-parse", "FETCH_HEAD") != main:
            print("main has moved; checking the change on the new main", flush=True)
            continue
        print("not landed; these failed:\n  " + "\n  ".join(f"{n}  {u}" for n, u in failed.items()))
        return 1
    raise Stop(f"main moved {MOVES} times; run this again")


def cli(argv=None):
    ap = argparse.ArgumentParser(prog="land.py", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", nargs="?", choices=["plan"])
    ap.add_argument("--base")
    ap.add_argument("-F", dest="file")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    try:
        if a.command:
            print("run=" + json.dumps(plan(a.base or "origin/main")))
            return 0
        message = None if a.file is None else sys.stdin.read() if a.file == "-" else pathlib.Path(a.file).read_text()
        return land(message, a.check)
    except Stop as e:
        print(f"not landed: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(cli())
