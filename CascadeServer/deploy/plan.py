#!/usr/bin/env python3
"""What deploying a commit would need: a plan, read from the deploy log, the repository and the installed files.

    plan.py [COMMIT] [--fetch] [--src DIR] [--log FILE] [--deployed FILE] [--root DIR]

COMMIT defaults to origin/main. Changes nothing (`--fetch` updates the remote-tracking branches). Prints one JSON object:

  plan        a digest of everything else here but `behind_main`. The same digest means the same commit, deployed commit,
              checkout, step runs, installed files and rules (steps.json, this file); anything else makes another plan.
  steps       the steps to run, in order; `restarts` those of them that restart services
  state       per step: needed (an input changed since its last run, that run failed, or an installed file differs),
              current, or unverified (the log does not say which commit it last ran at, or names one this repository
              does not hold). An unverified step is not called current: what is known is in its `why`.
  decide      what a plan cannot settle: a change since the deployed commit to a step run only by decision, to a helper
              several steps share, or to a path steps.json does not know (one the commit removes has no use left to name).
              A plan with any is applied only with its steps named by whoever settled them.
  refusals    which of apply.sh's rules on ancestry this commit breaks now. apply.sh checks these and its others itself.

The deployed commit alone does not say what is live: most deploys name some steps, and a failed one leaves the checkout
ahead of the services. So each step is judged from its own last run and, for files it copies unchanged, from the copies.
"""
import argparse, hashlib, json, os, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MAP = "CascadeServer/deploy/steps.json"
STEP = re.compile(r"^(\d\d)(?:[-.].*)?$")
SHOWN = 20


class Problem(Exception):
    pass


class Repo:
    def __init__(self, path):
        self.path, self.trees, self.diffs = str(path), {}, {}

    def git(self, *a, check=True):
        p = subprocess.run(["git", "-C", self.path, *a], capture_output=True)
        if check and p.returncode:
            raise Problem(f"git {a[0]}: {p.stderr.decode(errors='replace').strip()[-300:]}")
        return p.stdout.decode(errors="surrogateescape") if p.returncode == 0 else None

    def commit(self, ref):
        out = self.git("rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}", check=False)
        return out.strip() if out else None

    def contains(self, commit, older):
        return self.git("merge-base", "--is-ancestor", older, commit, check=False) is not None

    def changed(self, a, b):
        if (a, b) not in self.diffs:
            self.diffs[a, b] = [x for x in self.git("diff", "--name-only", "--no-renames", "-z", a, b).split("\0") if x]
        return self.diffs[a, b]

    def tree(self, commit):
        """path -> blob id, for the files (not links) of a commit"""
        if commit not in self.trees:
            rows = (r.split("\t", 1) for r in self.git("ls-tree", "-r", "-z", commit).split("\0") if r)
            self.trees[commit] = {p: m.split()[2] for m, p in rows if m.startswith("100")}
        return self.trees[commit]

    def value(self, commit, spec):
        """The part of a JSON file that FILE.json#a.b names; None where it is absent"""
        path, _, keys = spec.partition("#")
        text = self.git("show", f"{commit}:{path}", check=False)
        d = json.loads(text) if text else None
        for k in keys.split("."):
            d = d.get(k) if isinstance(d, dict) else None
        return d


def under(path, pattern):
    return path.startswith(pattern) if pattern.endswith("/") else path == pattern


def runs(log, order):
    """The last run of each step, and every commit a step ran at, from apply.sh's log: a failed deploy ran the steps
    before the one that failed; one with no end recorded leaves its steps unknown."""
    last, seen, before = {}, [], {}
    for line in log.splitlines():
        at, *fields = line.split("\t")
        f = dict(x.split("=", 1) for x in fields if "=" in x)
        commit, result = f.get("commit"), f.get("result", "")
        if not commit or result.startswith("refused"):
            continue
        steps = list(order) if f.get("steps") == "all" else [m[1] for m in map(STEP.match, f.get("steps", "").split()) if m]
        if result == "started":
            before = {s: last.get(s) for s in steps}
            last.update({s: {"commit": commit, "at": at, "result": "interrupted"} for s in steps})
        elif result == "ok":
            last.update({s: {"commit": commit, "at": at, "result": "ok"} for s in steps})
            seen.append((at, commit))
        elif result.startswith("failed"):
            m = re.search(r"\(step (\d\d)", result)
            i = steps.index(m[1]) if m and m[1] in steps else 0
            for n, s in enumerate(steps):
                if n < i:
                    last[s] = {"commit": commit, "at": at, "result": "ok"}
                elif n == i and m:
                    last[s] = {"commit": commit, "at": at, "result": "failed"}
                elif before.get(s):
                    last[s] = before[s]
                else:
                    last.pop(s, None)
    return last, seen


def blob(path):
    h = hashlib.sha1()
    data = path.read_bytes()
    h.update(b"blob %d\0" % len(data)); h.update(data)
    return h.hexdigest()


def differing(tree, installs, root):
    """Installed files that are missing, unreadable or not the commit's"""
    out = []
    for src, dst in installs.items():
        for p in ([p for p in tree if p.startswith(src)] if src.endswith("/") else [src]):
            f = Path(str(root) + dst + (p[len(src):] if src.endswith("/") else ""))
            try:
                same = blob(f) == tree.get(p)
            except OSError:
                same = False
            if not same:
                out.append(p)
    return out


def short(paths):
    return paths if len(paths) <= SHOWN else [*paths[:SHOWN], f"and {len(paths) - SHOWN} more"]


def make(repo, target, log, deployed, root="/"):
    text = repo.git("show", f"{target}:{MAP}", check=False)
    if text is None:
        raise Problem(f"{target} has no {MAP}: name its steps yourself")
    m = json.loads(text)
    root = "" if str(root) == "/" else str(root)
    tree, last_seen = repo.tree(target), runs(log, m["order"])
    last, seen = last_seen
    here = {c: repo.commit(c) for c in {r["commit"] for r in last.values()} | {c for _, c in seen} | ({deployed} - {None})}
    head = repo.commit("HEAD")

    def hits(step, a):
        spec, out = m["steps"][step], []
        changed = repo.changed(a, target)
        for p in [*spec.get("inputs", []), *spec.get("installs", {})]:
            if "#" in p:
                if p.partition("#")[0] in changed and repo.value(a, p) != repo.value(target, p):
                    out.append(p)
            else:
                out += [c for c in changed if under(c, p)]
        out += [c for c in changed if re.match(rf"CascadeServer/deploy/{step}[-.]", c)]
        return sorted(set(out))

    state, decide = {}, []
    live = here.get(deployed) if deployed else None
    for s, spec in m["steps"].items():
        if "by_decision" in spec:           # settled by whoever deployed the commit that brought a change
            since = hits(s, live) if live else []
            state[s] = {"state": "by decision", "last_run": last.get(s)}
            if since:
                decide.append({"step": s, "because": spec["by_decision"], "changed": since})
            continue
        r, wrong = last.get(s), differing(tree, spec.get("installs", {}), root)
        e = {"last_run": r}
        base = here.get(r["commit"]) if r else None
        if base:
            why = hits(s, base)
            e["state"] = "needed" if why else "current"
        else:
            later = next((here[c] for at, c in seen if here.get(c) and (not r or at >= r["at"])), None)
            why = hits(s, later) if later else []
            e["state"] = "needed" if why else "unverified"
            e["why"] = ("no run in the log" if not r else f"last ran at {r['commit'][:12]}, which this repository does not hold")
            e["why"] += f"; {'changed' if why else 'nothing changed'} since {later[:12]}" if later else "; no later commit to compare from"
        if why:
            e["changed"] = why
        if wrong:
            e.update(state="needed", installed_differs=wrong)
        elif spec.get("installs"):
            e["installed"] = "as in this commit"
        if r and r["result"] != "ok":
            e.update(state="needed", why=f"its last run {'failed' if r['result'] == 'failed' else 'has no recorded end'}")
        state[s] = e

    base, moved = live, []
    if base:
        known = [*m["checkout"], *m["corpus"], *m["none"], *(p.partition("#")[0] for v in m["steps"].values() for p in [*v.get("inputs", []), *v.get("installs", {})])]
        gone = set(repo.git("diff", "--name-only", "--no-renames", "--diff-filter=D", "-z", base, target).split("\0"))
        for p in repo.changed(base, target):
            if any(under(p, x) for x in m["shared"]):
                decide.append({"path": p, "because": "several steps use it: name those this change affects"})
            elif p not in gone and not any(under(p, x) for x in known) and not any(re.match(rf"CascadeServer/deploy/{s}[-.]", p) for s in m["steps"]):
                decide.append({"path": p, "because": f"{MAP} does not say what uses it"})
    else:
        decide.append({"deployed": deployed, "because": "the deployed commit is unknown here, so the changes since it cannot be listed"})
    if head:
        moved = [p for p in repo.changed(head, target) if any(under(p, x) for x in m["checkout"])]
    steps = [s for s in m["order"] if state[s]["state"] == "needed"]
    if moved and not steps:
        steps = [m["carrier"]]
    refusals = []
    if not repo.contains("refs/remotes/origin/main", target):
        refusals.append("not on origin/main")
    if base and not repo.contains(target, base):
        refusals.append(f"does not contain the deployed commit {deployed}")
    plan = {"commit": target, "deployed": deployed, "checkout": head, "steps": steps,
            "restarts": [s for s in steps if m["steps"][s].get("restarts")],
            "unverified": [s for s in m["order"] if state[s]["state"] == "unverified"],
            "decide": decide, "refusals": refusals, "from_checkout": moved, "state": state,
            "rules": {"steps.json": tree[MAP], "plan.py": blob(Path(__file__).resolve())}}
    digest = hashlib.sha256(json.dumps(plan, sort_keys=True).encode()).hexdigest()[:20]
    for e in state.values():
        for k in ("changed", "installed_differs"):
            if k in e:
                e[k] = short(e[k])
    plan["from_checkout"], plan["decide"] = short(moved), decide if len(decide) <= SHOWN else [*decide[:SHOWN], {"because": f"and {len(decide) - SHOWN} more"}]
    behind = repo.git("rev-list", "--count", f"{target}..refs/remotes/origin/main", check=False)
    return {"plan": digest, **plan, "behind_main": int(behind) if behind else None}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("commit", nargs="?")
    ap.add_argument("--fetch", action="store_true")
    ap.add_argument("--src", default=str(HERE.parents[1]))
    ap.add_argument("--log", default="/var/log/cascade/deploy.log")
    ap.add_argument("--deployed", default="/etc/cascade/DEPLOYED_COMMIT")
    ap.add_argument("--root", default="/", help="where the installed files are (tests)")
    a = ap.parse_args()
    repo = Repo(a.src)
    try:
        if a.fetch:
            repo.git("fetch", "-q", "--no-tags", "origin", "+refs/heads/*:refs/remotes/origin/*")
        target = repo.commit(a.commit or "refs/remotes/origin/main")
        if not target:
            raise Problem(f"no commit {a.commit or 'origin/main'} here")
        try:
            log = Path(a.log).read_text(errors="replace")
        except OSError as e:
            raise Problem(f"the deploy log cannot be read ({e.strerror}): there is nothing to plan from")
        try:
            deployed = Path(a.deployed).read_text().strip() or None
        except OSError:
            deployed = None
        print(json.dumps({"ok": True, **make(repo, target, log, deployed, a.root)}))
    except Problem as e:
        print(json.dumps({"ok": False, "error": str(e)}))
        sys.exit(1)


if __name__ == "__main__":
    main()
