#!/usr/bin/env python3
"""Has Lean published a stable release that Mathlib matches and VERSIONS.json does not have?  (runbook Routine 6)

    python3 scripts/toolchain_watch.py            say what is there (nothing is written)
    python3 scripts/toolchain_watch.py --record   and open the issue that is the event, once for each pair

Reads the tags of the two repositories with git. The answer is one of
    event      a stable Lean release newer than every registered toolchain, with Mathlib's tag of the same name
    unchanged  both were read, and there is none
    unknown    one could not be read (exit 2: a source that did not answer never counts as nothing new)
A release candidate, and a Lean release Mathlib has no tag for yet, are mentioned and are not events. An event starts
Routine 1; it deploys nothing, adopts nothing and asks nobody anything. Its issue is the record that it was emitted:
one pair has one issue, open or closed."""
import json, os, pathlib, re, subprocess, sys

REPO = pathlib.Path(__file__).resolve().parents[1]
SOURCES = {"lean": "https://github.com/leanprover/lean4", "mathlib": "https://github.com/leanprover-community/mathlib4"}
TITLE = "[toolchain] "
LABEL = "engineering"
TAG = re.compile(r"refs/tags/v(\d+)\.(\d+)\.(\d+)(-rc\d+)?(\^\{\})?")


def tags(url):
    """{(4, 37, 1): commit}, {release candidates}; an annotated tag gives the commit it points at. Raises OSError."""
    try:
        p = subprocess.run(["git", "ls-remote", "--tags", url, "v4.*"], capture_output=True, text=True, timeout=90,
                           env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
    except subprocess.TimeoutExpired:
        raise OSError("no answer in 90 seconds")
    if p.returncode:
        raise OSError((p.stderr.strip().splitlines() or ["git failed"])[-1][:300])
    stable, candidates = {}, set()
    for line in p.stdout.splitlines():
        sha, _, ref = line.partition("\t")
        m = TAG.fullmatch(ref)
        if m:
            v = tuple(map(int, m.groups()[:3]))
            if m[4]:
                candidates.add((*v, m[4]))
            elif m[5] or v not in stable:
                stable[v] = sha
    if not stable:
        raise OSError("it answered with no stable release at all")
    return stable, candidates


def name(v):
    return "v" + ".".join(map(str, v[:3])) + "".join(v[3:])


def look(registry, read=tags):
    have = [tuple(map(int, m.groups())) for t in registry["toolchains"].values()
            if (m := re.search(r":v(\d+)\.(\d+)\.(\d+)$", t.get("elan", "")))]
    newest = max(have)
    got, failed = {}, {}
    for k, url in SOURCES.items():
        try:
            got[k] = read(url)
        except OSError as e:
            failed[k] = f"{url}: {e}"
    out = {"state": "unknown", "registered": name(newest)}
    if failed:
        return {**out, "could_not_read": failed}
    (lean, rc), (mathlib, _) = got["lean"], got["mathlib"]
    newer = sorted(v for v in lean if v > newest)
    pairs = [v for v in newer if v in mathlib]
    out["state"] = "event" if pairs else "unchanged"
    if pairs:
        v = pairs[-1]
        out["pair"] = {"release": name(v), "lean_commit": lean[v], "mathlib_commit": mathlib[v],
                       "passed_over": [name(x) for x in pairs[:-1]]}
    waiting = [name(v) for v in newer if v not in mathlib]
    if waiting:
        out["waiting_for_mathlib"] = waiting
    ahead = sorted(v for v in rc if v[:3] > max(lean))
    if ahead:
        out["release_candidate"] = name(ahead[-1])
    return out


def issue(found):
    p = found["pair"]
    skipped = f" It passes over {', '.join(p['passed_over'])}, also unregistered." if p["passed_over"] else ""
    return {"title": f"{TITLE}Lean and Mathlib {p['release']}", "labels": [LABEL],
            "body": f"Lean {p['release']} is out (`{p['lean_commit']}`) and Mathlib has the tag for it "
                    f"(`{p['mathlib_commit']}`). The newest toolchain in `VERSIONS.json` is {found['registered']}.{skipped}\n\n"
                    "Next: Routine 1 of [the migration runbook](https://github.com/WillWhittakerDHP/Cascade-Development-Environment"
                    "/blob/main/.claude/specialists/MIGRATION_RUNBOOK.md): a trial build with Cascade's source unchanged, and the "
                    "comparison with the present build. Nothing has been built, deployed or adopted.\n\n"
                    "_Opened by `scripts/toolchain_watch.py`, once for each pair._"}


def record(found, call):
    """Open the pair's issue unless it has one. `call(method, path, body)` is GitHub's REST API for this repository."""
    want = issue(found)
    for page in range(1, 50):
        some = call("GET", f"/issues?state=all&labels={LABEL}&per_page=100&page={page}", None) or []
        for i in some:
            if i["title"] == want["title"]:
                return {"already": i["number"], "is": i["state"]}
        if len(some) < 100:
            return {"opened": call("POST", "/issues", want)["number"]}
    raise RuntimeError("too many issues to say whether this pair has one")


def main(argv):
    found = look(json.loads((REPO / "VERSIONS.json").read_text()))
    if "--record" in argv and found["state"] == "event":
        sys.path.insert(0, str(REPO / "scripts"))
        import alerts_to_issues
        found["issue"] = record(found, alerts_to_issues.gh)
    print(json.dumps(found, indent=1))
    return 2 if found["state"] == "unknown" else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
