#!/usr/bin/env python3
"""Compaction ends a Cascade lead's (or specialist's) session. Claude Code hook, one script for these events:

  PreCompact      write a "stopped" marker for this agent (lead: session_id; specialist: session_id + agent_id) and
                  (lead only) stop the commission on the server.
  SessionStart    matcher compact: inject the stop notice. matcher startup: name the phase skill from the commission
                  number's letter, and say whether the commission is open and what waits for a specialist.
  PreToolUse      while this agent's marker exists, refuse everything except what is needed to stop properly. In a
                  research commission (phases A to D and their trials), refuse reads of other sessions, artifacts,
                  issues and other commissions' branches. This is a hook in Claude Code, not a wall.

Engineering (CE) leads: before stopping, PreCompact saves the session's unfinished repository work (uncommitted edits,
new files, deletions and unpushed commits) as one WIP commit on top of HEAD and pushes it to the session's branch (see
save_wip); the stop notice names it. The local branch, index and working tree are left as they were. Agents' worktrees
and other nested checkouts are not the lead's files: they are left alone and listed in the notice.
Engineering specialists checkpoint their own work as they go. At compaction the hook can record the live origin
branch tip of a recognized specialist worktree. It never publishes a specialist's files or commits.

Acts ONLY in a commission session: $CASCADE_COMMISSION, or a line "Commission: B3-A14" in the session's first user
message. Any other session (engineering, chat) is untouched. Talks to the server over REST with $CASCADE_LAB_URL and
$CASCADE_LAB_TOKEN; without them the marker and the guard still work and the notice says what could not be done there.
Specialists stop too, and only a new session clears a marker.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.request
from pathlib import Path

CID = re.compile(r"\b(?:B\d{1,2}-[AB]-?\d{2,3}|C[ET]-?\d{2,3}|[ABCD]\d{3})\b")  # B3-A14 (B3-A-14 as ChatGPT writes it), CE-01, C001, CT-01
CID_LINE = re.compile(r"(?im)^[\s>*#_`-]*commission(?:\s+(?:id|number|no\.?))?[\s*_`]*[:\-\u2014][\s*_`]*(B\d{1,2}-[AB]-?\d{2,3}|C[ET]-?\d{2,3}|[ABCD]\d{3})\b")
STATE = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade")
STOPPED = STATE / "stopped"
# What a stopped agent may still do: read, wait for running specialists, and tell Will.
ALLOW_EXACT = {"Read", "Grep", "Glob", "LS", "NotebookRead", "TaskGet", "TaskList", "TaskOutput", "BashOutput", "ToolSearch",
               "SendUserMessage", "PushNotification"}
ALLOW_SUFFIX = ("__commission_status", "__file_read", "__file_list", "__lab_status")


def read_input():
    try:
        return json.load(sys.stdin)
    except ValueError:
        return {}


def first_user_text(transcript_path):
    try:
        with open(transcript_path, encoding="utf-8", errors="ignore") as f:
            for line in f:
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                msg = e.get("message") or {}
                if e.get("type") == "user" or msg.get("role") == "user":
                    c = msg.get("content", "")
                    if isinstance(c, list):
                        c = "\n".join(x.get("text", "") for x in c if isinstance(x, dict) and x.get("type") == "text")
                    if isinstance(c, str) and c.strip():
                        return c
    except OSError:
        pass
    return ""


def phase(cid):
    """A, B, C, D, E (engineering) or None (recovery RR-…), from the number: A001/B001/C001, B3-A14, CE-01, CT-01 (a
    Phase C trial), RR-13."""
    if re.fullmatch(r"[ABCD]\d{3}", cid):
        return cid[0]
    if cid.startswith("CT-"):
        return "C"
    m = re.fullmatch(r"B\d{1,2}-([AB])\d{2,3}", cid)
    if m:
        return m.group(1)
    return "E" if cid.startswith("CE-") else None


def canonical(cid):
    """One form for a commission number: B3-A-14 and B3-A14 are the same commission, stored as B3-A14; CE01 is
    CE-01."""
    return re.sub(r"^(C[ET])(\d)", r"\1-\2", re.sub(r"^(B\d{1,2}-[AB])-(\d)", r"\1\2", cid))


def commission(inp):
    env = os.environ.get("CASCADE_COMMISSION", "")
    if CID.fullmatch(env or ""):
        return canonical(env)
    for path in (inp.get("agent_transcript_path"), inp.get("transcript_path")):
        if path:
            m = CID_LINE.search(first_user_text(path))
            if m:
                return canonical(m.group(1))
    return None


def participant(inp, cid):
    """The lead is `lead`; a specialist's id (e.g. critic-2) is the one its lead gave it in its first message."""
    if not inp.get("agent_id"):
        return "lead"
    text = first_user_text(inp.get("agent_transcript_path") or "")
    m = re.search(r"participant[_ ]id\W{0,4}([a-z][a-z-]{1,30}-\d{1,3})\b", text, re.I)
    return m.group(1) if m else None


def marker(inp):
    sid = re.sub(r"[^A-Za-z0-9_.-]", "_", inp.get("session_id") or "unknown")
    aid = inp.get("agent_id")
    return STOPPED / (f"{sid}__{re.sub(r'[^A-Za-z0-9_.-]', '_', aid)}.json" if aid else f"{sid}.json")


def lab(op, body, timeout=60):
    url, tok = os.environ.get("CASCADE_LAB_URL"), os.environ.get("CASCADE_LAB_TOKEN")
    if not url or not tok:
        return None, "CASCADE_LAB_URL / CASCADE_LAB_TOKEN are not set in this session"
    req = urllib.request.Request(f"{url.rstrip('/')}/api/v1/{op}", data=json.dumps(body).encode(), method="POST",
                                 headers={"Authorization": f"Bearer {tok}", "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            d = json.load(r)
    except Exception as e:  # noqa: BLE001 — a hook must never crash the session
        try:
            d = json.load(e)  # HTTPError carries the gateway's JSON
        except Exception:  # noqa: BLE001
            return None, f"{type(e).__name__}: {e}"[:300]
    return (d.get("result"), None) if d.get("ok") else (None, str(d.get("error"))[:300])


# ---- Engineering: saving unfinished work at the stop ------------------------------------------------------
WIP_TRAILER = "Cascade-WIP"
WIP_MAX_BYTES = 1_000_000                  # a larger new or changed file is listed as skipped, not saved
WIP_MAX_FILES = 400
# Paths excluded from automatic saves in addition to .gitignore, including tracked edits and unpublished commits.
WIP_SKIP_NAME = re.compile(r"(?i)(^|/)(\.env(\.[^/]*)?|[^/]*\.(pem|key|p12|pfx|keystore|jks|olean|ilean|pyc)|id_(rsa|dsa|ecdsa|ed25519)"
                           r"[^/]*|[^/]*(token|secret|credential|password|passwd)[^/]*)$"
                           r"|(^|/)(\.lake|node_modules|__pycache__|\.venv|venv|dist|build|\.cache|\.work|work|protected"
                           r"|reader[-_]packets?|packets|opened|private|snapshots?|backups?)(/|$)"
                           r"|(^|/)ledger\.json$|\.snapshot\.json$"
                           r"|(^|/)[^/]*(?:case[-_ ]bank[-_ ]companion|reader[-_ ]packet)[^/]*$"
                           r"|\.(?:zip|tar|tgz|gz|bz2|xz|zst|7z|sqlite3?|db|age|gpg|jsonl)$")
# Content that looks like a live credential: the file is skipped (and listed), whether new or changed.
WIP_SECRET = re.compile(rb"-----BEGIN [A-Z ]*PRIVATE KEY-----|ghp_[A-Za-z0-9]{30,}|gh[ousr]_[A-Za-z0-9]{30,}"
                        rb"|github_pat_[A-Za-z0-9_]{30,}|sk-ant-[A-Za-z0-9_-]{20,}|xox[abposr]-[A-Za-z0-9-]{10,}"
                        rb"|AKIA[0-9A-Z]{16}")
WIP_DEFAULT_BRANCHES = ("main", "master")
# Other checkouts. Claude Code keeps worktrees in <repo>/.claude/worktrees/: a subagent's is agent-<id>, the
# session's own (EnterWorktree) has another name. A checkout inside the one being saved is never added to it: git
# would record it as a gitlink (mode 160000) that no .gitmodules names, and the branch then fails to check out in CI.
WIP_LEFT = "left alone"                    # state of an agent's worktree the hook was started in: not saved, not pushed
WIP_AGENT_TREE = re.compile(r"(^|/)\.claude/worktrees/agent-[^/]+$")
WIP_TREE_DIR = re.compile(r"((?:.*/)?\.claude/worktrees/[^/]+/).")
WIP_NOTE_SECS = 8.0                        # at most, in all, on describing the worktrees left alone: the time is the push's


def git(repo, *args, env=None, timeout=30, input=None, raw=False):
    r = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, timeout=timeout, input=input,
                       env=dict(os.environ, **(env or {}), GIT_TERMINAL_PROMPT="0", GIT_LITERAL_PATHSPECS="1"))
    if r.returncode:
        raise RuntimeError(f"git {args[0]}: {r.stderr.decode(errors='replace').strip()[-300:]}")
    return r.stdout if raw else r.stdout.decode(errors="surrogateescape")


def protected_content(data):
    if b"\0" in data or WIP_SECRET.search(data):
        return True
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return True
    return False


def origin_heads(repo, deadline, *, for_push=False):
    """Read live branch tips, checking that origin also names one push destination when publishing."""
    try:
        urls = git(repo, "remote", "get-url", "--all", "origin", timeout=2).splitlines()
        if len(urls) != 1 or (for_push and urls !=
                              git(repo, "remote", "get-url", "--push", "--all", "origin", timeout=2).splitlines()):
            raise ValueError
        listing = git(repo, "ls-remote", "--heads", "origin", timeout=max(0.1, min(20, deadline - time.monotonic())))
    except (RuntimeError, ValueError, subprocess.TimeoutExpired) as exc:
        reason = "could not read an unambiguous origin"
        raise RuntimeError(reason + (" with matching fetch and push URLs" if for_push else "")) from exc
    return dict(line.split("\t", 1)[::-1] for line in listing.splitlines() if "\t" in line)


def check_unpublished(repo, sha, heads, deadline):
    """Refuse to push protected material in history, even if it was removed before HEAD."""
    def read(*args, **kwargs):
        left = deadline - time.monotonic()
        if left <= 0:
            raise RuntimeError("out of time checking unpublished history")
        return git(repo, *args, timeout=min(15, left), **kwargs)

    tips = sorted(set(heads.values()))
    known = read("cat-file", "--batch-check=%(objectname) %(objecttype)",
                 input=("".join(tip + "\n" for tip in tips)).encode())
    bases = [line.split()[0] for line in known.splitlines() if line.endswith(" commit")]
    if not bases:
        raise RuntimeError("no current origin branch tip is available locally to bound the unpublished history")
    excluded = "".join(f"^{base}\n" for base in bases).encode()
    if WIP_SECRET.search(read("log", "--format=%B", sha, "--stdin", input=excluded, raw=True)):
        raise RuntimeError("unpublished history contains a commit message excluded from automatic publication")
    records = read("log", "-r", "--raw", "--no-abbrev", "--format=", "--no-renames", "--diff-merges=first-parent",
                   "-z", sha, "--stdin", input=excluded).split("\0")
    checked = set()
    for header, path in zip(records[0::2], records[1::2]):
        old_mode, mode, _old_oid, oid, _status = header.split()
        if mode == "160000" and old_mode != ":160000":
            raise RuntimeError("unpublished history introduces a gitlink excluded from automatic publication")
        if mode in ("000000", "160000"):  # deletion or existing submodule (not a blob in this repository)
            continue
        if WIP_SKIP_NAME.search(path):
            raise RuntimeError("unpublished history contains a path excluded from automatic publication")
        if oid in checked:
            continue
        if len(checked) >= WIP_MAX_FILES:
            raise RuntimeError("too many blobs in unpublished history to check automatically")
        checked.add(oid)
        if int(read("cat-file", "-s", oid)) > WIP_MAX_BYTES or protected_content(read("cat-file", "blob", oid, raw=True)):
            raise RuntimeError("unpublished history contains a blob excluded from automatic publication")


def gitlinks(listing):
    """The paths held as a gitlink (mode 160000: a commit of another repository, not a file) in the output of
    `git ls-files -s -z` or `git ls-tree -r -z`."""
    return {e.split("\t", 1)[1] for e in listing.split("\0") if e.startswith("160000 ") and "\t" in e}


def worktree_of(path, common):
    """True if `path` is a linked worktree of the repository whose shared git directory is `common`: its .git is a file
    naming a directory under <common>/worktrees/. Reads that one file and runs nothing in the checkout."""
    try:
        m = re.match(r"gitdir: (.+)", (Path(path) / ".git").read_text(errors="replace").strip())
        return bool(m) and os.path.realpath(os.path.join(path, m.group(1))).startswith(os.path.join(common, "worktrees") + os.sep)
    except OSError:                         # a .git directory (a clone of its own), or none
        return False


def checkout_note(path, deadline):
    """A checkout that is left alone, in a few words for the notice: its branch, its commit, and whether it holds
    uncommitted work. Reads only (`git status` without optional locks does not refresh that checkout's index). Asked
    only of checkouts whose git configuration is already trusted: git is not run inside a nested clone."""
    def ask(*args):
        r = subprocess.run(["git", "-C", str(path), *args], capture_output=True, text=True,
                           timeout=max(0.5, deadline - time.monotonic()), env=dict(os.environ, GIT_OPTIONAL_LOCKS="0"))
        return r.stdout.strip() if r.returncode == 0 else ""
    try:
        if deadline - time.monotonic() < 0.5 or os.path.realpath(ask("rev-parse", "--show-toplevel")) != os.path.realpath(path):
            return ""
        branch, head = ask("symbolic-ref", "--short", "-q", "HEAD"), ask("rev-parse", "--verify", "-q", "--short=12", "HEAD")
        dirty = len([x for x in ask("status", "--porcelain", "--no-renames", "-z").split("\0") if x])
    except Exception:  # noqa: BLE001
        return ""
    return ((f"branch `{branch}`" if branch else "no branch") + (f" @ `{head}`" if head else ", no commit yet")
            + (f", {dirty} uncommitted path(s)" if dirty else ", nothing uncommitted"))


def wip_repos(inp):
    """The repositories a session's work lives in: the project's, and the hook's working directory's if different.
    A secondary checkout is eligible only as a linked worktree of the project."""
    roots = []
    project = os.environ.get("CLAUDE_PROJECT_DIR")
    if not inp.get("repos") and not project:
        return roots
    for d in inp.get("repos") or (project, inp.get("cwd")):
        if not d:
            continue
        try:
            top = git(d, "rev-parse", "--show-toplevel", timeout=10).strip()
        except Exception:  # noqa: BLE001
            continue
        if top and top not in roots:
            roots.append(top)
    if len(roots) > 1:
        common = os.path.realpath(os.path.join(roots[0], git(roots[0], "rev-parse", "--git-common-dir").strip()))
        roots = [roots[0], *(path for path in roots[1:] if worktree_of(path, common))]
    return roots[:2]


def specialist_checkpoint(inp):
    """Read only the linked checkout with this hook's agent identity."""
    aid = inp["agent_id"]
    project = os.environ.get("CLAUDE_PROJECT_DIR")
    if not project or not re.fullmatch(r"[A-Za-z0-9_-]+", aid):
        return "Specialist checkout unavailable. Use the specialist's last verified checkpoint."
    deadline = time.monotonic() + WIP_NOTE_SECS
    try:
        root = Path(git(project, "rev-parse", "--show-toplevel", timeout=2).strip()).resolve()
        common = os.path.realpath(os.path.join(root, git(root, "rev-parse", "--git-common-dir", timeout=2).strip()))
        name = f"agent-{aid}"
        checkout = root if root.name == name else root / ".claude" / "worktrees" / name
        if checkout.is_symlink() or not worktree_of(checkout, common):
            return "Specialist worktree unavailable. Use the specialist's last verified checkpoint."
        branch = git(checkout, "branch", "--show-current", timeout=2).strip()
        head = git(checkout, "rev-parse", "--verify", "HEAD", timeout=2).strip()
        dirty = git(checkout, "status", "--porcelain", "-z", "--no-renames", timeout=2, env={"GIT_OPTIONAL_LOCKS": "0"})
        count = sum(bool(path) for path in dirty.split("\0"))
        text = f"Specialist worktree `{name}`: {count} uncommitted path(s). "
        if branch:
            ref = f"refs/heads/{branch}"
            upstream = git(checkout, "for-each-ref", "--format=%(upstream:remotename) %(upstream:remoteref)", ref,
                           timeout=2).strip()
            if upstream.startswith("origin refs/heads/"):
                ref = upstream.removeprefix("origin ")
            try:
                published = origin_heads(checkout, deadline).get(ref) == head
            except RuntimeError:
                published = False
            if published:
                return (text + f"Verified origin branch `{ref.removeprefix('refs/heads/')}` at `{head}`. "
                        f"Fetch that branch and check out the named commit.")
        return text + f"Local commit `{head}` has no verified matching origin branch tip. Use the specialist's last verified checkpoint."
    except (RuntimeError, subprocess.TimeoutExpired, OSError):
        return "Could not verify the specialist worktree checkpoint. Use the specialist's last verified checkpoint."


def save_wip_repo(repo, cid, sid, budget):
    """Save one repository's unfinished work as a WIP commit whose parent is HEAD (or this session's previous save),
    pushed (never forced) to the current branch, or to claude/wip-<cid>-<sid> when on a default branch or detached.
    Uses a temporary index: HEAD, the real index and the working tree are not touched. A checkout inside this one
    (an agent's worktree, a nested clone) is not added and not read into the save: it is listed as skipped. Returns a
    plain record."""
    t0 = time.monotonic()
    rec = {"repo": repo}
    head = git(repo, "rev-parse", "--verify", "HEAD").strip()
    branch = subprocess.run(["git", "-C", repo, "symbolic-ref", "--short", "-q", "HEAD"], capture_output=True,
                            text=True).stdout.strip()
    sid8 = re.sub(r"[^A-Za-z0-9]", "", sid)[:12] or "unknown"
    # A linked worktree keeps its save under a ref of its own (refs/worktree/ is per worktree): refs/cascade-wip/ is
    # shared by every worktree of a repository, and one's save would become the parent of another's.
    gitdir, common = (os.path.realpath(os.path.join(repo, git(repo, "rev-parse", x).strip()))
                      for x in ("--git-dir", "--git-common-dir"))
    suffix = "" if gitdir == common else "-" + hashlib.sha256(os.fsencode(gitdir)).hexdigest()[:8]
    own = f"claude/wip-{cid}-{sid8}{suffix}"
    target = branch if branch and branch not in WIP_DEFAULT_BRANCHES else own
    rec.update(base=head, branch=branch or None, target=target)
    local = f"refs/cascade-wip/{sid8}" if gitdir == common else f"refs/worktree/cascade-wip/{sid8}"
    parent = head
    prev = subprocess.run(["git", "-C", repo, "rev-parse", "--verify", "-q", local], capture_output=True,
                          text=True).stdout.strip()
    if prev and subprocess.run(["git", "-C", repo, "merge-base", "--is-ancestor", head, prev]).returncode == 0:
        parent = prev                       # a second stop in one session builds on its first save
    # What changed: tracked edits and deletions against the parent, and new files .gitignore does not exclude.
    changed = [p for p in git(repo, "diff", "--name-only", "-z", "--no-renames", parent).split("\0") if p]
    new = [p for p in git(repo, "ls-files", "-o", "--exclude-standard", "-z").split("\0") if p]
    take, skipped, loose, untracked, note_by = [], [], {}, set(new), t0 + WIP_NOTE_SECS
    protected = 0
    for p in changed + new:
        f = Path(repo) / p
        if p in untracked and (p.endswith("/") or (f.is_dir() and not f.is_symlink())):
            # The only directories `ls-files -o` names are repositories of their own (a .git file or directory): an
            # agent's worktree, a nested clone. Adding one would record a gitlink, not its files.
            note = checkout_note(f, note_by) if worktree_of(f, common) else ""
            skipped.append(f"{p} (another checkout{', ' + note if note else ''}: left alone, not saved)")
            continue
        tree_dir = WIP_TREE_DIR.match(p) if p in untracked else None
        if tree_dir:                        # what is left of a worktree whose .git is gone: still not the lead's files
            loose[tree_dir.group(1)] = loose.get(tree_dir.group(1), 0) + 1
            continue
        if WIP_SKIP_NAME.search(p):
            protected += 1
            continue
        if f.is_file() and not f.is_symlink():
            if f.stat().st_size > WIP_MAX_BYTES:
                skipped.append(f"{p} (over {WIP_MAX_BYTES // 1000} kB)")
                continue
            if protected_content(f.read_bytes()):
                protected += 1
                continue
        take.append(p)
    skipped += [f"{d} ({n} loose file(s) in a worktree directory: left alone, not saved)" for d, n in loose.items()]
    if protected:
        skipped.append(f"{protected} path(s) excluded by name, binary format or credential scan")
    if len(take) > WIP_MAX_FILES:
        skipped += [f"{p} (over {WIP_MAX_FILES} files)" for p in take[WIP_MAX_FILES:]]
        take = take[:WIP_MAX_FILES]
    with tempfile.TemporaryDirectory(prefix="cascade-wip-") as tmp:
        env = {"GIT_INDEX_FILE": str(Path(tmp) / "index")}
        git(repo, "read-tree", parent, env=env)
        here = [p for p in take if os.path.lexists(Path(repo) / p)]
        gone = [p for p in take if p not in here]
        if here:
            git(repo, "add", "-A", "--pathspec-from-file=-", "--pathspec-file-nul", env=env, input="\0".join(here).encode())
        if gone:
            git(repo, "rm", "-q", "--cached", "--ignore-unmatch", "--pathspec-from-file=-", "--pathspec-file-nul",
                env=env, input="\0".join(gone).encode())
        # Whatever the route (a checkout staged by `git add -A`, one that took a tracked file's place), no gitlink
        # the parent did not have: such a path goes back to what the parent holds. A submodule the parent tracks stays.
        had = gitlinks(git(repo, "ls-tree", "-r", "-z", parent))
        stray = sorted(gitlinks(git(repo, "ls-files", "-s", "-z", env=env)) - had)
        if stray:
            git(repo, "reset", "-q", parent, "--pathspec-from-file=-", "--pathspec-file-nul", env=env,
                input="\0".join(stray).encode())
            skipped += [f"{p} (another checkout: left alone, not saved; the path stays as the parent commit has it)"
                        for p in stray]
            if gitlinks(git(repo, "ls-files", "-s", "-z", env=env)) - had:
                raise RuntimeError("a checkout of another repository could not be kept out of the save: " + ", ".join(stray)[:200])
        tree = git(repo, "write-tree", env=env).strip()
        status = git(repo, "diff", "--cached", "--name-status", "--no-renames", parent, env=env).strip()
    rec["files"] = status.splitlines()
    rec["skipped"] = skipped
    if tree == git(repo, "rev-parse", f"{parent}^{{tree}}").strip():
        sha = parent                        # nothing uncommitted: still push any unpushed commits
    else:
        ident = {}
        if not subprocess.run(["git", "-C", repo, "config", "user.email"], capture_output=True, text=True).stdout.strip():
            ident = {"GIT_AUTHOR_NAME": "Cascade stop hook", "GIT_AUTHOR_EMAIL": "cascade-stop@invalid",
                     "GIT_COMMITTER_NAME": "Cascade stop hook", "GIT_COMMITTER_EMAIL": "cascade-stop@invalid"}
        msg = (f"WIP-SAVE {cid}: unfinished, unreviewed work saved at the compaction stop\n\n"
               f"Saved automatically by .claude/hooks/cascade_stop.py when session {sid} was compacted. Not reviewed,\n"
               f"not tested, not for merging as it stands: a successor recovers it (ENGINEERING.md §7) and finishes it.\n\n"
               f"{WIP_TRAILER}: {cid}\nCascade-WIP-Session: {sid}\nCascade-WIP-Base: {head}\n")
        sha = git(repo, "commit-tree", tree, "-p", parent, "-m", msg, env=ident).strip()
        git(repo, "update-ref", local, sha)  # kept locally too, so a failed push can be retried while the container lives
    rec["commit"] = sha
    deadline = t0 + budget
    try:
        heads = origin_heads(repo, deadline, for_push=True)
        if sha in heads.values():
            rec.update(state="nothing to save", target=next(
                ref.removeprefix("refs/heads/") for ref, tip in heads.items() if tip == sha))
            return rec
        check_unpublished(repo, sha, heads, deadline)
    except (RuntimeError, subprocess.TimeoutExpired, OSError) as exc:
        rec.update(state="NOT PUSHED", error=str(exc) if isinstance(exc, RuntimeError) else "publication check timed out or failed")
        return rec
    err = None
    for attempt in range(4):
        left = budget - (time.monotonic() - t0)
        if left < 5:
            err = err or "out of time"
            break
        try:
            git(repo, "push", "--no-follow-tags", "--recurse-submodules=no", "origin", f"{sha}:refs/heads/{target}",
                timeout=min(30, left))
            err = None
            break
        except Exception as e:  # noqa: BLE001
            detail = str(e)
            err = "git push failed or timed out"
            if "rejected" in detail or "non-fast-forward" in detail or "fetch first" in detail:
                if target == own:
                    break                   # never forced
                target = rec["target"] = own  # the branch moved on without this session: a branch of its own
                continue
            time.sleep(min(2 ** attempt, 4))
    rec["state"] = "pushed" if err is None else "NOT PUSHED"
    if not err:
        try:
            if origin_heads(repo, deadline, for_push=True).get(f"refs/heads/{target}") != sha:
                err = "the pushed commit could not be verified at the origin branch tip"
        except RuntimeError as exc:
            err = str(exc)
    if err:
        rec.update(state="NOT PUSHED", error=err)
    return rec


def save_wip(inp, cid, budget=60.0):
    sid = inp.get("session_id") or "unknown"
    t0, recs = time.monotonic(), []
    try:
        repositories = wip_repos(inp)
    except (RuntimeError, subprocess.TimeoutExpired) as exc:
        return [{"repo": inp.get("cwd") or ".", "state": "NOT SAVED", "error": str(exc)}]
    for repo in repositories:
        try:
            if WIP_AGENT_TREE.search(repo):
                # The hook's working directory is in an agent's worktree: that work is the agent's, not the
                # lead's unfinished work. Neither saved nor pushed; the notice says it was there.
                note = checkout_note(repo, time.monotonic() + WIP_NOTE_SECS)
                recs.append({"repo": repo, "state": WIP_LEFT, "note": "an agent's worktree" + (f", {note}" if note else "")
                             + ": the agent's work, not this session's, so neither saved nor pushed"})
                continue
            recs.append(save_wip_repo(repo, cid, sid, budget - (time.monotonic() - t0)))
        except Exception as e:  # noqa: BLE001 — a failure is recorded and shouted, never raised
            recs.append({"repo": repo, "state": "NOT SAVED", "error": f"{type(e).__name__}: {e}"[:400]})
    return recs


def wip_failed(recs):
    return [r for r in recs or [] if r.get("state") not in ("pushed", "nothing to save", WIP_LEFT)]


def wip_notice(recs):
    if not recs:
        return ""
    bad = wip_failed(recs)
    skipped = [x for r in recs for x in r.get("skipped", [])]
    left = [r for r in recs if r.get("state") == WIP_LEFT]
    if not bad:
        text = "\nUnfinished repository work was saved, unreviewed: " + "; ".join(
            f"{Path(r['repo']).name} → {r.get('target')} @ {r.get('commit', '')[:12]} on base {r.get('base', '')[:12]} ({r['state']})"
            for r in recs if r not in left)
        text += (". Name the branch and commit in your last message to Will. To take it up: git fetch origin <branch> && "
                 "git checkout -B <your-branch> <commit> && git reset --mixed <base>.")
    else:
        text = ("\nUNFINISHED WORK NOT SAVED (" + "; ".join(f"{Path(r['repo']).name}: {r.get('error', r.get('state'))}"
                for r in bad) + "). It survives only in this container. Retry once with the Bash command\n"
                "    python3 -I .claude/hooks/cascade_stop.py wip-save\n"
                "(the only shell command allowed now); if it still fails, tell Will at once (PushNotification) so it "
                "can be recovered before the container goes, and name the files.")
    if left:
        text += "\nLeft alone: " + "; ".join(f"{r['repo']} ({r.get('note')})" for r in left)
    if skipped:
        text += ("\nNot saved, deliberately (credentials, build products, size, other checkouts): "
                 + "; ".join(skipped[:20]))
    return text


def out(obj):
    print(json.dumps(obj))
    sys.exit(0)


def precompact(inp):
    cid = commission(inp)
    if not cid:
        sys.exit(0)
    m = marker(inp)
    m.parent.mkdir(parents=True, exist_ok=True)
    who = participant(inp, cid)
    rec = {"commission": cid, "session_id": inp.get("session_id"), "agent_id": inp.get("agent_id"),
           "participant_id": who, "trigger": inp.get("trigger"), "stopped_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "failed": {}}
    m.write_text(json.dumps(rec, indent=1))
    if not inp.get("agent_id") and phase(cid) == "E":
        # First, while the container is sure to be alive: the session's unfinished repository work.
        rec["wip"] = save_wip(inp, cid)
        m.write_text(json.dumps(rec, indent=1))
    elif inp.get("agent_id") and phase(cid) == "E":
        rec["checkpoint"] = specialist_checkpoint(inp)
    if not inp.get("agent_id"):
        _r, err = lab("commission_stop", {"commission": cid})
        if err:
            rec["failed"]["commission_stop"] = err
    m.write_text(json.dumps(rec, indent=1))
    sys.exit(0)


NOTICE = """CASCADE STOP: this session was compacted and is now STOPPED (commission {cid}, Owner's rule: compaction ends a
lead's session). Work from here only to stop properly:
1. Dispatch nothing. Wait for specialists already running.
2. Tell Will the commission stopped{name}. Then end.
Every other tool is refused until a NEW session starts (resuming this one does not clear the stop).{extra}"""
NAMED = (". You may name its workspace and the declarations you placed or changed; the mathematics is there. Give no "
         "account of the investigation")


def sessionstart(inp, event="SessionStart"):
    cid = commission(inp)
    if not cid:
        sys.exit(0)
    src = inp.get("source")
    if src == "compact" and marker(inp).exists():
        st = json.loads(marker(inp).read_text())
        extra = "".join(f"\nNOT done on the server ({k}: {v}): tell Will." for k, v in (st.get("failed") or {}).items())
        extra += wip_notice(st.get("wip"))
        if st.get("checkpoint"):
            text = (f"CASCADE STOP: this engineering specialist session was compacted ({cid}). "
                    f"{st['checkpoint']} Tell your lead which work is recoverable, then end.{extra}")
            out({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": text}})
        text = NOTICE.format(cid=cid, extra=extra, name=NAMED if phase(cid) in ("A", "B", "C") else "")
        out({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": text}})
    if src == "startup":
        ph = phase(cid)
        skill = {"A": "phase-a-investigator", "B": "phase-b-synthesizer", "C": "phase-c-consolidator"}.get(ph)
        lines = [f"Cascade commission {cid}: Phase {ph} — load the {skill} skill if you lead it." if skill else
                 f"Cascade commission {cid}" + (" (engineering)." if ph == "E" else ".")]
        if ph in ("A", "B", "C"):
            lines.append("The question is the brief in commission_status. The mathematics is in the corpus: landscape "
                         "shows its developments, development(name) opens one and search_theorems finds statements.")
        if ph == "C":
            lines.append("Phase C works on one corpus revision: every call that names this commission reads that "
                         "revision's edition, never production. Its changes live in the commission's workspaces "
                         "(workspace_list)" + (" (a trial of the C route: CT numbers never take a live C number)."
                                               if cid.startswith("CT-") else "."))
        r, err = lab("commission_status", {"commission": cid})
        if r is None:
            lines.append(f"Could not read the commission from the server ({err}). If it is new, register it with "
                         f"commission_open; otherwise tell Will.")
        else:
            c = r["commission"]
            if c["state"] == "open":
                lines.append("State: open. commission_status with your participant_id lists the participants issued. "
                             "Issue each specialist an id with participant_issue before dispatching it.")
            else:
                lines.append(f"State: {c['state']}. " + (
                    f'If you lead it and the work goes on, reopen it: commission_close(commission="{cid}", reopen=true, '
                    'participant_id="lead").' if ph == "E" else
                    "Its lead does not reopen it: if Will has asked you to lead this commission itself, tell him it has to be "
                    "reopened first, by him or by the chat that commissions the work.") + " New work opens a commission of its own.")
            more = brief(cid) if c["state"] == "open" else []
            told(inp, more)
            lines += more
        out({"hookSpecificOutput": {"hookEventName": event, "additionalContext": "\n".join(lines)}})
    sys.exit(0)


def brief(cid, budget=8000):
    """The questions a session is asked to send specialists for, and, for engineering, commissions left open (session_brief).
    Says nothing when there is nothing, or when the server does not answer: a question waits on the server."""
    r, _err = lab("session_brief", {"commission": cid})
    lines, q = [], (r or {}).get("questions") or {}
    if q.get("unsettled"):
        lines.append(f"Comparisons of the mathematics left {q['unsettled']} question(s) unsettled in this commission's "
                     f"view, {q['awaiting_a_specialist']} of them waiting for a specialist:")
        lines += [f"- {x}" for x in q.get("questions") or ()]
    p = (r or {}).get("packet") or {}
    if isinstance(p.get("dispatch"), dict):
        role = p["asks"]
        lines.append(f"If you lead this commission and can dispatch specialists, send cascade-{role} for {p['key']} now, in the "
                     f"background, and go on with your own work: participant_issue(commission=\"{cid}\", role=\"{role}\", "
                     f"purpose=\"{p['key']}\", issuer_participant=\"lead\"), then the agent with that participant id, the "
                     "commission and the packet below. It does not wait on you and you do not judge its question. Take "
                     "the others in the same way, once each: residual_questions(commission, participant_id, key) gives "
                     "a packet. If you cannot dispatch, leave them: they stay on the server.")
        text = json.dumps(p, ensure_ascii=False)
        lines.append(text if len(text) <= budget else
                     f"(The packet is long; the specialist reads it with residual_questions(key=\"{p['key']}\").)")
    if r and r.get("quiet"):
        n, ids = r["quiet"]["count"], r["quiet"]["commissions"]
        lines.append(f"Open with no call for a day: {', '.join(ids)}" + (f" and {n - len(ids)} earlier" if n > len(ids) else "")
                     + ". Stop one that is finished with commission_stop; nothing is owed on them.")
    return lines


def posttooluse(inp):
    """After workspace_publish: the questions that are waiting, each told to a session once."""
    if not (inp.get("tool_name") or "").endswith("__workspace_publish") or inp.get("agent_id"):
        sys.exit(0)
    cid = commission(inp) or canonical(((inp.get("tool_input") or {}).get("commission")) or "")
    seen = STATE / "told" / re.sub(r"[^A-Za-z0-9_.-]", "_", inp.get("session_id") or "unknown")
    lines = brief(cid) if cid else []
    new = set(re.findall(r"\bQ-[0-9a-f]{16}\b", "\n".join(lines)))
    if new - (set(seen.read_text().split()) if seen.exists() else set()):
        told(inp, lines)
        out({"hookSpecificOutput": {"hookEventName": "PostToolUse", "additionalContext": "\n".join(lines)}})
    sys.exit(0)


def told(inp, lines):
    seen = STATE / "told" / re.sub(r"[^A-Za-z0-9_.-]", "_", inp.get("session_id") or "unknown")
    seen.parent.mkdir(parents=True, exist_ok=True)
    with open(seen, "a") as f:
        f.write("\n".join(re.findall(r"\bQ-[0-9a-f]{16}\b", "\n".join(lines))) + "\n")


def first_prompt(inp):
    """UserPromptSubmit: the session-start note, given on the FIRST prompt that names a commission. At SessionStart
    the launch prompt is not in the transcript yet, so only $CASCADE_COMMISSION can be seen there."""
    m = CID_LINE.search(inp.get("prompt") or "")
    seen = STATE / "announced" / re.sub(r"[^A-Za-z0-9_.-]", "_", inp.get("session_id") or "unknown")
    if not m or inp.get("agent_id") or seen.exists():
        sys.exit(0)
    seen.parent.mkdir(parents=True, exist_ok=True)
    seen.write_text(canonical(m.group(1)))
    os.environ["CASCADE_COMMISSION"] = canonical(m.group(1))
    sessionstart(dict(inp, source="startup"), event="UserPromptSubmit")


# In a Phase C session, the Cascade Lab tools that read or write commission-scoped state must name the session's own
# commission: the gateway answers such a call from the commission's corpus revision, while a call naming none would
# reach production. Tools without a commission parameter are not listed.
C_SCOPED = re.compile(r"__(?:sweep_\w+|bank_(?!status$)\w+|workspace_(?:create|publish|retire|sync)"
                      r"|file_(?:write|edit)|commission_(?:open|status|stop|amend)|participant_issue|question_answer"
                      r"|release_workspace_create|landscape|development|opening_leads|residual_questions|existing|migrate"
                      r"|search_theorems|inspect_definition|trace_dependencies|first_reading|review_declaration)$")


def phase_c_guard(inp):
    """Deny a commission-scoped Cascade Lab call from a Phase C session unless it names the session's own commission.
    Any other would attribute this session's work to it (or, naming none, reach production)."""
    name = inp.get("tool_name") or ""
    if "Cascade_Lab__" not in name or not C_SCOPED.search(name):
        return
    cid = commission(inp)
    if not cid or phase(cid) != "C":
        return
    named = (inp.get("tool_input") or {}).get("commission")
    named = canonical(named.strip()) if isinstance(named, str) and CID.fullmatch(named.strip()) else None
    tool = name.split("__")[-1]
    if named == cid:
        return
    if named:
        why = f"{tool} names {named}; this session works in {cid}. Pass commission=\"{cid}\"."
    else:
        why = (f"{tool} must name it: pass commission=\"{cid}\" (and your participant_id). Without "
               "it the call would reach production.")
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE PHASE C: this session works in commission {cid}'s corpus revision. " + why)}})


# Reads of other sessions' transcripts and of published artifacts, by whatever connector. A calendar also has events, and
# a terminal tool sessions of its own: those are neither.
ELSEWHERE = re.compile(r"^mcp__(?!.*(?:calendar|commander)).*__(list_events|get_event|list_sessions|get_session"
                       r"|list_artifacts|read_artifact|read_shared_artifact)$", re.I)

# The same reads from a shell: issues, and the commits and branches of other commissions.
SHELL_ELSEWHERE = re.compile(r"\bgh\b[^|;&\n]*?(?:\bsearch\b|/(?:issues|branches|commits|git|compare)\b|\s(?:issue|browse)\s)"
                             r"|\bgit\b[^|;&\n]*?(?:\bls-remote\b|\blab/([A-Za-z0-9._-]+))", re.I)


def research_guard(inp):
    """Deny those reads in a research commission, whose investigators work from the mathematics, the evidence and the
    question. A session may still read about itself and its own branch, and talk with its specialists."""
    if inp.get("tool_name") == "Bash":
        cid = (commission(inp) or "").lower()
        found = SHELL_ELSEWHERE.finditer(str((inp.get("tool_input") or {}).get("command") or ""))
        if phase(cid.upper()) in ("A", "B", "C", "D") and any(
                not (x[1] and re.fullmatch(re.escape(cid) + r"(?:[._-].*)?", x[1].lower())) for x in found):
            out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                        "permissionDecisionReason": "A research commission does not read issues, or the branches and commits of other "
                                                                    "work; the corpus, the case bank and your commission's own branch are what there is."}})
        return
    m = ELSEWHERE.match(inp.get("tool_name") or "")
    if not m or phase(commission(inp) or "") not in ("A", "B", "C", "D"):
        return
    if m[1].lower() in ("list_events", "get_event", "get_session"):
        other = (inp.get("tool_input") or {}).get("session_id")
        own = os.environ.get("CLAUDE_CODE_REMOTE_SESSION_ID") or ""
        if (m[1].lower() == "get_session" and not other) or (own and str(other).split("_")[-1] == own.split("_")[-1]):
            return
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": "A research commission does not read other sessions or published artifacts; "
                                                            "work from the corpus, the case bank and the question in commission_status."}})


def pretooluse(inp):
    m = marker(inp)
    if not m.exists():
        research_guard(inp)
        phase_c_guard(inp)
        sys.exit(0)
    name = inp.get("tool_name") or ""
    st = json.loads(m.read_text())
    if (name == "Bash" and not inp.get("agent_id") and wip_failed(st.get("wip"))
            and WIP_RETRY.fullmatch(((inp.get("tool_input") or {}).get("command") or "").strip())):
        sys.exit(0)                         # the one shell command a stopped CE lead may run: retry a failed save
    if name in ALLOW_EXACT or name.endswith(ALLOW_SUFFIX):
        sys.exit(0)
    who = "This specialist" if inp.get("agent_id") else "This session"
    allowed = ("reading, commission_status, waiting for running specialists and "
               + ("a last message to your lead." if inp.get("agent_id") else "telling Will. Then end."))
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE STOP: {who} was compacted at {st.get('stopped_at')} and is stopped "
                                    f"(commission {st.get('commission')}). Refused: {name}. Allowed now: {allowed}")}})


WIP_RETRY = re.compile(r'python3 -I (?:"?\$CLAUDE_PROJECT_DIR"?/)?\.claude/hooks/cascade_stop\.py wip-save')


def wip_retry():
    """`cascade_stop.py wip-save`: a stopped CE lead retries a failed save (the only shell command allowed then).
    Finds its own marker (the newest one with a failed save), saves again and updates the marker."""
    marks = sorted((p for p in STOPPED.glob("*.json") if "__" not in p.name), key=lambda p: p.stat().st_mtime,
                   reverse=True)
    for mk in marks:
        st = json.loads(mk.read_text())
        if wip_failed(st.get("wip")):
            break
    else:
        print("No failed save to retry.")
        sys.exit(0)
    cid, sid = st["commission"], st.get("session_id") or "unknown"
    st["wip"] = save_wip({"session_id": sid, "repos": [r["repo"] for r in st["wip"]]}, cid, budget=90.0)
    mk.write_text(json.dumps(st, indent=1))
    print(wip_notice(st["wip"]).strip())
    sys.exit(0)


if __name__ == "__main__":
    if sys.argv[1:] == ["wip-save"]:
        wip_retry()
    inp = read_input()
    {"PreCompact": precompact, "SessionStart": sessionstart, "PreToolUse": pretooluse,
     "PostToolUse": posttooluse,
     "UserPromptSubmit": first_prompt}.get(
        inp.get("hook_event_name") or (sys.argv[1] if len(sys.argv) > 1 else ""), lambda _: sys.exit(0))(inp)
