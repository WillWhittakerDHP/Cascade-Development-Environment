#!/usr/bin/env python3
"""Compaction ends a Cascade lead's (or specialist's) session. Claude Code hook, one script for four events:

  PreCompact      write a "stopped" marker for this agent (lead: session_id; specialist: session_id + agent_id),
                  file the transcript to the lab under the commission, and (lead only) stop the commission there.
  SessionStart    matcher compact: inject the stop notice. matcher startup: name the phase skill from the commission
                  number's letter and list unread returns (and the predecessor's). Phase A and B keep their
                  mathematics in the cards: no handoff is written or pointed to, and no lead report is filed.
  PreToolUse      while this agent's marker exists, refuse everything except what is needed to stop properly.

Engineering (CE) leads: before stopping, PreCompact saves the session's unfinished repository work (uncommitted edits,
new files, deletions and unpushed commits) as one WIP commit on top of HEAD, pushes it to the session's branch, and
files a `wip-save-…` return naming it (see save_wip). The local branch, index and working tree are left as they were.
Agents' worktrees and other nested checkouts are not the lead's files: they are left alone and listed in the return.
Engineering specialists checkpoint their own work as they go. At compaction the hook can record the live origin
branch tip of a recognized specialist worktree. It never publishes a specialist's files or commits.

Acts ONLY in a commission session: $CASCADE_COMMISSION, or a line "Commission: B3-A14" in the session's first user
message. Any other session (engineering, chat) is untouched. Talks to the lab over REST with $CASCADE_LAB_URL and
$CASCADE_LAB_TOKEN; without them the marker and the guard still work and the notice says what could not be filed.
Owner's decisions (DESIGN_COMMISSIONS.md): specialists stop too; only a new session clears a marker.
"""
import base64
import gzip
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

CID = re.compile(r"\b(?:B\d{1,2}-[AB]-?\d{2,3}|C[ET]-?\d{2,3}|[ABC]\d{3})\b")  # B3-A14 (B3-A-14 as ChatGPT writes it), CE-01, C001, CT-01
CID_LINE = re.compile(r"(?im)^[\s>*#_`-]*commission(?:\s+(?:id|number|no\.?))?[\s*_`]*[:\-\u2014][\s*_`]*(B\d{1,2}-[AB]-?\d{2,3}|C[ET]-?\d{2,3}|[ABC]\d{3})\b")
STATE = Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade")
STOPPED = STATE / "stopped"
# What a stopped agent may still do: read, read the commission, file returns (a specialist's own; a lead files those of
# specialists still running), post the handoff (not in Phase A or B), wait for running specialists, and tell Will.
ALLOW_EXACT = {"Read", "Grep", "Glob", "LS", "NotebookRead", "TaskGet", "TaskList", "TaskOutput", "BashOutput", "ToolSearch",
               "SendUserMessage", "PushNotification"}
ALLOW_SUFFIX = ("__commission_status", "__return_file", "__return_mark", "__file_read", "__file_list", "__lab_status")
HANDOFF = "__handoff_post"                 # allowed after a stop only outside Phase A and B
# The one exception to "dispatch nothing" (Owner, 7 Dec 2026): a stopped LEAD may issue and dispatch one archivist
# for preservation. Specialists may not.
ARCHIVIST = "cascade-archivist"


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
    """A, B, C, E (engineering) or None (recovery RR-…), from the number: A001/B001/C001, B3-A14, CE-01, CT-01 (a
    Phase C trial), RR-13."""
    if re.fullmatch(r"[ABC]\d{3}", cid):
        return cid[0]
    if cid.startswith("CT-"):
        return "C"
    m = re.fullmatch(r"B\d{1,2}-([AB])\d{2,3}", cid)
    if m:
        return m.group(1)
    return "E" if cid.startswith("CE-") else None


def cards_only(cid):
    """Phase A, B and C mathematical commissions: the mathematics lives in the cards (for C, in its working edition's
    cards) and, where a commission has a revision of a maintained subject, at that subject's passages in the
    commission's workspace; no lead handoff or lead report."""
    return phase(cid) in ("A", "B", "C")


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


# ---- Engineering: saving unfinished work at the stop (CE-29) ------------------------------------------------------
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
# Other checkouts (CE-33). Claude Code keeps worktrees in <repo>/.claude/worktrees/: a subagent's is agent-<id>, the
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
    """A checkout that is left alone, in a few words for the return: its branch, its commit, and whether it holds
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
        return "Specialist checkout unavailable. Recover the checkpoint from the specialist's return."
    deadline = time.monotonic() + WIP_NOTE_SECS
    try:
        root = Path(git(project, "rev-parse", "--show-toplevel", timeout=2).strip()).resolve()
        common = os.path.realpath(os.path.join(root, git(root, "rev-parse", "--git-common-dir", timeout=2).strip()))
        name = f"agent-{aid}"
        checkout = root if root.name == name else root / ".claude" / "worktrees" / name
        if checkout.is_symlink() or not worktree_of(checkout, common):
            return "Specialist worktree unavailable. Recover the checkpoint from the specialist's return."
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
                # The hook's working directory is in an agent's worktree: that work is the agent's to return, not the
                # lead's unfinished work. Neither saved nor pushed; the return says it was there.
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


def wip_text(cid, recs):
    """The return a successor finds in commission_status: where the work is, what it holds, how to recover it."""
    lines = [f"Unfinished engineering work of {cid}, saved by the stop hook at compaction. It is NOT reviewed or "
             "approved: recover it, check it, and finish it. Recovery (exact state, on the original base):",
             "", "    git fetch origin <target> && git checkout -B <your-branch> <commit> && git reset --mixed <base>",
             "", "(`base` is the stopped session's HEAD, its own commits included; when `commit` equals `base` the "
             "work was already committed and only needed pushing). To carry it onto a newer base instead: "
             "`git diff <base> <commit> | git apply --3way`.", ""]
    for r in recs:
        lines.append(f"- repo {Path(r['repo']).name}: {r.get('state')}"
                     + (f"; target `{r['target']}`, commit `{r['commit']}`, base `{r['base']}`" if r.get("commit") else "")
                     + (f"; {r['note']}" if r.get("note") else "") + (f"; error: {r['error']}" if r.get("error") else ""))
        lines += [f"    {x}" for x in r.get("files", [])[:200]]
        lines += [f"    not saved: {x}" for x in r.get("skipped", [])]
    return "\n".join(lines)


def wip_notice(recs):
    if not recs:
        return ""
    bad = wip_failed(recs)
    skipped = [x for r in recs for x in r.get("skipped", [])]
    left = [r for r in recs if r.get("state") == WIP_LEFT]
    if not bad:
        text = "\nUnfinished repository work was saved for a successor: " + "; ".join(
            f"{Path(r['repo']).name} → {r.get('target')} @ {r.get('commit', '')[:12]} ({r['state']})" for r in recs
            if r not in left)
        text += ". Name it in the handoff (target branch and commit)."
    else:
        text = ("\nUNFINISHED WORK NOT SAVED (" + "; ".join(f"{Path(r['repo']).name}: {r.get('error', r.get('state'))}"
                for r in bad) + "). It survives only in this container. Retry once with the Bash command\n"
                "    python3 -I .claude/hooks/cascade_stop.py wip-save\n"
                "(the only shell command allowed now); if it still fails, tell Will at once (PushNotification) so it "
                "can be recovered before the container goes, and list the files in the handoff.")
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
           "filed": {}}
    m.write_text(json.dumps(rec, indent=1))
    t0 = time.monotonic()
    if not inp.get("agent_id") and phase(cid) == "E":
        # First, while the container is sure to be alive: the session's unfinished repository work (CE-29).
        rec["wip"] = save_wip(inp, cid)
        m.write_text(json.dumps(rec, indent=1))
        r, err = lab("return_file", {"commission": cid, "participant_id": "lead", "compacted": True,
                                     "report_request_id": "wip-save-" + re.sub(r"[^A-Za-z0-9]", "", inp.get("session_id") or "x")[:12],
                                     "text": wip_text(cid, rec["wip"])}, timeout=20)
        rec["filed"]["wip_return"] = r or {"error": err}
    elif inp.get("agent_id") and phase(cid) == "E":
        rec["checkpoint"] = specialist_checkpoint(inp)
        if who:
            request_id = re.sub(r"[^A-Za-z0-9_-]", "", marker(inp).stem)[:48]
            r, err = lab("return_file", {"commission": cid, "participant_id": who, "compacted": True,
                                         "report_request_id": f"git-checkpoint-{request_id}",
                                         "text": rec["checkpoint"]}, timeout=20)
            rec["filed"]["checkpoint_return"] = r or {"error": err}
    path = inp.get("agent_transcript_path") or inp.get("transcript_path")
    try:
        raw = Path(path).read_text(encoding="utf-8", errors="ignore") if path else ""
    except OSError:
        raw = ""
    if raw:
        gz = gzip.compress(raw.encode("utf-8"), 6)
        cut = 0
        while len(gz) * 4 // 3 > 7_500_000:          # the server takes 8 MB per request: keep the LATEST part
            cut = cut + max(1, len(raw) // 5) if cut else len(raw) // 5
            gz = gzip.compress(raw[cut:].encode("utf-8"), 6)
        r, err = lab("commission_transcript", {"commission": cid, "session_id": inp.get("session_id") or "unknown",
                                               "agent_id": inp.get("agent_id"), "participant_id": who,
                                               "trigger": inp.get("trigger"), "truncated_head_chars": cut,
                                               "transcript_gz_b64": base64.b64encode(gz).decode()},
                 timeout=max(20, 120 - (time.monotonic() - t0)))   # the PreCompact hook has 150 s in all
        rec["filed"]["transcript"] = r or {"error": err}
    if not inp.get("agent_id"):
        r, err = lab("commission_stop", {"commission": cid, "reason": f"lead session {inp.get('session_id')} compacted "
                                         f"({inp.get('trigger') or 'auto'})"})
        rec["filed"]["commission_stop"] = r or {"error": err}
    m.write_text(json.dumps(rec, indent=1))
    sys.exit(0)


NOTICE = """CASCADE STOP: this session was compacted and is now STOPPED (commission {cid}, Owner's rule: compaction ends a
lead's session). Work from here only to stop properly:
1. Write or update the handoff with handoff_post (commission {cid}, participant_id lead): the state of the question,
   provisional claims and why, rivals kept apart, open threads, draw/seal/review ids.
2. Hand preservation to the archivist: issue it with participant_issue (role archivist), then dispatch ONE
   cascade-archivist with "Mode: PRESERVE", "Commission: {cid}" and its participant id. It rebuilds what it needs
   from the commission; give it nothing else. Dispatch nothing else. Wait for specialists already running and make
   sure each filed its return (return_file). If you can't, skip this step: the commission stays listed as
   preservation outstanding.
3. Tell Will the commission stopped and where the handoff is. Then end.
Every other tool is refused until a NEW session starts (resuming this one does not clear the stop).{extra}"""

# Phase A and B (Owner, 9 Dec 2026): the mathematics is in the cards, so stopping writes no handoff and no report.
NOTICE_CARDS = """CASCADE STOP: this session was compacted and is now STOPPED (commission {cid}, Owner's rule: compaction ends a
lead's session). Work from here only to stop properly:
1. If a question or opening worth keeping is not yet in a card, or at its passage in a subject's revision (a
   question, extension, conjecture, missing connection or limitation), file it for the archivist: return_file
   (commission {cid}, participant_id lead,
   report_request_id openings-1). For each: what it asks, why it matters, what is known, what it connects to.
   Mathematics only, no account of the run; successors never see it. If there is none, skip this.
2. Hand preservation to the archivist: issue it with participant_issue (role archivist), then dispatch ONE
   cascade-archivist with "Mode: PRESERVE", "Commission: {cid}" and its participant id. It puts the commission's
   mathematics, your openings included, into the cards from the commission itself; give it nothing else (no account
   of your work). Dispatch nothing else. If you can't, skip this step: the commission stays listed as preservation
   outstanding.
3. Wait for specialists already running and make sure each filed its return (return_file, under its own id).
4. Tell Will the commission stopped. You may list the cards you created, compressed, revised or otherwise touched
   (current card ids; a deleted card only briefly described, unlinked), and the passages you changed in a
   subject's revision (workspace, subject §passage). Nothing more: no handoff, no lead report, no summary card or
   successor memo. Then end.
Every other tool is refused until a NEW session starts (resuming this one does not clear the stop).{extra}"""


def sessionstart(inp, event="SessionStart"):
    cid = commission(inp)
    if not cid:
        sys.exit(0)
    src = inp.get("source")
    if src == "compact" and marker(inp).exists():
        st = json.loads(marker(inp).read_text())
        bad = [k for k, v in st.get("filed", {}).items() if isinstance(v, dict) and v.get("error")]
        extra = ("\nNOT filed to the lab (" + ", ".join(bad) + "): tell Will.") if bad else ""
        extra += wip_notice(st.get("wip"))
        if st.get("checkpoint"):
            text = (f"CASCADE STOP: this engineering specialist session was compacted ({cid}). "
                    f"{st['checkpoint']} File your outstanding return under your own participant id and tell Will "
                    f"which work is recoverable, then end.{extra}")
            out({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": text}})
        text = (NOTICE_CARDS if cards_only(cid) else NOTICE).format(cid=cid, extra=extra)
        if phase(cid) == "C":
            text += ("\nPhase C: the archivist's PRESERVE keeps partial work, broken callers and late returns in the "
                     "edition against the versions they were made on; it never enacts. A subject's revision is "
                     "already in the commission's workspace on the server: you can still read it (file_read, "
                     "file_list) and can no longer write to it, so what is not yet at its passage goes in the "
                     "openings return. A fresh lead of the continuing commission finishes the reconstruction.")
        out({"hookSpecificOutput": {"hookEventName": "SessionStart", "additionalContext": text}})
    if src == "startup":
        ph, cards = phase(cid), cards_only(cid)
        skill = {"A": "phase-a-investigator", "B": "phase-b-synthesizer", "C": "phase-c-consolidator"}.get(ph)
        lines = [f"Cascade commission {cid}: Phase {ph} — load the {skill} skill if you lead it." if skill else
                 f"Cascade commission {cid}" + (" (engineering)." if ph == "E" else ".")]
        if cards:
            lines.append("The question is the brief in commission_status. The mathematics is in the current cards "
                         "(research_on for the question's concepts). A card that shows `maintained` has been taken "
                         "up by a maintained subject (CascadeMemory/): read the passages it names for what the "
                         "subject carries, and the card for what stays with it. Leads write no handoff and file no "
                         "report.")
        if ph == "C":
            lines.append("Phase C works in its working edition: every call that names this commission reaches the "
                         "edition's cards (commission_status shows its store), never production. Its Lean lives in "
                         "the commission's workspaces (workspace_list), and so does its revision of a maintained "
                         "subject (memory.py revision status there, run with python_script, gives its state). "
                         "Unfinished work is recovered from the edition, the workspaces and the returns, not from "
                         "any transcript"
                         + (" (a trial of the C route: CT numbers never take a live C number)." if cid.startswith("CT-")
                            else "."))
        r, err = lab("commission_status", {"commission": cid})
        if r is None:
            lines.append(f"Could not read the commission from the lab ({err}). If it is new, register it with "
                         f"commission_open; otherwise tell Will.")
        else:
            c = r["commission"]
            lines.append(f"State: {c['state']}. Participants issued: {', '.join(p['id'] for p in c['participants'])}. "
                         f"Issue each specialist an id with participant_issue before dispatching it.")
            if r.get("handoff") and not cards:
                lines.append("This commission has a handoff from an earlier session; read it with commission_status.")
            if r.get("unread"):
                lines.append(f"Unread {'specialist ' if cards else ''}returns: {r['unread']} (commission_status "
                             f"lists them, unread first).")
            out_ = (r.get("preservation") or {}).get("outstanding")
            if out_:
                lines.append("Preservation outstanding here (" + "; ".join(out_) + "): an archivist can take it with "
                             "Mode: PRESERVE when convenient.")
            p = r.get("predecessor")
            if p:
                pp, _e = lab("commission_status", {"commission": p["commission"]})
                pout = ((pp or {}).get("preservation") or {}).get("outstanding")
                if pout:
                    lines.append(f"Preservation outstanding in {p['commission']} (" + "; ".join(pout) + "): an "
                                 "archivist can take it with Mode: PRESERVE when convenient.")
                if cards:
                    lines.append(f"It continues {p['commission']}: its brief and {len(p['unread_returns'])} specialist "
                                 f"return(s) not yet taken up are in commission_status; mark those you take up with "
                                 f"return_mark (taken_up=true).")
                else:
                    lines.append(f"It continues {p['commission']}: its handoff and {len(p['unread_returns'])} return(s) "
                                 f"not yet taken up are in commission_status; mark them with return_mark (taken_up=true).")
        out({"hookSpecificOutput": {"hookEventName": event, "additionalContext": "\n".join(lines)}})
    sys.exit(0)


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


# In a Phase C session, the Cascade Lab tools that read or write commission-scoped state must name a Phase C
# commission: the gateway routes such a call to the commission's working edition (and its own sweep ledger), while
# a call naming none would reach production (CE-23). Tools without a commission parameter are not listed.
C_SCOPED = re.compile(r"__(?:research_(?!schema$|status$)\w+|sweep_\w+|bank_(?!status$)\w+|workspace_(?:create|publish|retire|sync)"
                      r"|file_(?:write|edit)|commission_(?:open|status|stop)|participant_issue|return_(?:file|mark)"
                      r"|release_workspace_create)$")


CHAINS = STATE / "c-chains"
WALK_SECS = 6.0
# What a successor may do under a predecessor's commission: read its material and mark its returns as taken up.
# Everything else (records, revisions, relations, reviews, returns, participants, workspace and file writes, sweep
# marks, bank calls) is attributed to whoever it names, so it must name the session's own commission. An inherited
# probe is edited under the successor's own commission: the guard looks only at the commission named, not at whose
# workspace it is.
PRED_OK = re.compile(r"__(?:commission_status|return_mark|research_(?:on|search|get|history|between|partners|grounds"
                     r"|changes|log|view|validate|reuse))$")


def c_chain(cid):
    """The session's own Phase C commission and the ones it continues (its predecessors in the same reconstruction),
    nearest first. Read from commission_status(...).commission.continues, walked back, and cached under
    $CASCADE_HOME/c-chains/<cid>.json: a commission's `continues` is fixed when it is opened. If the lab cannot be
    reached the chain is the session's own commission only and nothing is cached (fails closed: a predecessor is
    refused until the lab answers, never a stranger accepted)."""
    f = CHAINS / f"{re.sub(r'[^A-Za-z0-9_.-]', '_', cid)}.json"
    try:
        chain = json.loads(f.read_text()).get("chain")
        if isinstance(chain, list) and chain and chain[0] == cid:
            return chain
    except (OSError, ValueError, AttributeError):
        pass
    chain, cur = [cid], cid
    deadline = time.monotonic() + WALK_SECS  # well inside the PreToolUse hook's 10 s: a timed-out hook lets the call through
    while len(chain) < 20:
        left = deadline - time.monotonic()
        if left < 0.5:
            return [cid] if len(chain) == 1 else chain  # out of time: fail closed, cache nothing
        r, err = lab("commission_status", {"commission": cur}, timeout=min(3.0, left))
        if err or not isinstance(r, dict):
            return [cid] if len(chain) == 1 else chain  # partial walks are not cached
        nxt = ((r.get("commission") or {}).get("continues") or "").strip()
        if not nxt or not CID.fullmatch(nxt) or phase(canonical(nxt)) != "C" or canonical(nxt) in chain:
            break
        cur = canonical(nxt)
        chain.append(cur)
    try:
        CHAINS.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps({"chain": chain, "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}))
    except OSError:
        pass
    return chain


def phase_c_guard(inp):
    """Deny a commission-scoped Cascade Lab call from a Phase C session unless it names the session's own commission.
    A predecessor in the same reconstruction (one this commission continues) may be named only to read its material
    or mark its returns taken up (PRED_OK); new work under it is refused. Any other commission, Phase C or not, is
    refused: it would attribute this reconstruction's work to another one (or, naming none, reach production)."""
    name = inp.get("tool_name") or ""
    if "Cascade_Lab__" not in name or not C_SCOPED.search(name):
        return
    cid = commission(inp)
    if not cid or phase(cid) != "C":
        return
    named = (inp.get("tool_input") or {}).get("commission")
    named = canonical(named.strip()) if isinstance(named, str) and CID.fullmatch(named.strip()) else None
    tool = name.split("__")[-1]
    ti = inp.get("tool_input") or {}
    if tool == "return_mark" and ti.get("by_commission") is not None:
        # return_mark attributes the uptake to by_commission (first come, then Conflict on the server): it must be
        # this session's own commission, whichever commission's returns are being marked.
        by = ti.get("by_commission")
        by = canonical(by.strip()) if isinstance(by, str) and CID.fullmatch(by.strip()) else by
        if by != cid:
            out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                        "permissionDecisionReason": (
                                            f"CASCADE PHASE C: this session works in commission {cid}. return_mark "
                                            f"records the uptake under by_commission={by!r}; pass "
                                            f"by_commission=\"{cid}\". Returns are taken up only by the commission "
                                            "that uses them.")}})
    if named == cid:
        return
    chain = c_chain(cid) if named and phase(named) == "C" else [cid]
    if named in chain and PRED_OK.search(name):
        return
    if named in chain:
        why = (f"{tool} under {named} would attribute new work to the predecessor. This session ({cid}) may read "
               f"{named}'s material and mark its returns taken up; everything it writes (records, revisions, "
               f"returns, participants, workspace and file edits, an inherited probe included) goes under "
               f"commission=\"{cid}\".")
    elif named:
        why = (f"{name.split('__')[-1]} names {named}, which is not this reconstruction: this session works in "
               f"{cid}" + (f", continuing {', '.join(chain[1:])}" if len(chain) > 1 else "") +
               f". Pass commission=\"{cid}\" (or a predecessor's, to read or mark its returns). Naming another "
               "commission would attribute this work to it.")
    else:
        why = (f"{name.split('__')[-1]} must name it: pass commission=\"{cid}\" (and your participant_id). Without "
               "it the call would reach production.")
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE PHASE C: this session works in commission {cid}'s working edition. " + why)}})


def pretooluse(inp):
    m = marker(inp)
    if not m.exists():
        phase_c_guard(inp)
        sys.exit(0)
    name = inp.get("tool_name") or ""
    st = json.loads(m.read_text())
    cards = cards_only(st.get("commission") or "")
    if (name == "Bash" and not inp.get("agent_id") and wip_failed(st.get("wip"))
            and WIP_RETRY.fullmatch(((inp.get("tool_input") or {}).get("command") or "").strip())):
        sys.exit(0)                         # the one shell command a stopped CE lead may run: retry a failed save
    if name in ALLOW_EXACT or name.endswith(ALLOW_SUFFIX) or (name.endswith(HANDOFF) and not cards):
        sys.exit(0)
    if not inp.get("agent_id"):
        ti = inp.get("tool_input") or {}
        if name.endswith("__participant_issue") and ti.get("role") == "archivist":
            sys.exit(0)
        if name in ("Agent", "Task") and ti.get("subagent_type") == ARCHIVIST and not st.get("archivist_dispatched"):
            st["archivist_dispatched"] = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
            m.write_text(json.dumps(st, indent=1))
            sys.exit(0)
    who = "This specialist" if inp.get("agent_id") else "This session"
    if cards:
        allowed = ("reading, commission_status, return_file (specialists' returns, and the lead's openings return "
                   "with report_request_id openings-…), waiting for running specialists, "
                   "messaging Will and (lead only, once) issuing and dispatching one cascade-archivist with Mode: "
                   "PRESERVE. Phase A/B/C: no handoff and no lead report; questions the lead could not put in cards "
                   "or at a passage go in its openings return; the lead may list the cards and passages it "
                   "touched in its last message to Will. A specialist files its return, then ends.")
    else:
        allowed = ("reading, commission_status, handoff_post, return_file, waiting for running specialists, "
                   "messaging Will and (lead only, once) issuing and dispatching one cascade-archivist with Mode: "
                   "PRESERVE. Post the handoff (lead) or file your return (specialist), then end.")
    out({"hookSpecificOutput": {"hookEventName": "PreToolUse", "permissionDecision": "deny",
                                "permissionDecisionReason": (
                                    f"CASCADE STOP: {who} was compacted at {st.get('stopped_at')} and is stopped "
                                    f"(commission {st.get('commission')}). Refused: {name}. Allowed now: {allowed}")}})


WIP_RETRY = re.compile(r'python3 -I (?:"?\$CLAUDE_PROJECT_DIR"?/)?\.claude/hooks/cascade_stop\.py wip-save')


def wip_retry():
    """`cascade_stop.py wip-save`: a stopped CE lead retries a failed save (the only shell command allowed then).
    Finds its own marker (the newest one with a failed save), saves again, files the return, updates the marker."""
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
    r, err = lab("return_file", {"commission": cid, "participant_id": "lead", "compacted": True,
                                 "report_request_id": "wip-retry-" + re.sub(r"[^A-Za-z0-9]", "", sid)[:12],
                                 "text": wip_text(cid, st["wip"])}, timeout=20)
    st["filed"]["wip_return"] = r or {"error": err}
    mk.write_text(json.dumps(st, indent=1))
    print(wip_notice(st["wip"]).strip() + (f"\nReturn NOT filed to the lab: {err}" if err else ""))
    sys.exit(0)


if __name__ == "__main__":
    if sys.argv[1:] == ["wip-save"]:
        wip_retry()
    inp = read_input()
    {"PreCompact": precompact, "SessionStart": sessionstart, "PreToolUse": pretooluse,
     "UserPromptSubmit": first_prompt}.get(
        inp.get("hook_event_name") or (sys.argv[1] if len(sys.argv) > 1 else ""), lambda _: sys.exit(0))(inp)
