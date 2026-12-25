"""Exercise workspace Git recovery against a disposable local origin (no server or credentials)."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core as C


def shell_git(*args, cwd):
    return subprocess.run(["git", *args], cwd=cwd, check=True, capture_output=True, text=True).stdout.strip()


def refused(call, phrase):
    try:
        call()
    except C.Forbidden as exc:
        assert phrase in str(exc), str(exc)
    else:
        raise AssertionError(f"expected refusal containing {phrase!r}")


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    C.STATE, C.WS_ROOT = root / "gateway", root / "workspaces"
    ws, branch = "continuity", "lab/continuity"
    repo = C.WS_ROOT / ws / "repo"
    origin, author = root / "origin.git", root / "author"
    for directory in (C.ws_gitdir(ws).parent, C.ws_meta_path(ws).parent, repo.parent):
        directory.mkdir(parents=True)
    shell_git("init", "--bare", "--initial-branch=main", str(origin), cwd=root)
    shell_git("clone", str(origin), str(author), cwd=root)
    shell_git("config", "user.name", "Fixture", cwd=author)
    shell_git("config", "user.email", "fixture@example.invalid", cwd=author)

    def change(path, contents):
        (author / path).write_text(contents)
        shell_git("add", "-f", path, cwd=author)
        shell_git("commit", "-m", f"change {path}", cwd=author)
        shell_git("push", "origin", f"HEAD:refs/heads/{branch}", cwd=author)
        return shell_git("rev-parse", "HEAD", cwd=author)

    (author / ".gitignore").write_text("generated.txt\n")
    shell_git("add", ".gitignore", cwd=author)
    first = change("Proof.lean", "theorem original : True := trivial\n")
    shell_git("push", "origin", "HEAD:refs/heads/main", cwd=author)
    C.MIRROR = root / "mirror.git"
    shell_git("clone", "--mirror", str(origin), str(C.MIRROR), cwd=root)
    shell_git("clone", "--separate-git-dir", str(C.ws_gitdir(ws)), "-b", branch, str(origin), str(repo), cwd=root)
    C.REPO_URL = str(origin.with_suffix(""))
    m = {"ws": ws, "branch": branch, "base": "main", "head_at_creation": first, "build_id": "fixture",
         "commission": "CE-01", "created_by_participant": "formalizer"}
    C.atomic_json(C.ws_meta_path(ws), m)
    who = C.Principal("t", "fixture", ["lean"])
    own = {"role": "specialist", "commission": "CE-01", "participant_id": "formalizer"}
    other = dict(own, participant_id="other")
    git = C.git

    def local_git(workspace, *args, **kwargs):
        if args[0] == "fetch":       # Only the test fetches from a local file fixture.
            args = ("-c", "protocol.file.allow=always", *args)
        return git(workspace, *args, **kwargs)

    def status():
        return C.workspace_status(who, ws)

    def sync():
        return C.sync_from_remote(who, ws)

    def publish(*, push=True):
        return C.publish(who, ws, push=push, bound=own)

    with patch.object(C, "git", local_git):
        s = status()
        assert s["base"] == "main" and s["build_id"] == "fixture" and s["repository"] == C.REPO_URL, s
        assert s["head_at_creation"] == s["head"] == s["last_known_upstream"] == first and not s["dirty"], s
        refused(lambda: C.workspace_status(C.Principal("u", "fixture", ["source"]), ws), "lean")
        current = sync()
        assert current["merged"], current
        assert "push" not in publish(), "a clean synchronized checkout has nothing to publish"

        second = change("Proof.lean", "theorem upstream : True := trivial\n")
        assert status()["last_known_upstream"] == first, "status must never fetch"
        (repo / "draft.txt").write_text("unpublished edits")
        assert status()["dirty"] and not sync()["merged"] and status()["head"] == first
        (repo / "draft.txt").unlink()

        # A failed fetch must never merge even an otherwise usable cached upstream commit.
        local_git(ws, "fetch", "origin", f"+refs/heads/{branch}:{C.upstream_ref(branch)}")
        git(ws, "remote", "set-url", "origin", str(root / "missing.git"))
        failed = sync()
        assert not failed["merged"] and "could not be fetched" in failed["why"], failed
        assert "missing.git" in failed["detail"], failed
        assert status()["head"] == first and status()["last_known_upstream"] == second
        git(ws, "remote", "set-url", "origin", str(origin))
        synced = sync()
        assert synced["merged"] and synced["head"] == synced["upstream"] == second, synced

        # An upstream tracked file must not overwrite a local ignored file.
        third = change("generated.txt", "generated upstream")
        (repo / "generated.txt").write_text("private local output")
        assert not status()["dirty"]
        blocked = sync()
        assert not blocked["merged"] and blocked["head"] == second and blocked["upstream"] == third, blocked
        assert (repo / "generated.txt").read_text() == "private local output"
        (repo / "generated.txt").unlink()
        assert sync()["head"] == third

        # A failed push must leave the exact commit available to retry without creating a new one.
        (repo / "Local.lean").write_text("theorem unpublished : True := trivial\n")
        failed = publish()
        head = failed["commit"]
        assert failed["committed"] and not failed["push"]["pushed"], failed
        s = status()
        assert s["head"] == head and s["last_known_upstream"] == third and not s["dirty"], s
        ahead = sync()
        assert not ahead["merged"] and "local commits ahead" in ahead["why"] and ahead["head"] == head, ahead
        refused(lambda: C.publish(who, ws, bound=other), "only a workspace it created")
        assert "push" not in publish(push=False)
        (C.STATE / "secrets").mkdir()
        (C.STATE / "secrets/github-deploy-key").touch()  # Local Git does not use the placeholder key.
        retry = publish()
        assert not retry["committed"] and retry["push"]["pushed"] and retry["commit"] == head, retry
        assert shell_git("--git-dir", str(origin), "rev-parse", branch, cwd=root) == head
        receipt = json.loads((C.STATE / "published" / (head + ".json")).read_text())
        assert receipt == {"workspace": ws, "commit": head, "commission": "CE-01"}, receipt
        assert status()["last_known_upstream"] == head

        # A local-only checkpoint can be published with the same operation.
        (repo / "Local.lean").write_text("theorem checkpointed : True := trivial\n")
        local = publish(push=False)
        assert local["committed"] and "push" not in local, local
        run = subprocess.run

        def push_times_out(argv, **kw):
            if "push" in argv:
                raise subprocess.TimeoutExpired("git push", 300)
            return run(argv, **kw)
        with patch.object(C.subprocess, "run", push_times_out):
            timeout = C.push_branch(ws, branch, local["commit"])
        assert not timeout["pushed"] and "outcome unknown" in timeout["why"], timeout
        sent = publish()
        assert not sent["committed"] and sent["push"]["pushed"] and sent["commit"] == local["commit"], sent

        # Divergence never rewrites local or remote history.
        (repo / "Local.lean").write_text("theorem divergent : True := trivial\n")
        checkpoint = publish(push=False)
        shell_git("pull", "--ff-only", "origin", branch, cwd=author)
        remote = change("Remote.lean", "theorem another : True := trivial\n")
        divergent = sync()
        assert not divergent["merged"] and "fast-forward" in divergent["detail"], divergent
        assert divergent["head"] == checkpoint["commit"] and divergent["upstream"] == remote, divergent
        rejected = publish()
        assert not rejected["committed"] and not rejected["push"]["pushed"], rejected
        assert status()["head"] == checkpoint["commit"] and status()["last_known_upstream"] == remote
        assert shell_git("--git-dir", str(origin), "rev-parse", branch, cwd=root) == remote

        # A workspace on a new remote branch can publish its first checkpoint from a clean checkout.
        new_branch = "lab/continuity-new"
        git(ws, "checkout", "-b", new_branch, remote)
        C.atomic_json(C.ws_meta_path(ws), dict(m, branch=new_branch, head_at_creation=remote))
        assert status()["last_known_upstream"] is None
        assert not sync()["merged"] and "push" not in publish()
        (repo / "New.lean").write_text("theorem new_branch : True := trivial\n")
        local = publish(push=False)
        sent = publish()
        assert not sent["committed"] and sent["push"]["pushed"] and sent["commit"] == local["commit"], sent
        assert status()["last_known_upstream"] == local["commit"]
        git(ws, "checkout", branch)
        C.atomic_json(C.ws_meta_path(ws), m)

        # Notes stay in the workspace; the commit message says what changed, in the server's words.
        (repo / "thoughts.md").write_text("I suspect that this fails.\n")
        (repo / "New.lean").write_text("theorem added_here : True := trivial\n")
        made = publish(push=False)
        assert made["files"] == ["New.lean"] and made["not_published"] == ["thoughts.md"], made
        text = git(ws, "log", "-1", "--format=%B")
        assert text.startswith("Add New.lean") and "Adds: added_here" in text and "suspect" not in text, text
        assert (repo / "thoughts.md").exists()
        (repo / "thoughts.md").unlink()
        git(ws, "reset", "-q", "--hard", remote if git(ws, "rev-parse", "HEAD~1").strip() == remote else "HEAD~1")

        # A clean checkout does not bypass the case-bank guard, even with a later deletion.
        (repo / "packet.json").write_bytes(b"\0" + C.PROTECTED_MARKERS[0] + b"\0")
        refused(publish, "protected case-bank material")
        git(ws, "add", "packet.json")
        git(ws, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-m", "packet")
        (repo / "packet.json").unlink()
        git(ws, "add", "-u")
        git(ws, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-m", "remove packet")
        refused(publish, "protected case-bank marker")
        with patch.object(C, "get_ws", return_value=dict(m, branch="main")):
            refused(lambda: C.publish(who, ws, bound=dict(own, role="lead")), "protected branch")
        assert shell_git("--git-dir", str(origin), "rev-parse", branch, cwd=root) == remote

print("PASS workspace identity, fetch and fast-forward failures, push retry, divergence and publication protections")
