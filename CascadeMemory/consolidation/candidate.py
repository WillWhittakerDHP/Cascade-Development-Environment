#!/usr/bin/env python3
"""A candidate foundation for the consolidation tools: Cascade's own Lean at a commit that is not adopted, compiled
inside a Lab research workspace and used there in place of the adopted build, by name and by pin only.

The server gives a research workspace one of its registered builds; a candidate is not one of them.  What the
workspace does have is that build's toolchain and compiled packages (Mathlib and the rest).  So the candidate's
sources are brought into the workspace's git-ignored scratch area, checked against the digest the caller states,
and compiled there, module by module, against those packages.  Nothing outside the workspace changes.

    on a machine with a checkout of Cascade:
    candidate.py prepare --workspace WS --cascade DIR --commit SHA [--commission C --participant-id P]
                                   upload, stage and build below in one command (Lab `file_write` and
                                   `python_script`), asking again until the build is complete; prints the build ID
    candidate.py upload --workspace WS --cascade DIR --commit SHA [--commission C --participant-id P]
                                   archive NATIVE/LEAN at SHA, print its source digest (release_check's
                                   `lean_tree_sha256`) and write the archive into WS (Lab `file_write`)
    candidate.py pack --cascade DIR --commit SHA --out DIR
                                   the same archive as files, to upload some other way

    in the workspace (Lab `python_script`):
    candidate.py stage --commit SHA --tree-sha256 DIGEST
                                   unpack the uploaded archive; refused unless the sources have that digest
    candidate.py build --commit SHA [-j N]
                                   compile the libraries the candidate's lakefile builds by default; incremental,
                                   and safe to ask again while it runs; prints the candidate's build ID when done
                                   (a completed candidate is checked and reported, not compiled again)
    candidate.py id --commit SHA   the build ID, after checking that everything is still what the receipt records
    candidate.py run --commit SHA -- TOOL.py ARGS...
                                   run a consolidation tool against the candidate: the tool sees the candidate
                                   as its foundation, refuses without `--expect-build <that build ID>`, and
                                   keeps its results under the candidate's own directory

A candidate lives in `.work/candidate/<first 12 of SHA>/` (`--dir` names another place): `project/` the sources and,
under `.lake/build/lib/lean`, the compiled modules; `CANDIDATE.json` the receipt; `data/` and `index/` what the
tools produce against it.  Its build ID is `candidate-<12 of SHA>-<digest>`, the digest taken over the declared
commit, the source digest, the pins, every compiled artifact, the server build whose packages it used and the
compiler.  `tree.lean_env` recomputes all of that on every use and reports the kind `server-candidate`.

What this is not: a Lake build, a release check or an adoption.  Executables are not linked and nothing is
replayed through a kernel; `release_check` on a probe workspace of the same commit is where the candidate's own
rules are checked, and the two meet in the source digest."""
import argparse
import base64
import gzip
import hashlib
import io
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree

PROJECT = "NATIVE/LEAN"                    # Cascade's Lean project in its repository
TOOL = "CascadeMemory/consolidation/candidate.py"
PART = 1_400_000                           # characters of one uploaded part (a workspace file holds 2,000,000 bytes)
LAB_API = "https://api.cascadelab.dev/api/v1"
COMMIT = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")


def candidate_path(a):
    if not COMMIT.fullmatch(a.commit or ""):
        raise SystemExit("--commit takes the full 40-character commit of Cascade")
    return (tree.REPO / (a.dir or f".work/candidate/{a.commit[:12]}")).resolve()


def link_checkout(cand):
    """`W` in the candidate's project is the checkout, as `/lab/foundation/W` is in every research job: a research
    file that reads or writes `W/...` while it elaborates finds the same place under a candidate."""
    link = cand / "project" / "W"
    if (cand / "project").is_dir() and not link.is_symlink() and not link.exists():
        link.symlink_to(tree.REPO, target_is_directory=True)


def members(archive):
    """(path under the project, bytes) of every regular file in a tar of `NATIVE/LEAN`; anything else is refused."""
    out = []
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        for m in tar:
            if m.isdir():
                continue
            parts = pathlib.PurePosixPath(m.name).parts
            if not m.isreg() or parts[:2] != tuple(PROJECT.split("/")) or len(parts) < 3 or ".." in parts:
                raise SystemExit(f"the archive holds {m.name!r}, which is not a regular file under {PROJECT}")
            out.append(("/".join(parts[2:]), tar.extractfile(m).read()))
    return out


def tree_digest(files):
    """`tree.lean_tree_digest` of the files before they are on disk."""
    rows = sorted(f"{hashlib.sha256(data).hexdigest()}  {rel}" for rel, data in files
                  if rel.endswith(".lean") and not any(p.startswith(".") for p in rel.split("/")[:-1]))
    return hashlib.sha256("\n".join(rows).encode()).hexdigest(), len(rows)


def pack(cascade, commit):
    """The archive of `NATIVE/LEAN` at `commit`, as base64 parts, with what it contains."""
    def git(*args):
        return subprocess.run(["git", "-C", str(cascade), *args], capture_output=True)
    if git("rev-parse", "--verify", commit + "^{commit}").stdout.decode().strip() != commit:
        raise SystemExit(f"{commit} is not a commit of {cascade}")
    done = git("archive", "--format=tar", commit, PROJECT)
    if done.returncode:
        raise SystemExit(f"{commit} has no {PROJECT}: {done.stderr.decode()[-300:]}")
    archive = done.stdout
    digest, count = tree_digest(members(archive))
    text = base64.b64encode(gzip.compress(archive, 9, mtime=0)).decode()
    parts = [text[i:i + PART] for i in range(0, len(text), PART)]
    manifest = {"commit": commit, "lean_tree_sha256": digest, "lean_files": count,
                "parts": [hashlib.sha256(p.encode()).hexdigest() for p in parts]}
    return manifest, parts


def cmd_pack(a):
    manifest, parts = pack(a.cascade, a.commit)
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    for i, part in enumerate(parts):
        (out / f"part-{i:02d}.b64").write_text(part)
    (out / "MANIFEST.json").write_text(json.dumps(manifest, indent=1) + "\n")
    print(json.dumps({**manifest, "parts": len(parts), "written": str(out)}))


class Cut(Exception):
    """A Lab request that ended without an answer (the gateway cuts one at about 300 s; the job goes on)."""


def lab(tool, body, timeout=330):
    """One call of the Lab's REST interface.  A cloud session's proxy adds the credentials; elsewhere
    `CASCADE_LAB_TOKEN` is sent, to the production endpoint only."""
    req = urllib.request.Request(f"{LAB_API}/{tool}", json.dumps(body).encode(), {"content-type": "application/json"})
    if os.environ.get("CASCADE_LAB_TOKEN"):
        req.add_unredirected_header("Authorization", f"Bearer {os.environ['CASCADE_LAB_TOKEN']}")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            reply = json.loads(r.read().decode())
    except urllib.error.HTTPError as e:
        text = e.read().decode("utf-8", "replace")[:300]
        if e.code >= 500:
            raise Cut(f"{tool}: HTTP {e.code} {text}") from e
        raise SystemExit(f"the Lab refused {tool}: HTTP {e.code} {text}") from e
    except (OSError, ValueError) as e:
        raise Cut(f"{tool}: {type(e).__name__}: {e}") from e
    if not reply.get("ok"):
        raise SystemExit(f"the Lab refused {tool}: {str(reply.get('error'))[:300]}")
    return reply["result"]


def attribution(a):
    if bool(a.commission) != bool(a.participant_id):
        raise SystemExit("supply both --commission and --participant-id, or neither")
    return {"commission": a.commission, "participant_id": a.participant_id} if a.commission else {}


def put(a, path, content):
    done = lab("file_write", {"workspace": a.workspace, "path": path, "content": content, **attribution(a)})
    if done.get("sha256") != hashlib.sha256(content.encode()).hexdigest():
        raise SystemExit(f"the Lab did not store {path} as sent")


def upload(a):
    """Write the archive into the workspace's scratch area.  The Lab's `file_write` is the only call made."""
    candidate_path(a)                                         # the commit's form
    manifest, parts = pack(a.cascade, a.commit)
    where = (a.dir or f".work/candidate/{a.commit[:12]}") + "/upload"
    for i, part in enumerate(parts):
        put(a, f"{where}/part-{i:02d}.b64", part)
    put(a, f"{where}/MANIFEST.json", json.dumps(manifest, indent=1) + "\n")
    return {"workspace": a.workspace, "uploaded": where, "commit": a.commit,
            "lean_tree_sha256": manifest["lean_tree_sha256"], "lean_files": manifest["lean_files"],
            "parts": len(parts)}


def cmd_upload(a):
    done = upload(a)
    print(json.dumps({**done, "next": [TOOL, "stage", "--commit", a.commit, "--tree-sha256", done["lean_tree_sha256"]]}))


def job(a, args, timeout=3500):
    """Run this tool in the workspace: (exit code, last JSON line of its output or None, end of its stderr)."""
    done = lab("python", {"workspace": a.workspace, "script": TOOL, "args": args, "timeout": timeout, **attribution(a)})
    said = None
    for line in reversed((done.get("stdout") or "").strip().splitlines()):
        try:
            said = json.loads(line)
            break
        except ValueError:
            continue
    return (done.get("job") or {}).get("exit"), said, (done.get("stderr_tail") or "")[-600:]


def cmd_prepare(a):
    """Steps 1 to 4 from one place: send the sources, stage them, compile the candidate, report its build ID."""
    where = ["--dir", a.dir] if a.dir else []
    if a.with_tools:              # a workspace whose revision predates these tools gets them as uncommitted files
        for name in ("tree.py", "candidate.py", "index.py"):
            put(a, f"CascadeMemory/consolidation/{name}", (HERE / name).read_text(encoding="utf-8"))
    sent = upload(a)
    code, said, err = job(a, ["stage", "--commit", a.commit, *where, "--tree-sha256", sent["lean_tree_sha256"]], 600)
    if code != 0 or not said or said.get("lean_tree_sha256") != sent["lean_tree_sha256"]:
        raise SystemExit(f"staging failed in {a.workspace}: {err or said}")
    for attempt in range(a.tries):
        try:
            code, said, err = job(a, ["build", "--commit", a.commit, *where, "-j", str(a.j)])
        except Cut as cut:                                   # the job goes on; ask again
            print(f"no answer yet ({cut}); asking again", file=sys.stderr, flush=True)
            time.sleep(20)
            continue
        if code == 0 and said and said.get("state") == "complete":
            print(json.dumps({"workspace": a.workspace, "commit": a.commit, "build_id": said["build_id"],
                              "kind": "server-candidate", "lean_tree_sha256": sent["lean_tree_sha256"],
                              "run": [TOOL, "run", "--commit", a.commit, *where, "--", "tree.py", "build", "-j", "8",
                                      "--quiet", "--expect-build", said["build_id"]]}))
            return 0
        if "is in use" in err:                               # an earlier request's job is still compiling
            time.sleep(30)
            continue
        print(json.dumps({"workspace": a.workspace, "commit": a.commit, "state": "failed",
                          "said": said, "stderr": err}, indent=1))
        return 1
    raise SystemExit(f"the candidate build in {a.workspace} gave no result in {a.tries} requests; "
                     "ask again, or read its state with candidate.py id")


def cmd_stage(a):
    cand = candidate_path(a)
    if not DIGEST.fullmatch(a.tree_sha256 or ""):
        raise SystemExit("--tree-sha256 takes the sources' digest (release_check's lean_tree_sha256, or the one "
                         "`candidate.py upload` printed)")
    upload = cand / "upload"
    listed = tree.read_json(upload / "MANIFEST.json").get("parts")
    if not listed:
        raise SystemExit(f"no uploaded archive in {upload}; run candidate.py upload for this workspace first")
    parts = [(upload / f"part-{i:02d}.b64") for i in range(len(listed))]
    texts = [p.read_text() if p.is_file() else "" for p in parts]
    if [hashlib.sha256(t.encode()).hexdigest() for t in texts] != listed:
        raise SystemExit(f"the parts in {upload} are not the ones its manifest lists; upload again; nothing was staged")
    files = members(gzip.decompress(base64.b64decode("".join(texts))))
    digest, count = tree_digest(files)
    if digest != a.tree_sha256:
        raise SystemExit(f"the uploaded sources have digest {digest}, not {a.tree_sha256}; nothing was staged")
    project = cand / "project"
    receipt = tree.read_json(cand / "CANDIDATE.json")
    if project.exists():
        if receipt.get("lean_tree_sha256") == digest and receipt.get("commit") == a.commit \
                and tree.lean_tree_digest(project)[0] == digest:
            print(json.dumps({"staged": str(cand), "already": True, "commit": a.commit, "lean_tree_sha256": digest}))
            return
        raise SystemExit(f"{cand} already holds other sources; stage a candidate in a directory of its own (--dir)")
    pending = cand / "project.pending"
    shutil.rmtree(pending, ignore_errors=True)
    for rel, data in files:
        path = pending / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    if tree.lean_tree_digest(pending) != (digest, count):
        raise SystemExit("the unpacked sources do not have the archive's digest; nothing was staged")
    pending.rename(project)
    link_checkout(cand)
    tree.write_json(cand / "CANDIDATE.json", {"schema": tree.CANDIDATE_SCHEMA, "state": "staged", "commit": a.commit,
                                              "lean_tree_sha256": digest, "lean_files": count})
    print(json.dumps({"staged": str(cand), "commit": a.commit, "lean_tree_sha256": digest, "lean_files": count}))


def library_prefixes(project, without=()):
    """The files Lake's default targets name, as path prefixes for the tree builder: every library among the
    lakefile's `defaultTargets`, by its globs (`A` the module, `A.+` its submodules, `A.*` both).  Executables are
    left out: they are linked, not elaborated, and nothing in the research tree imports one."""
    import tomllib
    lakefile = project / "lakefile.toml"
    if not lakefile.is_file():
        raise SystemExit("the candidate has no lakefile.toml; candidate.py reads the libraries to compile from it")
    cfg = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    libs = {lib["name"]: lib for lib in cfg.get("lean_lib", [])}
    targets = cfg.get("defaultTargets") or list(libs)
    prefixes = []
    for name in targets:
        if name not in libs or name in without:
            continue
        for glob in libs[name].get("globs") or libs[name].get("roots") or [name]:
            stem = glob[:-2] if glob.endswith((".+", ".*")) else glob
            path = "/".join(tree.name_parts(stem))
            if not glob.endswith(".+"):
                prefixes.append(path + ".lean")
            if glob.endswith((".+", ".*")):
                prefixes.append(path + "/")
    return ([n for n in targets if n in libs and n not in without],
            [n for n in targets if n not in libs or n in without], prefixes)


def base_setup(cand, expect_base=None):
    """The environment a candidate's own sources are compiled in: this workspace's toolchain and packages, without
    the adopted Cascade on the path."""
    env, paths, base, base_project = tree.lean_env(expect_base, candidate=None)
    if not base["kind"].startswith("server-"):
        raise SystemExit("a candidate foundation is compiled in a Lab research workspace")
    project = cand / "project"
    for name in tree.SHARED_PINS:
        if not (project / name).is_file() or tree.file_sha(project / name) != base["pins"][name]:
            raise SystemExit(f"the candidate's {name} is not this workspace's ({base['build_id']}): its packages "
                             "are not the ones compiled here, so it cannot be built in this workspace")
    pins = {name: tree.file_sha(project / name) for name in tree.PIN_FILES if (project / name).is_file()}
    identity = {"build_id": base["build_id"], "kind": "candidate-sources", "lean": base["lean"], "pins": pins}
    return (env, paths[1:], identity, project), base, base_project


def cmd_build(a):
    cand = candidate_path(a)
    receipt = tree.read_json(cand / "CANDIDATE.json")
    if receipt.get("schema") != tree.CANDIDATE_SCHEMA or receipt.get("commit") != a.commit:
        raise SystemExit(f"{cand} holds no staged candidate for {a.commit}; run candidate.py stage")
    project, lib = cand / "project", tree.candidate_lib(cand)
    if tree.lean_tree_digest(project)[0] != receipt["lean_tree_sha256"]:
        raise SystemExit(f"the sources in {project} are not the ones staged; stage the candidate again")
    setup, base, base_project = base_setup(cand, a.expect_base)
    if receipt.get("state") == "complete" and not a.force:
        # A completed candidate is not recompiled (a new compilation is a new build ID); it is checked and reported.
        build_id, described = tree.verified_candidate(cand, base_project, base["build_id"], base["lean"])
        print(json.dumps({"state": "complete", "already": True, "build_id": build_id, "kind": "server-candidate",
                          **described}))
        return 0
    libraries, skipped, prefixes = library_prefixes(project, a.without)
    staged = {k: receipt[k] for k in ("schema", "commit", "lean_tree_sha256", "lean_files")}
    tree.write_json(cand / "CANDIDATE.json", {**staged, "state": "building"})
    rows = tree.build(root=project, out=lib, jobs=a.j, only=prefixes, timeout=a.timeout, quiet=True, setup=setup)
    bad = {rel: (row.get("errors") or [{}])[0].get("data", row.get("state"))[:300]
           for rel, row in sorted(rows.items()) if not row["ok"]}
    if bad:
        tree.write_json(cand / "CANDIDATE.json", {**staged, "state": "failed", "failed": sorted(bad)})
        print(json.dumps({"state": "failed", "modules": len(rows), "failed": bad}, indent=1))
        return 1
    state = tree.candidate_state(cand, base["build_id"], base["lean"])
    build_id = tree.candidate_build_id(a.commit, state)
    tree.write_json(cand / "CANDIDATE.json", {
        **staged, **state, "state": "complete", "build_id": build_id, "libraries": libraries, "not_built": skipped,
        "verification": "fresh elaboration of each module with `lean -o` against this workspace's packages, in "
                        "import order; not a Lake build: no executable is linked and nothing is replayed through a "
                        "kernel"})
    print(json.dumps({"state": "complete", "build_id": build_id, "kind": "server-candidate", "commit": a.commit,
                      "lean_tree_sha256": state["lean_tree_sha256"], "modules": state["modules"],
                      "libraries": libraries, "not_built": skipped, "base_build": base["build_id"]}))
    return 0


def cmd_id(a):
    cand = candidate_path(a)
    _, base, base_project = base_setup(cand, a.expect_base)
    build_id, described = tree.verified_candidate(cand, base_project, base["build_id"], base["lean"])
    print(json.dumps({"build_id": build_id, "kind": "server-candidate", **described}))


def cmd_run(a):
    cand = candidate_path(a)
    command = a.command[1:] if a.command[:1] == ["--"] else a.command
    if not command or not re.fullmatch(r"[A-Za-z0-9_]+\.py", command[0]) or not (HERE / command[0]).is_file():
        raise SystemExit("run takes a consolidation tool beside this file and its arguments: -- TOOL.py ARGS...")
    link_checkout(cand)
    env = dict(os.environ)
    env[tree.CANDIDATE_ENV] = str(cand)
    return subprocess.call([sys.executable, "-I", "-B", str(HERE / command[0]), *command[1:]], env=env)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)

    def add(name, **kw):
        p = sub.add_parser(name, **kw)
        p.add_argument("--commit", required=True, help="the candidate's full commit in Cascade")
        p.add_argument("--dir", help="the candidate's directory in the checkout (default .work/candidate/<12 of commit>)")
        return p
    p = add("pack"); p.add_argument("--cascade", required=True); p.add_argument("--out", required=True)
    for name in ("upload", "prepare"):
        p = add(name); p.add_argument("--cascade", required=True); p.add_argument("--workspace", required=True)
        p.add_argument("--commission"); p.add_argument("--participant-id")
    p.add_argument("-j", type=int, default=6); p.add_argument("--tries", type=int, default=60)
    p.add_argument("--with-tools", action="store_true",
                   help="first write this checkout's tree.py, candidate.py and index.py into the workspace")
    p = add("stage"); p.add_argument("--tree-sha256", required=True)
    p = add("build"); p.add_argument("-j", type=int, default=4); p.add_argument("--timeout", type=int, default=3000)
    p.add_argument("--without", nargs="*", default=[], help="default-target libraries to leave out")
    p.add_argument("--force", action="store_true", help="compile again a candidate that is already complete")
    p.add_argument("--expect-base", help="the workspace's own build ID, when it is not the ordinary build")
    p = add("id"); p.add_argument("--expect-base")
    p = add("run"); p.add_argument("command", nargs=argparse.REMAINDER)
    a = ap.parse_args(argv)
    return {"pack": cmd_pack, "upload": cmd_upload, "prepare": cmd_prepare, "stage": cmd_stage, "build": cmd_build,
            "id": cmd_id, "run": cmd_run}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
