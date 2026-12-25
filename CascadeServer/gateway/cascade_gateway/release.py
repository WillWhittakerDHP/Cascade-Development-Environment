"""Release workspaces: work on Cascade's own sources on the server instead of the Owner's Mac.

A release workspace is a checkout of WillWhittakerDHP/Cascade on a `candidate/*` or `port/*` branch. Its Lean project
(NATIVE/LEAN) sits where a research workspace's foundation sits, so `file_*`, `lake`, `beam` and `lean_snippet` work
on it unchanged; Mathlib and its dependencies come from the server's shelf (deploy step 52) for the revision and
toolchain the checkout names, copy-on-write, offline. `release_check` builds the default targets (Cascade's Audit
among them) and writes a receipt; `release_publish` commits and pushes the branch to Cascade.

Informal: no commission; every write is stamped with the connection, and the pushed branch
is the review point. Adoption stays the Owner's: nothing here registers, verifies or adopts a build.
"""
from __future__ import annotations

import datetime, hashlib, json, os, re, subprocess, tempfile, time

from . import core as C

RELEASE_REPO_URL = os.environ.get("CASCADE_RELEASE_REPO_URL", "https://github.com/WillWhittakerDHP/Cascade")
BRANCH_RE = re.compile(r"^(candidate|port)/[A-Za-z0-9][A-Za-z0-9._-]{0,80}$")
PROBE_RE = re.compile(r"^probe/[A-Za-z0-9][A-Za-z0-9._-]{0,80}$")
NO_PUSH = "no-push://probe-workspaces-are-never-published"
BUILD_SLOTS = max(1, int(os.environ.get("CASCADE_RELEASE_BUILD_SLOTS", "1")))
PROBE_IDLE_DAYS = 14                                  # Owner, Q2 (#251): probes retire after 14 days unused
RECEIPTS = C.STATE / "release-receipts"              # every run's receipt, kept after the workspace retires
LISTED = 200                                         # entries of each list a receipt carries; the kept copy has all
SHELF = C.ROOT / "shared/mathlib"
PROJECT = "NATIVE/LEAN"
RECEIPT = "RELEASE_CHECK.json"
EXCLUDE = (":(exclude,glob)**/.lake/**",)          # build outputs and the shelf overlay never enter a commit


def _sel_key(sel: str) -> str:
    m = re.match(r"^leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(?:-rc[0-9]+)?)$", sel or "")
    if not m:
        raise C.GatewayError(f"{PROJECT}/lean-toolchain names {sel!r}; expected leanprover/lean4:vX.Y.Z")
    return f"lean{m[1]}"


def pins(ws: str) -> dict:
    """What the checkout asks for, and whether the server can serve it offline. Reads workspace files as the
    gateway (never root); cascade-job checks the answer against the host again."""
    sel = C.read_file(ws, f"{PROJECT}/lean-toolchain").strip()
    man = json.loads(C.read_file(ws, f"{PROJECT}/lake-manifest.json"))
    want = {p["name"]: p.get("rev") for p in man.get("packages", [])}
    if "mathlib" not in want:
        raise C.GatewayError(f"{PROJECT}/lake-manifest.json pins no mathlib")
    key = f"{_sel_key(sel)}--{want['mathlib']}"
    shelf = SHELF / key / "shelf.json"
    offered = sorted(p.name for p in SHELF.iterdir() if (p / "shelf.json").is_file()) if SHELF.is_dir() else []
    if not shelf.is_file():
        raise C.GatewayError(
            f"the checkout needs Mathlib {want['mathlib'][:12]} built with {sel}; the server's shelf has "
            f"{offered or 'nothing yet'}. Register a build with that toolchain and Mathlib (a candidate will do; "
            "change to VERSIONS.json), and deploy steps 40 50 52.")
    have = json.loads(shelf.read_text())["packages"]
    diff = {n: {"checkout": r, "shelf": have.get(n)} for n, r in want.items() if have.get(n) != r}
    if diff:
        raise C.GatewayError(f"the checkout's lake-manifest differs from the shelf's {key}: {diff}; a release build "
                             "here uses the shelf's exact revisions (nothing is fetched or substituted)")
    return {"toolchain": sel, "shelf": key, "mathlib_rev": want["mathlib"], "packages": want}


def _pin(ws: str) -> dict:
    p = pins(ws)
    r = subprocess.run(C.job_cmd("release-pin", ws, p["toolchain"], p["shelf"]), capture_output=True, text=True,
                       timeout=120)
    if r.returncode:
        raise C.GatewayError(f"pin refused: {(r.stderr or r.stdout)[-500:]}")
    m = C.get_ws(ws)
    m.update(toolchain=p["toolchain"], shelf=p["shelf"], mathlib_rev=p["mathlib_rev"])
    C.atomic_json(C.ws_meta_path(ws), m)
    return p


def _release_ws(ws: str) -> dict:
    m = C.get_ws(ws)
    if m.get("kind") != "release":
        raise C.GatewayError(f"{ws} is a research workspace; release tools work on release workspaces "
                             "(release_workspace_create)")
    if m.get("retired_at"):
        raise C.GatewayError(f"{ws} is retired")
    return m


def create(principal: C.Principal, ws: str, branch: str, base: str | None = None,
           probe: bool = False, bound: dict | None = None) -> dict:
    """A release workspace, or with `probe` a release-shaped PROBE (Mode B, decision sheet D2): the same checkout,
    pins and checks, on a local `probe/*` branch that is never published. Both need only `lean`; neither grants or
    needs `release`. A probe starts at the adopted release's tag unless `base` names a branch, `tag:<name>` or a
    full commit, and records the commission and participant that made it."""
    C.require(principal, "lean")
    C.check_ws_id(ws)
    if C.ws_meta_path(ws).exists():
        raise C.GatewayError(f"workspace {ws} already exists")
    if probe:
        if not PROBE_RE.match(branch or ""):
            raise C.GatewayError("a probe's branch is probe/<name> (local to the server, never pushed)")
        if base is None:                                  # the adopted release's own tag (VERSIONS.json)
            cas = C.versions()["cascade"]
            base = f"tag:{cas['releases'][cas['active_release']].get('tag') or 'v' + cas['active_release']}"
    elif not BRANCH_RE.match(branch or ""):
        raise C.GatewayError("branch: candidate/<name> or port/<name> (main and tags are never written); for an "
                             "experimental substitution use probe=true with probe/<name>")
    base = base or "main"
    if not (C.BRANCH_RE.match(base) or (probe and re.fullmatch(r"tag:[A-Za-z0-9][A-Za-z0-9._+-]{0,80}", base))):
        raise C.GatewayError(f"invalid base {base}")
    C.check_slot(principal, ws, "release", probe)
    with C.new_checkout(ws, RELEASE_REPO_URL, branch, base, "ws-create-release", ws,
                        fixed_base=probe) as (start, exists, *_):
        m = {"ws": ws, "kind": "release", "repository": RELEASE_REPO_URL, "branch": branch, "base": base,
             "branch_existed": exists, "release": None, "foundation": None, "build_id": None, "toolchain": None,
             "created_by": principal.name, "created_at": C.now(), "last_used_at": C.now(),
             "commission": (bound or {}).get("commission"),
             "created_by_participant": (bound or {}).get("participant_id"), "head_at_creation": start}
        if probe:
            m.update(probe=True, publishable=False, base_commit=C.git(ws, "rev-parse", "HEAD").strip(),
                     retire_after_idle_days=PROBE_IDLE_DAYS)
            C.git(ws, "remote", "set-url", "--push", "origin", NO_PUSH)     # a second lock besides the flag
        (C.STATE / "workspaces").mkdir(exist_ok=True)
        C.atomic_json(C.ws_meta_path(ws), m)
    try:
        m["pins"] = _pin(ws)
        m["ready"] = True
    except C.GatewayError as e:
        m["ready"] = False
        m["not_ready"] = str(e)          # the checkout exists; fix the pins on the branch and run release_check
    return m


def lean_tree_digest(root) -> tuple[str, int]:
    rows = []
    for d, dirs, names in os.walk(root):
        dirs[:] = [x for x in dirs if x != ".lake" and not x.startswith(".")]
        for n in names:
            if n.endswith(".lean"):
                p = os.path.join(d, n)
                with open(p, "rb") as f:
                    rows.append(f"{hashlib.sha256(f.read()).hexdigest()}  {os.path.relpath(p, root)}")
    return hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest(), len(rows)


async def check(principal: C.Principal, ws: str, targets: list[str] | None = None, commission: str | None = None,
                participant_id: str | None = None) -> dict:
    C.require(principal, "lean")
    m = _release_ws(ws)
    called_by = {k: v for k, v in (("commission", commission), ("participant_id", participant_id))
                 if isinstance(v, str) and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]{0,63}", v)}
    if targets and (len(targets) > 20 or any(not re.match(r"^[A-Za-z0-9_.+:]{1,120}$", t) for t in targets)):
        raise C.GatewayError("targets: up to 20 Lake target names (default: the project's default targets)")
    slot = _build_slot({"workspace": ws, "probe": bool(m.get("probe")), "by": principal.name,
                        "commission": called_by.get("commission") or m.get("commission"),
                        "workspace_commission": m.get("commission"), "started_at": C.now()})
    if slot is None:
        raise SlotsBusy(_busy_message())
    try:
        return await _check(principal, ws, m, targets, called_by)
    finally:
        slot.close()


class SlotsBusy(C.GatewayError):
    pass


def _lock_dir():
    d = C.STATE / "locks"
    d.mkdir(exist_ok=True)
    return d


def _build_slot(holder: dict):
    """One of BUILD_SLOTS exclusive locks, or None when all are held. The holder is written beside the lock so a
    refused caller learns what is running; the lock, not the file, decides."""
    import fcntl
    d = _lock_dir()
    for i in range(BUILD_SLOTS):
        f = open(d / f"release-build-{i}.lock", "a+")
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            f.close()
            continue
        f.seek(0); f.truncate(); f.write(json.dumps(holder)); f.flush()
        return f
    return None


def _busy_message() -> str:
    running = []
    for i in range(BUILD_SLOTS):
        try:
            h = json.loads((_lock_dir() / f"release-build-{i}.lock").read_text() or "{}")
        except (OSError, ValueError):
            h = {}
        running.append(f"{h.get('workspace', '?')} ({'probe' if h.get('probe') else 'release'}, by "
                       f"{h.get('by', '?')}, commission {h.get('commission') or 'none'}, since {h.get('started_at', '?')})")
    return (f"busy: all {BUILD_SLOTS} release-build slot(s) are in use: {'; '.join(running)}. Release and probe "
            "builds run one at a time (CASCADE_RELEASE_BUILD_SLOTS) and are not queued, so no call waits for an hour: "
            "retry when it finishes (a cold build of 1.0.1 took 440 s; incremental builds are shorter). Nothing was "
            "built and no receipt was written.")


async def _check(principal: C.Principal, ws: str, m: dict, targets, called_by: dict | None = None) -> dict:
    p = _pin(ws)
    head = C.git(ws, "rev-parse", "HEAD").strip()
    dirty = [ln for ln in C.git(ws, "status", "--porcelain", "--", ".", *EXCLUDE).splitlines()]
    digest, nfiles = lean_tree_digest(C.WS_ROOT / ws / "repo" / PROJECT)
    src_base = m.get("base_commit") or head
    try:
        patch, patch_files = source_patch(ws, src_base)
    except Exception as e:  # noqa: BLE001 — recorded in the receipt, never fatal to a check
        patch, patch_files = None, f"not kept: {type(e).__name__}: {str(e)[:200]}"
    t0 = time.time()
    rec, out, err = await C.run_job(ws, "elab", ["release-check", *(targets or [])], timeout=3600)
    try:
        res = json.loads(out.strip().splitlines()[-1])
    except (ValueError, IndexError):
        res = {"ok": False, "error": (err or out)[-3000:]}
    build_ok = bool(res.get("build_ok", res.get("ok")))
    rules = {"imports": _status(res.get("imports")), "books": _status(res.get("books")),
             "no_sorry": ({"status": "passed"} if res.get("sorry_warnings") == 0 else
                          {"status": "failed", "sorry_warnings": res["sorry_warnings"]}
                          if isinstance(res.get("sorry_warnings"), int) and build_ok else
                          {"status": "unchecked", "why": "the build failed" if not build_ok else "no count"})}
    if not build_ok:
        rules = {k: {"status": "unchecked", "why": "the build failed"} for k in rules}
    passed = build_ok and all(r["status"] == "passed" for r in rules.values())
    failed_rules = [k for k, r in rules.items() if r["status"] == "failed"]
    unchecked = [k for k, r in rules.items() if r["status"] == "unchecked"]
    outcome = ("passed: the build succeeded and every rule passed" if passed else
               "failed: the build failed, so no rule was checked" if not build_ok else
               "not passed: the build succeeded, but " + "; ".join(
                   x for x in (f"failed: {', '.join(failed_rules)}" if failed_rules else "",
                               f"unchecked: {', '.join(unchecked)}" if unchecked else "") if x))
    axd, axfull = axiom_comparison(res.get("axiom_map"))
    receipt = {"schema": "CASCADE-RELEASE-CHECK-2", "workspace": ws, "repository": m["repository"],
               "branch": m["branch"], "head": head, "uncommitted_changes": len(dirty),
               "lean_tree_sha256": digest, "lean_files": nfiles, "toolchain": p["toolchain"],
               "lean": res.get("lean"), "mathlib_rev": p["mathlib_rev"], "shelf": p["shelf"],
               "packages": p["packages"], "targets": targets or "default",
               "ok": passed, "outcome": outcome, "build_ok": build_ok, "rules": rules,
               "jobs": res.get("jobs"), "failed": res.get("failed", []), "errors": res.get("errors", []),
               "sorry_warnings": res.get("sorry_warnings"), "audit": res.get("audit", []),
               "axioms": res.get("axioms"), "fetched_anything": res.get("fetched_anything"),
               "secs": round(time.time() - t0, 1), "build_secs": res.get("build_secs"),
               "resources": res.get("resources"), "checked_at": C.now(), "checked_by": principal.name,
               "commission": m.get("commission"), "created_by_participant": m.get("created_by_participant"),
               "called_by": called_by or {},
               "server_job": rec.get("job"), "exit": rec.get("exit"),
               "imports": res.get("imports"), "books": res.get("books"), "partition": res.get("partition"),
               "axiom_comparison": axd,
               "probe": bool(m.get("probe")), "base": m.get("base"), "base_commit": m.get("base_commit"),
               "verification": "lake build of the checkout's Lean project in the research sandbox (no network), "
                               "Mathlib and dependencies from the server's shelf at the manifest's exact revisions; "
                               "the default targets include Cascade's Audit (route links, route independence, axioms, "
                               "compiler substitutions). After a successful build, Cascade's own import rules and "
                               "book boundary run on the compiled import graph (the book partition is reported, not "
                               "judged), `sorry` warnings are counted, and every declaration's axioms are compared "
                               "with the adopted build's. `ok` is true only when the build succeeded AND every rule "
                               "in `rules` passed; a rule that could not run is `unchecked`, never passed. "
                               "`outcome` says which. Not an adoption."
                               + (" A PROBE: an experimental substitution, never published." if m.get("probe") else "")}
    if patch is not None:
        receipt["source"] = {"base_commit": src_base, "patch_sha256": hashlib.sha256(patch.encode()).hexdigest(),
                             "patch_bytes": len(patch.encode()), "files": patch_files,
                             "reproduce": f"check out {src_base} of {m['repository']} and `git apply --binary` the "
                                          "kept patch; lean_tree_sha256 must then match"}
    else:
        receipt["source"] = {"base_commit": src_base, "patch": patch_files}
    C.write_file(ws, RECEIPT, json.dumps(receipt, indent=1) + "\n")
    kept = _keep_receipt(ws, receipt, axfull, patch)
    C.touch_ws(ws)
    return {**receipt, "receipt": RECEIPT, "kept_receipt": kept, "tail": res.get("tail", "")}


def _status(r) -> dict:
    if not isinstance(r, dict) or not r.get("checked"):
        return {"status": "unchecked", "why": (r or {}).get("why", "not reported") if isinstance(r, dict) else
                "not reported"}
    return {"status": "passed" if r.get("ok") else "failed",
            **({"violations": r["violations"]} if "violations" in r else {})}


def _keep_receipt(ws: str, receipt: dict, axfull: dict | None, patch: str | None = None) -> str:
    """Every run's receipt, with the full axiom comparison, in the gateway's state: kept after the workspace
    retires (#251), with the patch of the source it checked beside it (<stamp>.patch). The gateway
    state is sealed in every backup, so a candidate checked here is recoverable from the receipt alone."""
    d = RECEIPTS / ws
    d.mkdir(parents=True, exist_ok=True)
    name = receipt["checked_at"].replace(":", "") + ".json"
    if patch is not None:
        pf = d / (name[:-5] + ".patch")
        pf.write_text(patch)
        receipt["source"]["patch"] = f"{ws}/{pf.name}"
    C.atomic_json(d / name, {**receipt, "axiom_comparison_full": axfull})
    return f"{ws}/{name}"


def source_patch(ws: str, base: str) -> tuple[str, int]:
    """(patch, files): the checked tree against `base`, tracked and untracked, without build outputs or the receipt.
    Read through a temporary index, so the workspace's own index and files are never touched."""
    fd, idx = tempfile.mkstemp(prefix="srcidx-", dir=C.STATE)
    os.close(fd)
    try:
        env = {"GIT_INDEX_FILE": idx}
        C.git(ws, "read-tree", base, env_extra=env)
        C.git(ws, "add", "-A", "--", ".", *EXCLUDE, f":(exclude){RECEIPT}", env_extra=env)
        names = C.git(ws, "diff", "--cached", "--name-only", base, env_extra=env).split()
        return C.git(ws, "diff", "--cached", "--binary", "--full-index", base, env_extra=env), len(names)
    finally:
        try:
            os.unlink(idx)
        except OSError:
            pass


def baseline_axioms():
    """(map, provenance) of the adopted ordinary build's per-declaration axioms (deploy step 55), or (None, why)."""
    try:
        ident = C.foundation_identity(C.ordinary_build_name())
    except Exception as e:  # noqa: BLE001 — reported in the receipt, never fatal to a check
        return None, {"why": f"the adopted build could not be resolved ({e})"}
    d = C.DIRECTORY / ident["build_id"] / "axioms"
    try:
        meta = json.loads((d / "META.json").read_text())
        data = (d / "axioms.tsv").read_bytes()
    except (OSError, ValueError):
        return None, {"why": f"no axiom baseline for {ident['build_id']} yet (deploy step 55 builds it)"}
    if hashlib.sha256(data).hexdigest() != meta.get("axioms_sha256"):
        return None, {"why": "the baseline's axioms.tsv does not match its recorded digest"}
    base = {}
    for ln in data.decode().splitlines():
        if ln:
            n, _, a = ln.partition("\t")
            base[n] = tuple(x for x in a.split(",") if x)
    return base, {"build_id": meta.get("build_id"), "release": meta.get("release"), "declarations": len(base),
                  "axioms_sha256": meta.get("axioms_sha256"), "extractor_sha256": meta.get("extractor_sha256")}


def axiom_comparison(amap):
    """Per-declaration axiom comparison with the adopted build (#251): (summary for the receipt, full result)."""
    if not isinstance(amap, dict) or not amap.get("checked"):
        why = amap.get("why") if isinstance(amap, dict) else "the check returned no axiom map"
        return {"checked": False, "why": why}, None
    new = {n: tuple(k.split(",")) if k else () for k, names in amap["by_axioms"].items() for n in names}
    base, prov = baseline_axioms()
    if base is None:
        return {"checked": False, "why": prov["why"], "declarations": len(new)}, None
    if prov.get("extractor_sha256") != amap.get("extractor_sha256"):
        return {"checked": False, "why": "the baseline was made by another extractor version; redeploy step 55",
                "baseline": prov}, None
    changed = [{"decl": n, "adopted": list(base[n]), "now": list(new[n]),
                "added": sorted(set(new[n]) - set(base[n])), "removed": sorted(set(base[n]) - set(new[n]))}
               for n in sorted(new.keys() & base.keys()) if new[n] != base[n]]
    only_new = [{"decl": n, "axioms": list(new[n])} for n in sorted(new.keys() - base.keys())]
    only_base = sorted(base.keys() - new.keys())
    std = {"propext", "Classical.choice", "Quot.sound"}
    nonstandard = sorted({a for v in new.values() for a in v} - std)
    full = {"changed": changed, "new_declarations": only_new, "absent_declarations": only_base}
    summary = {"checked": True, "baseline": prov, "declarations": len(new),
               "established": "mechanically: collectAxioms for every declaration of both builds",
               "changed": len(changed), "new_declarations": len(only_new), "absent_declarations": len(only_base),
               "gained_axioms": len([c for c in changed if c["added"]]),
               "lost_axioms": len([c for c in changed if c["removed"]]),
               "axioms_beyond_the_standard_three": nonstandard,
               "changed_listed": changed[:LISTED], "new_listed": only_new[:LISTED], "absent_listed": only_base[:LISTED],
               "complete_lists": "in the kept receipt" if max(len(changed), len(only_new), len(only_base)) > LISTED
               else "all listed here"}
    return summary, full


def retire_idle_probes(now: datetime.datetime | None = None) -> list[dict]:
    """Retire probe workspaces unused for PROBE_IDLE_DAYS (Owner, Q2; #251). Files go under .retired as for any
    retirement; receipts stay in RECEIPTS. Release (candidate/port) and research workspaces are not touched."""
    now = now or datetime.datetime.now(datetime.timezone.utc)
    done = []
    for p in sorted((C.STATE / "workspaces").glob("*.json")):
        try:
            m = json.loads(p.read_text())
        except (OSError, ValueError):
            continue
        if not m.get("probe") or m.get("retired_at"):
            continue
        if re.fullmatch(r"C\d{3}|CT-\d{2,3}", str(m.get("commission") or "")):
            continue          # a Phase C candidate foundation lives as long as its reconstruction
        try:
            last = datetime.datetime.fromisoformat(str(m.get("last_used_at") or m.get("created_at")).replace("Z", "+00:00"))
        except ValueError:
            continue
        if (now - last).days < PROBE_IDLE_DAYS:
            continue
        try:
            C.retire_ws(C.Principal("probe-idle-retirement", "gateway", ["lean"]), m["ws"],
                        reason=f"unused for {PROBE_IDLE_DAYS} days (probe lifetime, #251)")
            done.append({"ws": m["ws"], "last_used_at": m.get("last_used_at")})
        except Exception as e:  # noqa: BLE001 — one failure must not stop the sweep
            done.append({"ws": m["ws"], "error": str(e)[:300]})
    if done:
        RECEIPTS.mkdir(parents=True, exist_ok=True)
        with open(RECEIPTS / "_idle_retirements.jsonl", "a") as f:
            f.write(json.dumps({"at": C.now(), "retired": done}) + "\n")
    return done


def _refuse_probe(m: dict):
    if m.get("probe") or m.get("publishable") is False or PROBE_RE.match(m.get("branch") or ""):
        raise C.Forbidden(f"{m.get('ws')} is a probe workspace (Mode B): its substitutions are experiments and are "
                          "never published, whatever the connection's permissions. To propose the change, make a "
                          "release workspace on a candidate/* branch and apply it there.")


def publish(principal: C.Principal, ws: str, message: str) -> dict:
    _refuse_probe(C.get_ws(ws))          # before the permission check: no grant publishes a probe
    C.require(principal, "release")      # pushing to Cascade is its own grant (Owner, 6 Dec 2026), not `lean`
    m = _release_ws(ws)
    if not BRANCH_RE.match(m["branch"]):
        raise C.Forbidden("release workspaces push only candidate/* and port/* branches")
    if not message or len(message) > 2000:
        raise C.GatewayError("a commit message (≤2000 chars) is required")
    C.git(ws, "add", "-A", "--", ".", *EXCLUDE)
    staged = [x for x in C.git(ws, "diff", "--cached", "--name-only", "-z").split("\0") if x]
    committed = None
    if staged:
        for rel in staged:
            fp = C.WS_ROOT / ws / "repo" / rel
            if fp.is_file() and not fp.is_symlink() and any(k in fp.open("rb").read(1_000_000) for k in C.PROTECTED_MARKERS):
                C.git(ws, "reset", "-q")
                raise C.Forbidden(f"{rel} looks like protected case-bank material; it was not committed")
        C.git(ws, "-c", f"user.name={principal.name} (Cascade Lab {ws})", "-c",
              "user.email=cascade-lab@users.noreply.github.com", "commit", "-q",
              f"--author={principal.name} via Cascade Lab <cascade-lab@users.noreply.github.com>", "-m",
              message + f"\n\nCascade-Lab-Workspace: {ws}\nCascade-Lab-Release-Toolchain: {m.get('toolchain')}\n"
              f"Cascade-Lab-Mathlib-Shelf: {m.get('shelf')}\nCascade-Research-Via: informal")
        committed = C.git(ws, "rev-parse", "HEAD").strip()
    res = {"committed": bool(committed), "commit": committed or C.git(ws, "rev-parse", "HEAD").strip(),
           "files": staged[:200], "branch": m["branch"], "push": push(ws, m["branch"])}
    return res


def _history(url, env):
    """The commits of the default branch at `url`, without their files."""
    with tempfile.TemporaryDirectory(dir=C.STATE) as d:
        for args in (("init", "-q", "--bare"), ("fetch", "-q", "--no-tags", "--filter=tree:0", url, "HEAD")):
            p = subprocess.run(["git", f"--git-dir={d}", *args], env=env, capture_output=True, text=True, timeout=300)
            if p.returncode:
                raise C.GatewayError(f"Cascade's default branch could not be read, so nothing was pushed: {p.stderr[-300:]}")
        return set(subprocess.run(["git", f"--git-dir={d}", "rev-list", "FETCH_HEAD"], env=env, capture_output=True, text=True, check=True).stdout.split())


def push(ws: str, branch: str) -> dict:
    _refuse_probe(C.get_ws(ws))
    if not BRANCH_RE.match(branch):
        raise C.Forbidden("refusing to push outside candidate/* and port/*")
    key = C.STATE / "secrets/cascade-release-key"
    if not key.exists():
        return {"pushed": False, "why": "no Cascade push key on the server yet (Owner: `cascade-admin release key`, "
                                        "then add it to Cascade as a deploy key with write access)"}
    ssh = (f"ssh -i {key} -o IdentitiesOnly=yes -o StrictHostKeyChecking=yes "
           f"-o UserKnownHostsFile={C.STATE}/secrets/known_hosts")
    url = RELEASE_REPO_URL.replace("https://github.com/", "git@github.com:") + ".git"
    env = {"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_SSH_COMMAND": ssh, "GIT_TERMINAL_PROMPT": "0"}
    if first := C.first_commits(ws):
        if not first <= _history(url, env):
            raise C.GatewayError(f"{ws} does not stand on the history of Cascade's default branch, so nothing was pushed; "
                                 "make a new release workspace and bring your files over")
    p = subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "-c", "core.hooksPath=/dev/null", "push", url,
                        f"HEAD:refs/heads/{branch}"], env=env, capture_output=True, text=True, timeout=300)
    return {"pushed": p.returncode == 0, "detail": (p.stderr or p.stdout)[-600:],
            "compare": f"{RELEASE_REPO_URL}/compare/main...{branch}" if p.returncode == 0 else None}


def register(mcp, me, RO, bind=None):
    """Add the release tools to the gateway's MCP server; returns the REST operations. `bind` resolves an optional
    commission and participant (research.bind) for a probe's attribution."""

    async def _create(workspace, branch, base=None, probe=False, commission=None, participant_id=None):
        b = None
        if bind is not None and (commission or participant_id):
            b = await bind(me(), commission, participant_id, "workspace_create")
        return create(me(), workspace, branch, base, probe, b)

    @mcp.tool()
    async def release_workspace_create(workspace: str, branch: str, base: str | None = None,
                                       probe: bool = False, commission: str | None = None,
                                       participant_id: str | None = None) -> dict:
        """Create a release workspace: a checkout of Cascade itself (WillWhittakerDHP/Cascade) on `branch`
        (candidate/<name> or port/<name>; an existing branch is checked out, otherwise it starts from `base`), for
        work on Cascade's own sources, e.g. proof repairs for a new toolchain. Its Lean project (NATIVE/LEAN) is where
        a foundation usually is, so file_read/file_write, lake (build …), beam and lean_snippet work on it as usual;
        the toolchain is the checkout's lean-toolchain, and Mathlib comes from the server's shelf at the manifest's
        exact revisions (offline). Says `ready: false` with the fix when the server can't serve those pins.
        Informal: no commission; the pushed branch is what gets reviewed.
        probe=true uses the shared cascade-probe slot (Mode B, real substitution): the same release-shaped workspace on a local probe/<name> branch,
        for replacing a declaration in Cascade itself and rebuilding to verify what `lab dir compare` predicted.
        A probe starts at the adopted release's tag (base: a branch, tag:<name> or a full commit), records the
        commission and participant given, and is retired after 14 days unused (receipts are kept); a Phase C
        commission's probe (its candidate foundation) is not retired for idleness. It can be checked
        with release_check but is never published: release_publish refuses it whatever the connection's
        permissions, and its checkout has no push URL. Adoption stays the Owner's."""
        return await _create(workspace, branch, base, probe, commission, participant_id)

    @mcp.tool()
    async def release_check(workspace: str, targets: list[str] | None = None, commission: str | None = None,
                            participant_id: str | None = None) -> dict:
        """Build a release or probe workspace's Lean project (default targets, which include Cascade's Audit: route
        links, route independence, axioms, compiler substitutions) in the sandbox, and write the receipt
        RELEASE_CHECK.json into the checkout: head, Lean tree digest, toolchain, Mathlib revision, failed modules,
        the Audit's report, time and resources. After a successful build it also runs Cascade's import rules and book
        boundary, counts `sorry` warnings, and compares every declaration's axioms with the adopted build's.
        `ok` is true only when the build succeeded and every rule passed; `build_ok` is the build alone; `rules`
        gives each rule as passed, failed or unchecked; `outcome` says it in words. One build runs at a time: when
        the slot is busy the call returns at once naming what is running. Every receipt is also kept on the server
        after the workspace retires, with the exact source it built: a patch from the workspace's base commit (for a
        probe, the release tag) to the checked tree, so a candidate stays recoverable after the workspace goes.
        `commission` and `participant_id` attribute the check to its caller (a successor working on an inherited
        probe); the receipt keeps the workspace's own commission too. Evidence for a review, not an adoption."""
        return await check(me(), workspace, targets, commission, participant_id)

    @mcp.tool()
    async def release_publish(workspace: str, message: str) -> dict:
        """Commit a release workspace's changes (never .lake build outputs) and push its candidate/* or port/*
        branch to Cascade. main and tags are never written. Returns the compare link. Informal:
        stamped with your connection."""
        return publish(me(), workspace, message)

    # REST takes the tools' own argument names (`workspace`), as MCP does
    return {"release_workspace_create": (lambda workspace, **k: _create(workspace, **k), True),
            "release_check": (lambda workspace, **k: check(me(), workspace, **k), True),
            "release_publish": (lambda workspace, **k: publish(me(), workspace, **k), False)}
