#!/usr/bin/env python3
"""CascadeRuntime — provision and verify the exact Lean/Mathlib execution environment for a Cascade foundation.

Which foundation: a runtime lock binds one exact native source (archive, manifest, file count), the toolchain and
package pins, and the compiled artifacts made from that source.  The lock is chosen by `--lock PATH`, else
$CASCADE_RUNTIME_LOCK, else — when this kit sits in the Cascade repository — the foundation selected by the
repository (`--foundation ID`, $CASCADE_FOUNDATION, or the source of VERSIONS.json `cascade.active_release`; see scripts/foundation.py), whose
lock digest is checked against VERSIONS.json; a standalone kit uses its own RUNTIME_LOCK.json, the active release's lock.
(The lock's key `n` and the word "N" in messages below denote whichever native source the lock binds.)

Separately versioned execution resources; not mathematics and not a dependency of the canonical
books.  Python >= 3.10, standard library only (zstd decompression: see `_zstd_reader`).

Order of preference (every step verifies identity and refuses mismatches):
  1. a compatible local installation already present (discovered, version + commit + Lake checked);
  2. local bundles (`--bundle DIR`, or $CASCADE_RUNTIME_BUNDLE), digests checked before use;
  3. network, ONLY with `--network`, from the official sources, bounded retries, digests checked.
Nothing is silently substituted: a mismatching install/cache is quarantined (renamed aside) and
rebuilt or restored; a mismatching *source* (N or a pinned package) is refused.

Exit codes: 0 ok · 1 verification failed / mismatch refused · 2 execution or environment failure ·
3 required resource unavailable offline (actionable message printed).
"""
import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import urllib.request
from pathlib import Path

KIT = Path(__file__).resolve().parent.parent
KIT_VERSION = "1.1.5"
LOCK = None            # set by select_lock() before any command runs
LOCK_INFO = {}
RT_ID = f"CascadeRuntime-{KIT_VERSION}"
NCACHE_STAMP = "cascade-runtime-ncache.json"
PROFILE_STAMP = "cascade-runtime-profile.json"


class Refused(Exception):
    """Identity mismatch: refuse (exit 1)."""


class Unavailable(Exception):
    """A needed resource is not available locally and network was not allowed or failed (exit 3)."""


_RESOLVER = []


def _repo_resolver():
    """scripts/foundation.py of the repository this kit belongs to, or None for a standalone kit."""
    if not _RESOLVER:
        _RESOLVER.append(_load_resolver())
    return _RESOLVER[0]


def _load_resolver():
    repo = KIT.parent
    f = repo / "scripts" / "foundation.py"
    if not ((repo / "VERSIONS.json").is_file() and f.is_file()):
        return None
    import importlib.util
    spec = importlib.util.spec_from_file_location("cascade_foundation", f)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def select_lock(lock=None, foundation=None):
    """Choose and load the runtime lock (see the module docstring); refuse a lock that does not verify."""
    global LOCK, LOCK_INFO, RT_ID
    info = {}
    if lock or os.environ.get("CASCADE_RUNTIME_LOCK"):
        path = Path(lock or os.environ["CASCADE_RUNTIME_LOCK"]).expanduser().resolve()
        info["selected_by"] = "--lock" if lock else "CASCADE_RUNTIME_LOCK"
        if foundation:
            info["foundation_requested"] = foundation
    else:
        fnd = _repo_resolver()
        if fnd is None:
            if foundation:
                raise Refused(f"--foundation {foundation}: this kit is not inside the Cascade repository; pass --lock")
            path = KIT / "RUNTIME_LOCK.json"
            info["selected_by"] = "standalone kit default (RUNTIME_LOCK.json)"
        else:
            try:
                ctx = fnd.resolve(foundation)
            except fnd.FoundationError as e:
                raise Refused(str(e))
            probs = fnd.check(ctx, archive=False)
            if probs:
                raise Refused(f"foundation {ctx['id']}: " + "; ".join(probs))
            path = Path(ctx["lock_path"])
            info.update(foundation=ctx["id"], selected_by=ctx["selected_by"], adopted=ctx["adopted"],
                        build_key_registered=ctx["build_key"])
    if not path.is_file():
        raise Refused(f"runtime lock {path} not found")
    LOCK = json.loads(path.read_text())
    info.update(path=str(path), sha256=sha256_file(path), lock_runtime_version=LOCK.get("runtime_version"),
                source_archive_sha256=LOCK["n"]["archive_sha256"], source_manifest_sha256=LOCK["n"]["manifest_sha256"])
    LOCK_INFO = info
    RT_ID = f"CascadeRuntime-{KIT_VERSION} (lock {LOCK.get('runtime_version')})"
    return info


def log(*a):
    print("[cascade-runtime]", *a, file=sys.stderr, flush=True)


def sha256_file(p, h=None):
    h = h or hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def run(cmd, cwd=None, env=None, timeout=None, capture=True):
    t0 = time.time()
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, timeout=timeout, capture_output=capture, text=True)
        rc, out, err = p.returncode, p.stdout or "", p.stderr or ""
    except FileNotFoundError as e:
        rc, out, err = 127, "", str(e)
    except subprocess.TimeoutExpired as e:
        rc, out, err = 124, (e.stdout or "") if isinstance(e.stdout, str) else "", "timeout"
    return {"cmd": [str(c) for c in cmd], "cwd": str(cwd) if cwd else os.getcwd(), "exit": rc,
            "secs": round(time.time() - t0, 2), "stdout": out, "stderr": err}


def export_check(found, proj, out_dir):
    """Lean's own kernel over the whole exported environment, as `lake check` does it (1.1.3; the release tier's gate
    by the Owner's ruling on issue #220, option a): `lake check` with LAKE_CHECK_EXPORT=1 writes the NDJSON export of
    the default targets, then `lake check --from-export` replays it in Lean's kernel. The same check the server's
    native check and the paranoid-check workflow run, reporting the export's digest."""
    out = Path(out_dir); out.mkdir(parents=True, exist_ok=True)
    exp = out / "export.ndjson"
    env = lean_env(found)
    lake = str(Path(found["bin"]) / "lake")
    t0 = time.time()
    with open(exp, "wb") as fo:
        p = subprocess.run([lake, "check"], cwd=proj, stdout=fo, stderr=subprocess.PIPE,
                           env=env | {"LEAN_ABORT_ON_PANIC": "1", "LAKE_CHECK_EXPORT": "1"})
    e = {"exit": p.returncode, "secs": round(time.time() - t0, 2), "bytes": exp.stat().st_size,
         "stderr_tail": p.stderr.decode(errors="replace")[-400:]}
    if p.returncode != 0 or e["bytes"] == 0:
        return {"ok": False, "export": e, "check": None}
    e["sha256"] = sha256_file(exp)
    r = run([lake, "check", "--from-export", str(exp)], cwd=proj, env=env | {"LEAN_ABORT_ON_PANIC": "1"}, timeout=7200)
    c = {"exit": r["exit"], "secs": r["secs"], "tail": (r["stdout"] + r["stderr"])[-800:]}
    return {"ok": r["exit"] == 0, "kernel": "lean (lake check --from-export)", "export": e, "check": c}


def kernel_replay(found, proj, mods, batch=0):
    """leanchecker kernel replay of `mods`. batch=0: one process (the old behaviour). batch=N: N modules per process,
    and a batch that dies on a signal (exit < 0, e.g. -11) is replayed again one module at a time, so the report
    names the module that crashes the checker rather than only the batch (1.1.2; issue #220)."""
    env = lean_env(found) | {"LEAN_PATH": lean_path(proj)}
    chk = Path(found["bin"]) / "leanchecker"

    def one(ms):
        r = run([chk] + ms, cwd=proj, env=env, timeout=7200)
        return {"modules": ms, "exit": r["exit"], "secs": r["secs"], "tail": (r["stdout"] + r["stderr"])[-600:]}
    if not batch or batch >= len(mods):
        return one(mods)
    runs, isolated = [], []
    for i in range(0, len(mods), batch):
        b = one(mods[i:i + batch])
        runs.append({k: b[k] for k in ("exit", "secs")} | {"first": b["modules"][0], "n": len(b["modules"]),
                                                            **({"tail": b["tail"]} if b["exit"] else {})})
        if b["exit"] < 0:                                       # killed by a signal: find which module(s)
            for m in b["modules"]:
                x = one([m])
                if x["exit"]:
                    isolated.append(x)
    bad = [r for r in runs if r["exit"]]
    return {"modules": mods, "batch": batch, "batches": runs, "isolated_failures": isolated,
            "exit": (bad[0]["exit"] if bad else 0), "secs": round(sum(r["secs"] for r in runs), 2),
            "tail": "" if not bad else f"{len(bad)} of {len(runs)} batches failed; isolated: "
                                       + ", ".join(f"{x['modules'][0]} (exit {x['exit']})" for x in isolated)}


# ---------------------------------------------------------------- locations
def runtime_home(arg=None):
    h = arg or os.environ.get("CASCADE_RUNTIME_HOME")
    if not h and _repo_resolver() is not None:      # in the repository: the same place scripts/env.sh names
        h = str(_repo_resolver().cascade_home() / "runtime-home")
    if not h:
        base = os.environ.get("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
        h = str(Path(base) / "cascade-runtime")
    return Path(h).expanduser().resolve()


def toolchain_dir(home):
    return home / "toolchains" / LOCK["lean"]["dist_name"]


def mathlib_cache_dir(home):
    return home / "mathlib-cache" / LOCK["mathlib"]["rev"]


def bundle_dirs(args):
    ds = list(args.bundle or [])
    if os.environ.get("CASCADE_RUNTIME_BUNDLE"):
        ds += os.environ["CASCADE_RUNTIME_BUNDLE"].split(os.pathsep)
    return [Path(d).expanduser().resolve() for d in ds if d]


def find_artifact(args, kind):
    """Locate an artifact of `kind` in a bundle directory via its BUNDLE.json; verify every part."""
    for d in bundle_dirs(args):
        idx = d / "BUNDLE.json"
        if not idx.exists():
            continue
        b = json.loads(idx.read_text())
        a = b["artifacts"].get(kind)
        if a:
            return d, pinned(kind, a, d)
    return None, None


def pinned(kind, a, d):
    """The digest an artifact must have comes from RUNTIME_LOCK.json (part of the verified kit), never from the
    bundle's own BUNDLE.json (CL-02 critique I2).  An artifact the lock does not pin is refused unless
    $CASCADE_RUNTIME_ALLOW_UNPINNED=1 (for bundles you packed yourself; reported as unpinned)."""
    if kind == "lean":
        want = {"sha256": LOCK["lean"]["official_sha256"]}
    else:
        want = (LOCK.get("artifacts") or {}).get(kind)
    if want is None:
        if os.environ.get("CASCADE_RUNTIME_ALLOW_UNPINNED") == "1":
            return dict(a, pinned=False)
        raise Refused(f"bundle {d}: artifact '{kind}' is not pinned by RUNTIME_LOCK.json; refusing "
                      "(set CASCADE_RUNTIME_ALLOW_UNPINNED=1 only for a bundle you packed yourself)")
    for k in ("sha256", "key"):
        if k in want and a.get(k) != want[k]:
            raise Refused(f"bundle {d}: artifact '{kind}' {k} {str(a.get(k))[:16]}… differs from the lock's "
                          f"{want[k][:16]}…; refusing")
    return dict(a, pinned=True)


def assemble(d, art, workdir):
    """Return a path to the whole artifact; parts are concatenated and the WHOLE digest is checked."""
    parts = art.get("parts") or [art["file"]]
    for p in parts:
        if not (d / p).exists():
            raise Unavailable(f"bundle part missing: {d / p}")
    if len(parts) == 1:
        path = d / parts[0]
        got = sha256_file(path)
    else:
        path = Path(workdir) / art["file"]
        h = hashlib.sha256()
        with open(path, "wb") as out:
            for p in parts:
                with open(d / p, "rb") as f:
                    for b in iter(lambda: f.read(1 << 20), b""):
                        h.update(b)
                        out.write(b)
        got = h.hexdigest()
    if got != art["sha256"]:
        raise Refused(f"artifact {art['file']} digest {got[:16]}… != expected {art['sha256'][:16]}… (corrupt or wrong bundle)")
    return path


# ---------------------------------------------------------------- zstd
def _zstd_reader(path):
    """A readable stream of the decompressed bytes of a .zst file, by the first available method."""
    for tool in ("zstd", "unzstd"):
        exe = shutil.which(tool)
        if exe:
            p = subprocess.Popen([exe, "-dc", str(path)], stdout=subprocess.PIPE)
            return p.stdout, f"{tool} CLI"
    try:
        from compression import zstd  # Python >= 3.14
        return zstd.open(path, "rb"), "compression.zstd (stdlib)"
    except ImportError:
        pass
    try:
        import zstandard
    except ImportError:
        vend = sorted((KIT / "vendor").glob(f"zstandard-*-cp{sys.version_info[0]}{sys.version_info[1]}-*.whl"))
        if vend:
            target = Path(tempfile.mkdtemp(prefix="crt-zstd-"))
            import zipfile
            with zipfile.ZipFile(vend[-1]) as z:
                z.extractall(target)
            sys.path.insert(0, str(target))
            import zstandard  # noqa: F811
            return zstandard.ZstdDecompressor().stream_reader(open(path, "rb")), f"zstandard {zstandard.__version__} (vendored wheel {vend[-1].name})"
        else:
            raise Unavailable("no zstd decompressor: install the `zstd` CLI, or `pip install zstandard`, "
                              f"or add a zstandard wheel for cp{sys.version_info[0]}{sys.version_info[1]} to {KIT/'vendor'}")
    return zstandard.ZstdDecompressor().stream_reader(open(path, "rb")), f"zstandard {zstandard.__version__}"


def _no_owner(member, path):
    """tarfile's "tar" filter, and never the archive's owners: extracted files belong to whoever extracts them.
    (1.1.1: a bundle packed on a CI runner records uid 1001; extracted by root, git then refused the package
    checkouts as "dubious ownership".)"""
    member = tarfile.tar_filter(member, path)
    return member.replace(uid=None, gid=None, uname=None, gname=None, deep=False)


def _owner0(ti):
    """Pack with a neutral owner (root, numeric 0) so a bundle carries no packing machine's account."""
    ti.uid = ti.gid = 0
    ti.uname = ti.gname = "root"
    return ti


def extract_tar(path, dest, compression=None):
    dest.mkdir(parents=True, exist_ok=True)
    if compression == "zst":
        stream, how = _zstd_reader(path)
        with tarfile.open(fileobj=stream, mode="r|") as t:
            t.extractall(dest, filter=_no_owner)
        return how
    with tarfile.open(path, "r:*") as t:
        t.extractall(dest, filter=_no_owner)
    return "tarfile"


# ---------------------------------------------------------------- Lean
def probe_lean(bindir):
    """Identity of a candidate toolchain bin directory: version, commit, Lake, target, exec bits."""
    b = Path(bindir)
    L = LOCK["lean"]
    r = {"bin": str(b), "ok": False, "reasons": []}
    for exe in ("lean", "lake"):
        p = b / exe
        if not p.exists():
            r["reasons"].append(f"{exe} missing")
        elif not os.access(p, os.X_OK):
            r["reasons"].append(f"{exe} not executable")
    if r["reasons"]:
        return r
    v = run([b / "lean", "--version"], timeout=60)
    g = run([b / "lean", "--githash"], timeout=60)
    k = run([b / "lake", "--version"], timeout=60)
    r.update(version=v["stdout"].strip(), githash=g["stdout"].strip(), lake=k["stdout"].strip())
    if v["exit"] or g["exit"] or k["exit"]:
        r["reasons"].append(f"execution failed (exits {v['exit']},{g['exit']},{k['exit']}): {(v['stderr'] or g['stderr'] or k['stderr'])[:300]}")
        return r
    if f"version {L['version']}," not in r["version"]:
        r["reasons"].append(f"wrong version: {r['version']!r}")
    if r["githash"] != L["commit"]:
        r["reasons"].append(f"wrong commit: {r['githash']!r}")
    if not r["lake"].startswith(L["lake_version_prefix"]):
        r["reasons"].append(f"wrong Lake: {r['lake']!r}")
    r["target"] = L["target"] if L["target"] in r["version"] else None
    r["provenance"] = "official-release-identity" if r["target"] else "same-commit build without target triple (e.g. source build); accepted, recorded"
    r["ok"] = not r["reasons"]
    return r


def lean_candidates(home):
    c = []
    if os.environ.get("CASCADE_RUNTIME_LEAN_BIN"):
        c.append(("env CASCADE_RUNTIME_LEAN_BIN", os.environ["CASCADE_RUNTIME_LEAN_BIN"]))
    c.append(("runtime home", str(toolchain_dir(home) / "bin")))
    c.append(("elan", str(Path.home() / ".elan" / "toolchains" / f"leanprover--lean4---v{LOCK['lean']['version']}" / "bin")))
    for d in os.environ.get("PATH", "").split(os.pathsep):
        if d and (Path(d) / "lean").exists():
            c.append(("PATH", d))
    seen, out = set(), []
    for src, d in c:
        if d not in seen:
            seen.add(d)
            out.append((src, d))
    return out


def discover_lean(home):
    tried = []
    for src, d in lean_candidates(home):
        if not (Path(d) / "lean").exists():
            continue
        p = probe_lean(d)
        p["source"] = src
        tried.append(p)
        if p["ok"]:
            return p, tried
    return None, tried


def install_lean(args, home):
    found, tried = discover_lean(home)
    if found and not args.reinstall:
        log(f"Lean {LOCK['lean']['version']} found ({found['source']}): {found['bin']}")
        return {"action": "reused", **found, "rejected": [t for t in tried if not t["ok"]]}
    tdir = toolchain_dir(home)
    if tdir.exists():
        q = tdir.with_name(tdir.name + f".quarantine-{int(time.time())}")
        tdir.rename(q)
        log(f"existing toolchain at {tdir} failed identity; quarantined to {q}")
    tdir.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="crt-lean-", dir=tdir.parent) as tmp:
        d, art = find_artifact(args, "lean")
        src = None
        if art:
            path = assemble(d, art, tmp)
            src = f"bundle {d}"
        elif args.network:
            path = Path(tmp) / LOCK["lean"]["official_file"]
            download(LOCK["lean"]["official_url"], path, LOCK["lean"]["official_sha256"], args.retries)
            src = "network (official release)"
        else:
            raise Unavailable(f"no compatible Lean {LOCK['lean']['version']} found and no `lean` artifact in any --bundle; "
                              "re-run with --bundle DIR (CascadeRuntime lean bundle), or --network, or "
                              "build from source with scripts/build_lean_from_source.sh (~85 min on 2 cores)")
        if sha256_file(path) != LOCK["lean"]["official_sha256"]:
            raise Refused("Lean archive digest differs from the official release digest in RUNTIME_LOCK.json")
        how = extract_tar(path, Path(tmp) / "x", "zst")
        staged = Path(tmp) / "x" / LOCK["lean"]["dist_name"]
        p = probe_lean(staged / "bin")
        if not p["ok"]:
            raise Refused(f"extracted toolchain failed identity: {p['reasons']}")
        staged.rename(tdir)
    p = probe_lean(tdir / "bin")
    log(f"installed Lean from {src} via {how} → {tdir}")
    return {"action": "installed", "from": src, "decompressor": how, **p}


def download(url, dest, sha, retries):
    last = None
    for attempt in range(1, retries + 2):
        try:
            log(f"download attempt {attempt}: {url}")
            with urllib.request.urlopen(url, timeout=120) as r, open(dest, "wb") as f:
                shutil.copyfileobj(r, f, 1 << 20)
            if sha and sha256_file(dest) != sha:
                raise Refused(f"downloaded file digest mismatch for {url}")
            return
        except urllib.error.HTTPError as e:
            last = e
            if e.code in (401, 403, 404, 407):
                break  # policy or absence: retrying will not help
        except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
            last = e
        time.sleep(min(10, 2 * attempt))
    raise Unavailable(f"download failed ({last}); if this is HTTP 403 the host is blocked for this session — "
                      "use a local --bundle instead of retrying")


# ---------------------------------------------------------------- project (N's LEAN dir)
def lean_env(lean):
    env = dict(os.environ)
    env["PATH"] = lean["bin"] + os.pathsep + env.get("PATH", "")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def check_project(project):
    """N must be byte-exact against its exact manifest and its pins must equal the lock. A tree that holds NATIVE/LEAN
    alone is checked against the manifest's LEAN/ rows (1.1.4)."""
    proj = Path(project).resolve()
    nroot = proj.parent.parent  # .../N/NATIVE/LEAN -> .../N
    man = nroot / "NATIVE_MANIFEST.sha256"
    res = {"project": str(proj), "n_root": str(nroot)}
    if not man.exists():
        raise Refused(f"{man} not found: --project must be NATIVE/LEAN of an exact N extraction")
    if sha256_file(man) != LOCK["n"]["manifest_sha256"]:
        raise Refused("NATIVE_MANIFEST.sha256 is not the exact manifest of the source this runtime lock binds "
                      f"({LOCK['n']['manifest_sha256'][:16]}…, lock {LOCK_INFO.get('path')}); select the matching "
                      "foundation instead of reusing this tree")
    native = nroot / "NATIVE"
    alone = os.listdir(native) == ["LEAN"]
    bad, n, checked = [], 0, 0
    for line in man.read_text().splitlines():
        if line.strip():
            dg, rel = line.split(None, 1)
            rel = rel.lstrip("*").strip()
            n += 1
            if alone and not rel.removeprefix("./").startswith("LEAN/"):
                continue
            checked += 1
            p = nroot / "NATIVE" / rel
            if not p.exists() or sha256_file(p) != dg:
                bad.append(rel)
    listed = {ln.split(None, 1)[1].lstrip("*").strip().removeprefix("./") for ln in man.read_text().splitlines() if ln.strip()}
    unlisted = []
    for dp, dns, fns in os.walk(native):
        rel = Path(dp).relative_to(native).as_posix()
        if rel in ("LEAN", "BENCH"):
            dns[:] = [d for d in dns if d != ".lake"]          # build output: not walked (thousands of files)
        for f in fns + [d for d in dns if (Path(dp) / d).is_symlink()]:
            r = f if rel == "." else f"{rel}/{f}"
            if r not in listed:
                unlisted.append(r)
    unlisted.sort()
    res["part"] = "NATIVE/LEAN" if alone else "NATIVE"
    res["n_files_checked"], res["n_bad"], res["n_unlisted"] = checked, bad, unlisted
    if unlisted:
        raise Refused(f"files not in N's manifest under NATIVE/ (e.g. {unlisted[:3]}): Lake/Lean could load them "
                      "(a lakefile.lean overrides lakefile.toml); refusing")
    if bad or n != LOCK["n"]["files"]:
        raise Refused(f"N source differs from its manifest ({len(bad)} bad of {checked}; first: {bad[:3]}): refusing to "
                      "provision caches for a different source identity")
    m = json.loads((proj / "lake-manifest.json").read_text())
    pins = [{"name": p["name"], "url": p["url"], "rev": p["rev"]} for p in m["packages"]]
    if pins != LOCK["packages"]:
        raise Refused("lake-manifest.json pins differ from RUNTIME_LOCK.json")
    res["pins"] = "equal to lock"
    return res


def package_state(proj):
    out = {}
    for p in LOCK["packages"]:
        d = proj / ".lake" / "packages" / p["name"]
        if not d.exists():
            out[p["name"]] = "missing"
            continue
        h = run(["git", "-C", d, "rev-parse", "HEAD"], timeout=60)
        if h["exit"] != 0:
            out[p["name"]] = f"not a git checkout ({h['stderr'].strip()[:80]})"
            continue
        dirty = run(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], timeout=120)["stdout"].strip()
        out[p["name"]] = "ok" if h["stdout"].strip() == p["rev"] and not dirty else \
            f"rev {h['stdout'].strip()[:12]} (want {p['rev'][:12]}){' dirty' if dirty else ''}"
    return out


def install_deps(args, proj, lean, home):
    st = package_state(proj)
    rep = {"before": st}
    if any(v != "ok" for v in st.values()):
        pk = proj / ".lake" / "packages"
        if pk.exists() and any(v not in ("missing",) for v in st.values()):
            q = pk.with_name(f"packages.quarantine-{int(time.time())}")
            pk.rename(q)
            rep["quarantined"] = str(q)
        d, art = find_artifact(args, "deps-src")
        if art:
            with tempfile.TemporaryDirectory(prefix="crt-src-") as tmp:
                path = assemble(d, art, tmp)
                extract_tar(path, proj / ".lake")
            rep["from"] = f"bundle {d}"
        elif args.network:
            # Lake materializes the manifest's pinned revisions itself (never `lake update`, which may move pins).
            r = run(["lake", "exe", "cache", "get"], cwd=proj, env=lean_env(lean) | {"MATHLIB_CACHE_DIR": str(mathlib_cache_dir(home))},
                    timeout=7200)
            if r["exit"]:
                raise Unavailable(f"network fetch of pinned packages failed (exit {r['exit']}): {(r['stdout'] + r['stderr'])[-400:]}")
            rep["from"] = "network (git, pinned revisions)"
        else:
            raise Unavailable("pinned package sources missing; supply --bundle with deps-src, or --network")
        st = package_state(proj)
        rep["after"] = st
        if any(v != "ok" for v in st.values()):
            raise Refused(f"package sources do not match pins after restore: {st}")
    if getattr(args, "minimal", False):
        d, art = find_artifact(args, "closure")
        if not art:
            raise Unavailable("--minimal needs the `closure` artifact in a --bundle")
        with tempfile.TemporaryDirectory(prefix="crt-cl-") as tmp:
            path = assemble(d, art, tmp)
            extract_tar(path, proj / ".lake")
        rep["closure_from"] = f"bundle {d} (N import closure only; new imports outside it need mathlib-cache/network/compilation)"
        return rep
    # compiled dependency cache (Mathlib's own .ltar files, keyed by Mathlib's per-file hashes)
    cdir = mathlib_cache_dir(home)
    cdir.mkdir(parents=True, exist_ok=True)
    have = len(list(cdir.glob("*.ltar")))
    d, art = find_artifact(args, "mathlib-cache")
    if art and have < LOCK["mathlib"]["cache_files"]:
        with tempfile.TemporaryDirectory(prefix="crt-ltar-") as tmp:
            path = assemble(d, art, tmp)
            extract_tar(path, cdir)
        rep["cache_from"] = f"bundle {d}"
    env = lean_env(lean) | {"MATHLIB_CACHE_DIR": str(cdir)}
    if not args.network:
        r = run(["lake", "exe", "cache", "unpack"], cwd=proj, env=env, timeout=3600)
    else:
        r = run(["lake", "exe", "cache", "get"], cwd=proj, env=env, timeout=3600)
    rep["cache_cmd"] = {k: r[k] for k in ("cmd", "exit", "secs")} | {"tail": (r["stdout"] + r["stderr"])[-800:]}
    rep["cache_files_present"] = len(list(cdir.glob("*.ltar")))
    if r["exit"] != 0:
        raise Unavailable(f"`{' '.join(r['cmd'])}` failed (exit {r['exit']}); see cache_cmd.tail")
    d, art = find_artifact(args, "deps-native")
    if art:
        with tempfile.TemporaryDirectory(prefix="crt-nat-") as tmp:
            path = assemble(d, art, tmp)
            extract_tar(path, proj / ".lake")
        rep["native_from"] = f"bundle {d}"
    return rep


def ncache_key(lean):
    k = {"n_manifest_sha256": LOCK["n"]["manifest_sha256"], "lean_commit": LOCK["lean"]["commit"],
         "lean_target": lean.get("target"), "packages": LOCK["packages"], "runtime": "n-build-v1"}
    return hashlib.sha256(json.dumps(k, sort_keys=True).encode()).hexdigest(), k


def restore_n_cache(args, proj, lean):
    key, kobj = ncache_key(lean)
    build = proj / ".lake" / "build"
    stamp = proj / ".lake" / NCACHE_STAMP
    rep = {"key": key}
    if build.exists():
        cur = json.loads(stamp.read_text()).get("key") if stamp.exists() else None
        if cur == key:
            rep["action"] = "kept (stamp key matches)"
            return rep
        q = build.with_name(f"build.quarantine-{int(time.time())}")
        build.rename(q)
        rep["quarantined"] = str(q)
        rep["why"] = f"existing build stamp {cur!r} != key"
    d, art = find_artifact(args, "n-build")
    if not art:
        rep["action"] = "none available: N will be compiled from source by `lake build` (fresh kernel check)"
        return rep
    rep["artifact_pinned_by_lock"] = art.get("pinned")
    if art.get("key") != key:
        rep["action"] = "refused bundle n-build: key differs (different N/Lean/pins); building from source instead"
        rep["bundle_key"] = art.get("key")
        return rep
    with tempfile.TemporaryDirectory(prefix="crt-nb-") as tmp:
        path = assemble(d, art, tmp)
        extract_tar(path, proj / ".lake")
    stamp.write_text(json.dumps({"key": key, "key_inputs": kobj, "from": str(d), "artifact_sha256": art["sha256"]}, indent=1))
    rep["action"] = f"restored from bundle {d}"
    return rep


def lake_build(proj, lean, timeout=7200):
    r = run(["lake", "build"], cwd=proj, env=lean_env(lean), timeout=timeout)
    lines = (r["stdout"] + r["stderr"]).splitlines()
    built = sum(1 for x in lines if "] Built " in x)
    replayed = sum(1 for x in lines if "] Replayed " in x)
    errors = [x for x in lines if x.startswith("error")]
    return {"cmd": r["cmd"], "exit": r["exit"], "secs": r["secs"], "built": built, "replayed": replayed,
            "errors": errors[:20], "tail": "\n".join(lines[-3:])}


# ---------------------------------------------------------------- commands
def read_profile(proj):
    p = Path(proj) / ".lake" / PROFILE_STAMP
    try:
        return json.loads(p.read_text()) if p.exists() else None
    except ValueError:
        return {"unreadable": str(p)}


def profile_satisfies(proj, minimal):
    """Do this project's dependency resources, installed under the CURRENT lock, cover the requested profile?
    (`full` covers `minimal`.)  A stamp is a record of what this runtime installed, not an integrity proof: package
    revisions are re-checked by the caller and `lake build` still runs afterwards."""
    st = read_profile(proj)
    return bool(st) and st.get("lock_sha256") == LOCK_INFO.get("sha256") and \
        (st.get("profile") == "full" or (minimal and st.get("profile") == "minimal"))


def write_profile(proj, minimal):
    prev = read_profile(proj) or {}
    full = (not minimal) or (prev.get("profile") == "full" and prev.get("lock_sha256") == LOCK_INFO.get("sha256"))
    (Path(proj) / ".lake" / PROFILE_STAMP).write_text(json.dumps(
        {"profile": "full" if full else "minimal", "lock_sha256": LOCK_INFO.get("sha256"),
         "foundation": LOCK_INFO.get("foundation"), "kit": KIT_VERSION,
         "utc": time.strftime("%FT%TZ", time.gmtime())}, indent=1))


def cmd_status(args):
    home = runtime_home(args.home)
    found, tried = discover_lean(home)
    out = {"runtime": RT_ID, "lock": LOCK_INFO, "home": str(home), "python": sys.version.split()[0],
           "platform": {"system": platform.system(), "machine": platform.machine(), "libc": platform.libc_ver()},
           "lean": found, "lean_rejected": [t for t in tried if not t["ok"]],
           "bundles": [str(d) for d in bundle_dirs(args)]}
    if args.project:
        proj = Path(args.project).resolve()
        out["packages"] = package_state(proj)
        stamp = proj / ".lake" / NCACHE_STAMP
        out["n_cache_stamp"] = json.loads(stamp.read_text()) if stamp.exists() else None
        out["profile_stamp"] = read_profile(proj)
        if found:
            out["n_cache_key_expected"] = ncache_key(found)[0]
    print(json.dumps(out, indent=1))
    return 0 if found else 3


def cmd_provision(args):
    home = runtime_home(args.home)
    t0 = time.time()
    rep = {"runtime": RT_ID, "lock": LOCK_INFO, "home": str(home), "network_allowed": bool(args.network), "steps": {}}
    lean = install_lean(args, home)
    rep["steps"]["lean"] = lean
    if args.project:
        proj = Path(args.project).resolve()
        rep["steps"]["project"] = check_project(proj)
        if not args.reinstall and profile_satisfies(proj, args.minimal) and \
                all(v == "ok" for v in package_state(proj).values()):
            rep["steps"]["deps"] = {"action": "kept: dependency resources already installed under this lock "
                                              f"({read_profile(proj)['profile']}); pinned package revisions re-checked"}
        else:
            rep["steps"]["deps"] = install_deps(args, proj, lean, home)
        if args.fresh:
            b = proj / ".lake" / "build"
            if b.exists():
                shutil.rmtree(b)
            (proj / ".lake" / NCACHE_STAMP).unlink(missing_ok=True)
            rep["steps"]["n_cache"] = {"action": "fresh: N build removed; full recompilation (kernel re-checks N)"}
        else:
            rep["steps"]["n_cache"] = restore_n_cache(args, proj, lean)
        b = lake_build(proj, lean)
        rep["steps"]["lake_build"] = b
        restored = "restored" in str(rep["steps"]["n_cache"].get("action", "")) or "kept" in str(rep["steps"]["n_cache"].get("action", ""))
        rep["verification_kind"] = ("fresh: N compiled and kernel-checked in this run (Mathlib and dependencies from cache)"
                                    if b["built"] and (args.fresh or not restored) else
                                    "cached: N oleans restored/kept and accepted by Lake's trace check; "
                                    "N's proofs were NOT re-checked by the kernel in this run, and N's compiled `cascade` executable "
                                    "came from the n-build artifact (bytes pinned by RUNTIME_LOCK.json) — use --fresh or "
                                    "`verify --replay` for fresh checking"
                                    if not b["built"] else f"mixed: {b['built']} jobs compiled, {b['replayed']} replayed")
        if b["exit"] != 0:
            rep["status"] = "failed"
            print(json.dumps(rep, indent=1))
            return 2
        key, kobj = ncache_key(lean)
        (proj / ".lake" / NCACHE_STAMP).write_text(json.dumps({"key": key, "key_inputs": kobj,
                                                              "from": "lake build", "utc": time.strftime("%FT%TZ", time.gmtime())}, indent=1))
        write_profile(proj, args.minimal)
    rep["secs"] = round(time.time() - t0, 1)
    rep["status"] = "ok"
    print(json.dumps(rep, indent=1))
    return 0


def cmd_verify(args):
    home = runtime_home(args.home)
    found, tried = discover_lean(home)
    rep = {"runtime": RT_ID, "lock": LOCK_INFO, "lean": found, "ok": bool(found)}
    if args.project and found:
        proj = Path(args.project).resolve()
        rep["project"] = check_project(proj)
        rep["packages"] = package_state(proj)
        rep["ok"] &= all(v == "ok" for v in rep["packages"].values())
        stamp = proj / ".lake" / NCACHE_STAMP
        cur = json.loads(stamp.read_text()).get("key") if stamp.exists() else None
        rep["n_cache_stamp_ok"] = cur == ncache_key(found)[0]
        rep["ok"] &= rep["n_cache_stamp_ok"]
        r = run(["lake", "build", "--no-build"], cwd=proj, env=lean_env(found), timeout=3600)
        rep["lake_no_build"] = {"exit": r["exit"], "secs": r["secs"], "tail": (r["stdout"] + r["stderr"])[-400:]}
        rep["ok"] &= r["exit"] == 0
        if args.export_check:
            rep["kernel_export_check"] = export_check(found, proj, args.export_check)
            rep["ok"] &= rep["kernel_export_check"]["ok"]
        if args.replay:
            rep["kernel_replay"] = kernel_replay(found, proj, args.replay.split(","), args.replay_batch)
            if args.replay_advisory:          # 1.1.3: recorded, never the verdict (Owner ruling on #220, option a)
                rep["kernel_replay"]["advisory"] = True
            else:
                rep["ok"] &= rep["kernel_replay"]["exit"] == 0
    print(json.dumps(rep, indent=1))
    return 0 if rep["ok"] else 1


def glob_escape(s):
    import glob
    return glob.escape(s)


ROOT_GROUPS = [["BookI", "BookII", "Cascade.Public", "Cascade.Technical", "Cascade.Cases", "Audit", "Main"], ["Docs"]]


def closure_modules(proj, lean):
    """Modules imported by N's default targets (two groups: `Main` and `Docs` both define `main`)."""
    mods = set()
    for roots in ROOT_GROUPS:
        r = run(["lake", "env", "lean", "--run", KIT / "runtime" / "Closure.lean"] + roots, cwd=proj, env=lean_env(lean), timeout=1800)
        if r["exit"] != 0:
            raise RuntimeError(f"closure computation failed: {r['stderr'][-400:]}")
        mods |= {x.strip() for x in r["stdout"].splitlines() if x.strip()}
    return sorted(mods)


def lean_path(proj):
    ps = [str(proj / ".lake" / "build" / "lib" / "lean")]
    ps += [str(proj / ".lake" / "packages" / p["name"] / ".lake" / "build" / "lib" / "lean") for p in LOCK["packages"]]
    return os.pathsep.join(ps)


def cmd_pack(args):
    """Produce bundles from a provisioned project (used to make the returned artifacts)."""
    home = runtime_home(args.home)
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    found, _ = discover_lean(home)
    if not found:
        raise Unavailable("pack needs the verified toolchain")
    proj = Path(args.project).resolve()
    check_project(proj)
    arts = {}
    split = args.split_mb * 1024 * 1024

    def finish(kind, path, extra=None):
        t0 = time.time()
        sha, n = sha256_file(path), path.stat().st_size
        parts = []
        if n > split:
            with open(path, "rb") as f:
                i = 0
                while True:
                    b = f.read(split)
                    if not b:
                        break
                    pp = path.with_name(f"{path.name}.part-{i:02d}")
                    pp.write_bytes(b)
                    parts.append(pp.name)
                    i += 1
            path.unlink()
        arts[kind] = {"file": path.name, "sha256": sha, "bytes": n, **({"parts": parts} if parts else {}), **(extra or {}),
                      "pack_secs_split": round(time.time() - t0, 1)}
        log(f"{kind}: {path.name} {n/1e6:.1f} MB{f' in {len(parts)} parts' if parts else ''}")

    kinds = args.kinds.split(",")
    if "lean" in kinds:
        src = Path(args.lean_archive)
        if sha256_file(src) != LOCK["lean"]["official_sha256"]:
            raise Refused("--lean-archive is not the official release file")
        dst = out / LOCK["lean"]["official_file"]
        shutil.copyfile(src, dst)
        finish("lean", dst, {"format": "tar.zst (official, byte-identical)"})
    if "deps-src" in kinds:
        t0 = time.time()
        dst = out / "deps-src.tar.gz"
        with tarfile.open(dst, "w:gz", compresslevel=6) as t:
            for p in LOCK["packages"]:
                base = proj / ".lake" / "packages" / p["name"]
                t.add(base, arcname=f"packages/{p['name']}",
                      filter=lambda ti: None if ti.name.split("/")[2:3] == [".lake"] else _owner0(ti))
        finish("deps-src", dst, {"format": "tar.gz", "contents": "pinned package checkouts incl. .git, without .lake build dirs",
                                 "pack_secs": round(time.time() - t0, 1)})
    if "mathlib-cache" in kinds:
        t0 = time.time()
        cdir = Path(args.cache_dir) if args.cache_dir else mathlib_cache_dir(home)
        files = sorted(cdir.glob("*.ltar"))
        dst = out / "mathlib-cache.tar"
        with tarfile.open(dst, "w") as t:
            for f in files:
                t.add(f, arcname=f.name, filter=_owner0)
        finish("mathlib-cache", dst, {"format": "tar of Mathlib .ltar files (already zstd-compressed)", "ltar_files": len(files),
                                      "pack_secs": round(time.time() - t0, 1)})
    if "deps-native" in kinds or "closure" in kinds:
        pk = proj / ".lake" / "packages"
    if "deps-native" in kinds:
        t0 = time.time()
        dst = out / "deps-native.tar.gz"
        n = 0
        with tarfile.open(dst, "w:gz", compresslevel=6) as t:
            for p in LOCK["packages"]:
                ir = pk / p["name"] / ".lake" / "build" / "ir"
                for f in sorted(ir.rglob("*.c.o.export*")) if ir.exists() else []:
                    t.add(f, arcname=f"packages/{p['name']}/.lake/build/ir/{f.relative_to(ir).as_posix()}", filter=_owner0)
                    n += 1
        finish("deps-native", dst, {"format": "tar.gz", "files": n, "contents": "compiled C objects (*.c.o.export + hash/trace) "
                                    "of dependency modules linked into N's `cascade` executable; keyed by the lock (Lean commit/target, pins)",
                                    "pack_secs": round(time.time() - t0, 1)})
    if "closure" in kinds:
        t0 = time.time()
        mods = closure_modules(proj, found)
        dst = out / "closure.tar.gz"
        n, nb = 0, 0
        with tarfile.open(dst, "w:gz", compresslevel=6) as t:
            for m in mods:
                rel = m.replace(".", "/")
                for p in LOCK["packages"]:
                    b = pk / p["name"] / ".lake" / "build"
                    fs = sorted((b / "lib" / "lean").glob(glob_escape(rel) + ".*")) + sorted((b / "ir").glob(glob_escape(rel) + ".*"))
                    fs = [f for f in fs if f.name.split(".")[0] == rel.rsplit("/", 1)[-1]]
                    for f in fs:
                        t.add(f, arcname=f"packages/{p['name']}/.lake/build/{f.relative_to(b).as_posix()}", filter=_owner0)
                        n += 1
                        nb += f.stat().st_size
                    if fs:
                        break
        finish("closure", dst, {"format": "tar.gz", "files": n, "uncompressed_bytes": nb, "modules_in_closure": len(mods),
                                "contents": "build artifacts (lib/lean + ir) of exactly the dependency modules in N's import closure; "
                                "importing anything outside it needs mathlib-cache, network, or compilation",
                                "pack_secs": round(time.time() - t0, 1)})
    if "n-build" in kinds:
        t0 = time.time()
        key, kobj = ncache_key(found)
        dst = out / f"n-build-{key[:16]}.tar.gz"
        with tarfile.open(dst, "w:gz", compresslevel=6) as t:
            t.add(proj / ".lake" / "build", arcname="build", filter=_owner0)
        finish("n-build", dst, {"format": "tar.gz of NATIVE/LEAN/.lake/build", "key": key, "key_inputs": kobj,
                                "pack_secs": round(time.time() - t0, 1)})
    idx = out / "BUNDLE.json"
    old = json.loads(idx.read_text())["artifacts"] if idx.exists() else {}
    old.update(arts)
    idx.write_text(json.dumps({"runtime": RT_ID, "runtime_lock_sha256": sha256_file(KIT / "RUNTIME_LOCK.json"),
                               "artifacts": old}, indent=1))
    print(json.dumps({"out": str(out), "artifacts": arts}, indent=1))
    return 0


def cmd_smoke(args):
    """Execution checks against a provisioned N: native CLI, kernel theorem, negative control, new import."""
    home = runtime_home(args.home)
    found, _ = discover_lean(home)
    if not found:
        raise Unavailable(f"no verified Lean {LOCK['lean']['version']}; run `provision` first")
    proj = Path(args.project).resolve()
    fx = KIT / "tests" / "fixtures"
    env = lean_env(found)
    rows = []

    def go(name, cmd, expect_ok, must_contain=None):
        r = run(cmd, cwd=proj, env=env, timeout=1800)
        out = r["stdout"] + r["stderr"]
        ok = (r["exit"] == 0) == expect_ok and (must_contain is None or must_contain in out)
        rows.append({"check": name, "cmd": r["cmd"], "exit": r["exit"], "secs": r["secs"], "expect": "pass" if expect_ok else "fail",
                     "ok": ok, "evidence": out[-500:]})

    go("native CLI (cascade) on a Book I polar/which document", [proj / ".lake/build/bin/cascade", fx / "book1_small.json"], True, '"answer"')
    go("relational kernel theorem via askWith_sound_relational", ["lake", "env", "lean", fx / "RelationalKernel.lean"], True,
       "'labK_semantic' depends on axioms: [propext, Classical.choice, Quot.sound]")
    go("negative control: false claimed verdict must fail elaboration", ["lake", "env", "lean", fx / "RelationalKernelNeg.lean"], False)
    if not args.skip_new_import:
        go("Mathlib import outside N's closure (Gamma) together with N", ["lake", "env", "lean", fx / "NewImport.lean"], True,
           "'gamma_one_via_runtime' depends on axioms")
    ok = all(r["ok"] for r in rows)
    print(json.dumps({"runtime": RT_ID, "lean": found["version"], "project": str(proj), "ok": ok, "checks": rows}, indent=1))
    return 0 if ok else 1


def cmd_pin(args):
    """Write the artifact digests of a bundle you trust into RUNTIME_LOCK.json (makes a new kit identity)."""
    b = json.loads((Path(args.bundle_dir) / "BUNDLE.json").read_text())
    target = Path(LOCK_INFO["path"])
    lock = json.loads(target.read_text())
    lock["artifacts"] = {k: {x: v[x] for x in ("file", "sha256", "bytes", "key") if x in v}
                         for k, v in b["artifacts"].items() if k != "lean"}
    target.write_text(json.dumps(lock, indent=1))
    print(json.dumps({"pinned": sorted(lock["artifacts"]), "lock": str(target), "lock_sha256": sha256_file(target),
                      "note": "a changed lock is a new identity: register its digest in VERSIONS.json"}, indent=1))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(prog="cascade-runtime",
                                 description=f"{RT_ID}: exact Lean/Mathlib runtime for a selected Cascade foundation")
    ap.add_argument("--foundation", help="registered foundation id (default: the repository's adopted foundation)")
    ap.add_argument("--lock", help="explicit runtime lock file (overrides --foundation)")
    ap.add_argument("--home", help="runtime home (default $CASCADE_RUNTIME_HOME or $XDG_DATA_HOME/cascade-runtime)")
    ap.add_argument("--bundle", action="append", help="directory holding BUNDLE.json and artifacts (repeatable)")
    ap.add_argument("--network", action="store_true", help="allow official network sources as a fallback")
    ap.add_argument("--retries", type=int, default=2)
    sp = ap.add_subparsers(dest="cmd", required=True)
    s = sp.add_parser("status"); s.add_argument("--project"); s.set_defaults(f=cmd_status)
    s = sp.add_parser("provision", help="discover → verify → install from bundle (→ network only if allowed) → lake build")
    s.add_argument("--project", help="NATIVE/LEAN of an exact extraction of the lock's source"); s.add_argument("--reinstall", action="store_true")
    s.add_argument("--fresh", action="store_true", help="ignore N build caches: recompile and kernel-check N")
    s.add_argument("--minimal", action="store_true", help="restore only N's import closure (smaller; no new Mathlib imports offline)")
    s.set_defaults(f=cmd_provision)
    s = sp.add_parser("verify"); s.add_argument("--project"); s.add_argument("--replay", help="comma-separated modules for leanchecker kernel replay"); s.add_argument("--replay-batch", type=int, default=0, help="modules per leanchecker process (0: all in one); a batch killed by a signal is replayed module by module"); s.add_argument("--replay-advisory", action="store_true", help="record the leanchecker replay without letting it decide the verdict"); s.add_argument("--export-check", metavar="DIR", help="Lean's kernel over the whole export (lake check --from-export); export written to DIR")
    s.set_defaults(f=cmd_verify)
    s = sp.add_parser("smoke", help="native CLI, kernel theorem, negative control, out-of-closure import")
    s.add_argument("--project", required=True); s.add_argument("--skip-new-import", action="store_true"); s.set_defaults(f=cmd_smoke)
    s = sp.add_parser("pin", help="pin a trusted bundle's artifact digests into the selected lock (a new identity)")
    s.add_argument("bundle_dir"); s.set_defaults(f=cmd_pin)
    s = sp.add_parser("pack"); s.add_argument("--project", required=True); s.add_argument("--out", required=True)
    s.add_argument("--kinds", default="lean,deps-src,mathlib-cache,deps-native,closure,n-build"); s.add_argument("--lean-archive")
    s.add_argument("--cache-dir"); s.add_argument("--split-mb", type=int, default=380); s.set_defaults(f=cmd_pack)
    a = ap.parse_args(argv)
    try:
        select_lock(a.lock, a.foundation)
        return a.f(a)
    except Refused as e:
        print(json.dumps({"status": "refused", "why": str(e)}, indent=1)); return 1
    except Unavailable as e:
        print(json.dumps({"status": "unavailable", "why": str(e)}, indent=1)); return 3
    except Exception as e:  # execution failure, never a mathematical result
        print(json.dumps({"status": "execution_failed", "why": f"{type(e).__name__}: {e}"}, indent=1)); return 2


if __name__ == "__main__":
    sys.exit(main())
