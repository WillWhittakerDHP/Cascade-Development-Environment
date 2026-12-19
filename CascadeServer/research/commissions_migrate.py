#!/usr/bin/env python3
"""Move the Commissions records out of the card repository into a store of their own, and back (CE-37).

    commissions_migrate.py export  --research-root ROOT --commissions-root CROOT [--force]
    commissions_migrate.py verify  --research-root ROOT --commissions-root CROOT
    commissions_migrate.py reverse --research-root ROOT --commissions-root CROOT

ROOT is the research service's root (ROOT/repo is the card repository, ROOT/transcripts the transcripts); CROOT the
new store's (CROOT/repo, CROOT/transcripts). The service must not be mutating commissions while `export` or `reverse`
runs: pause it first (POST /commission/pause, principal "cutover:<who>"). Card writes may go on.

export   Copies research/commissions/ byte for byte into CROOT/repo/commissions/, copies the transcripts, and writes
         legacy/: ARCHIVE.json (the card HEAD it was taken at, and a digest of every file copied), commissions.json
         (the card commit that filed each brief and return, and every version of each handoff with its blob),
         events/<ID>.json (every commissioned write the card repository logged, with its original commit id, so a
         COVERS marker that names one still resolves). One commit. Nothing in the card repository is changed.
verify   Compares the two stores file by file and commission by commission, and prints one JSON account: equal,
         only before, only after (written since the export), different. Exit 1 on any difference that is not a
         write made since the export.
reverse  After intervening commission writes in the new store: replays each commit made there since the export onto the
         card repository (research/commissions/), once, with its original author, date and trailers plus a
         Cascade-Research-Alias trailer naming the store's commit, so markers that name it still resolve. A second run
         replays nothing. Writes the replay map to CROOT/repo/legacy/REVERSED.json (committed).

No private data leaves the server: this reads and writes only the two roots it is given.
"""
import argparse, datetime as dt, hashlib, importlib.util, json, os, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = "research/commissions"
DST = "commissions"


def run(repo, *args, check=True, input=None, env=None):
    e = {"PATH": "/usr/bin:/bin", "HOME": str(repo), "LC_ALL": "C.UTF-8", "GIT_TERMINAL_PROMPT": "0", **(env or {})}
    p = subprocess.run(["git", "-C", str(repo), "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false", *args],
                       env=e, input=input, capture_output=True, text=True, timeout=600)
    if check and p.returncode:
        raise SystemExit(f"git {args[0]} failed in {repo}: {(p.stderr or p.stdout).strip()[-400:]}")
    return p


def service(research_root):
    """The research service module, configured for the card store at research_root (for its own log reader)."""
    os.environ.update(CASCADE_RESEARCH_ROOT=str(research_root), CASCADE_RESEARCH_SOCKET=str(research_root / "unused.sock"),
                      CASCADE_RESEARCH_REMOTE="")
    os.environ.pop("CASCADE_COMMISSIONS_ROOT", None)
    spec = importlib.util.spec_from_file_location("svc_migrate", HERE / "cascade_research_service.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def tree_files(root):
    """{relative path: sha256} of every file under root (not .git)."""
    out = {}
    for p in sorted(Path(root).rglob("*")):
        if p.is_file() and ".git" not in p.relative_to(root).parts:
            out[str(p.relative_to(root))] = sha256(p.read_bytes())
    return out


def card_files(card, head):
    """{path relative to research/commissions: sha256} as the card repository holds them at `head`."""
    names = run(card, "ls-tree", "-r", "--name-only", head, "--", SRC).stdout.splitlines()
    out = {}
    for n in names:
        raw = subprocess.run(["git", "-C", str(card), "show", f"{head}:{n}"], capture_output=True, check=True).stdout
        out[n[len(SRC) + 1:]] = sha256(raw)
    return out


def export(a):
    root, croot = Path(a.research_root), Path(a.commissions_root)
    card = root / "repo"
    store = croot / "repo"
    if (store / "legacy" / "ARCHIVE.json").exists() and not a.force:
        raise SystemExit("already exported (legacy/ARCHIVE.json exists); verify it, or use --force to redo an "
                         "export that nothing has been written to since")
    m = service(root)
    h0 = run(card, "rev-parse", "HEAD").stdout.strip()
    cids = sorted(p.parent.name for p in (card / SRC).glob("*/commission.yaml"))
    store.mkdir(parents=True, exist_ok=True)
    if not (store / ".git").exists():
        run(store, "init", "-q", "-b", "main")
        run(store, "config", "user.name", "CascadeCommissions"); run(store, "config", "user.email", "cascade-research@localhost")
    elif run(store, "status", "--porcelain").stdout.strip() or run(store, "rev-list", "--count", "HEAD", check=False).stdout.strip() not in ("", "0", "1"):
        if not a.force:
            raise SystemExit("the store has writes beyond its empty start: refusing to overwrite")
    # 1. the files, exactly as the card repository holds them at h0 (not the working tree: a half-written file is not a record)
    dest = store / DST
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    before = card_files(card, h0)
    for rel in before:
        raw = subprocess.run(["git", "-C", str(card), "show", f"{h0}:{SRC}/{rel}"], capture_output=True, check=True).stdout
        (dest / rel).parent.mkdir(parents=True, exist_ok=True)
        (dest / rel).write_bytes(raw)
    # 2. history the files alone do not carry
    legacy = store / "legacy"
    if legacy.exists():
        shutil.rmtree(legacy)
    (legacy / "events").mkdir(parents=True)
    meta = {}
    for cid in cids:
        base = f"{SRC}/{cid}"
        added = run(card, "log", h0, "--diff-filter=A", "--format=%H", "--", f"{base}/COMMISSION.md").stdout.split()
        entry = {"brief_commit": added[-1] if added else None, "handoff_versions": [], "returns": {}}
        for c in run(card, "log", h0, "--format=%H", "--", f"{base}/HANDOFF.md").stdout.split():
            blob = run(card, "rev-parse", f"{c}:{base}/HANDOFF.md", check=False).stdout.strip()
            if blob:
                entry["handoff_versions"].append({"commit": c, "blob": blob})
        for f in sorted((dest / cid / "returns").glob("*.md")):
            rel = f"{base}/returns/{f.name}"
            last = run(card, "log", "-1", h0, "--format=%H", "--", rel).stdout.strip()
            first = run(card, "log", h0, "--diff-filter=A", "--format=%aI|%an", "--", rel).stdout.strip().splitlines()
            when, by = (first[-1].split("|", 1) + [None])[:2] if first else (None, None)
            entry["returns"][f.stem] = {"commit": last or None, "filed_at": when,
                                        "filed_by": (by or "").replace(" via CascadeResearch", "") or None}
        meta[cid] = entry
        ev = m._trailer_events(m.git, cid, h0, None)
        (legacy / "events" / f"{cid}.json").write_text(json.dumps(ev, indent=1) + "\n")
    (legacy / "commissions.json").write_text(json.dumps(meta, indent=1, sort_keys=True) + "\n")
    # 3. transcripts live outside the repository; copy them whole
    tsrc, tdst = root / "transcripts", croot / "transcripts"
    if tsrc.is_dir():
        tdst.mkdir(exist_ok=True)
        for p in sorted(tsrc.rglob("*")):
            if p.is_file():
                (tdst / p.relative_to(tsrc)).parent.mkdir(parents=True, exist_ok=True)
                if not (tdst / p.relative_to(tsrc)).exists():
                    shutil.copy2(p, tdst / p.relative_to(tsrc))
    manifest = {k: v for k, v in sorted(before.items())}
    (legacy / "ARCHIVE.json").write_text(json.dumps({
        "schema": "cascade.commissions.archive/1", "card_head": h0, "card_branch": run(card, "rev-parse", "--abbrev-ref", "HEAD").stdout.strip(),
        "exported_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "commissions": len(cids),
        "files": len(manifest), "manifest_sha256": sha256(json.dumps(manifest, sort_keys=True).encode()),
        "note": "Every commission record, copied from the card repository at card_head. Commit ids in legacy/events and "
                "in earlier COVERS markers are that repository's: keep it (read-only) to read what they name."},
        indent=1) + "\n")
    run(store, "add", "-A")
    run(store, "commit", "-q", "-m", f"Import of {len(cids)} commissions from the card repository at {h0[:12]}\n\n"
        f"Cascade-Research-Op: commissions_import\nCascade-Research-Principal: cutover")
    print(json.dumps({"exported": len(cids), "files": len(manifest), "card_head": h0,
                      "store_head": run(store, "rev-parse", "HEAD").stdout.strip()}))


def verify(a):
    root, croot = Path(a.research_root), Path(a.commissions_root)
    card, store = root / "repo", croot / "repo"
    arch = json.loads((store / "legacy" / "ARCHIVE.json").read_text())
    before = card_files(card, arch["card_head"])
    after = dict(tree_files(store / DST))
    after.pop(".gitkeep", None); before.pop(".gitkeep", None)
    only_before = sorted(set(before) - set(after))
    changed_or_new = sorted(k for k in after if before.get(k) != after[k])
    differ = [k for k in changed_or_new if k in before]
    only_after = [k for k in changed_or_new if k not in before]
    # a file that differs is a write since the export if the store committed it after the import commit
    imp = run(store, "log", "--format=%H", "--grep=^Cascade-Research-Op: commissions_import$", "-E").stdout.split()
    written_since = set()
    if imp:
        written_since = {n[len(DST) + 1:] for n in run(store, "diff", "--name-only", f"{imp[0]}..HEAD", "--", DST).stdout.splitlines()}
    unexplained = [k for k in differ if k not in written_since]
    per = {}
    for cid in sorted({k.split("/", 1)[0] for k in before if "/" in k}):
        b = [k for k in before if k.startswith(cid + "/")]
        per[cid] = {"files_before": len(b), "files_equal": sum(1 for k in b if after.get(k) == before[k])}
    out = {"card_head": arch["card_head"], "files_before": len(before), "files_after": len(after),
           "equal": sum(1 for k in before if after.get(k) == before[k]),
           "only_before": only_before, "only_after_since_export": sorted(only_after), "different": differ,
           "different_without_a_later_write": unexplained,
           "manifest_sha256_matches": sha256(json.dumps(dict(sorted(before.items())), sort_keys=True).encode()) == arch["manifest_sha256"],
           "commissions": len(per), "per_commission_unequal": {k: v for k, v in per.items() if v["files_before"] != v["files_equal"]}}
    out["ok"] = not only_before and not unexplained and out["manifest_sha256_matches"]
    print(json.dumps(out, indent=1))
    return 0 if out["ok"] else 1


def reverse(a):
    root, croot = Path(a.research_root), Path(a.commissions_root)
    card, store = root / "repo", croot / "repo"
    mapf = store / "legacy" / "REVERSED.json"
    done = json.loads(mapf.read_text()) if mapf.exists() else {}
    imp = run(store, "log", "--format=%H", "--grep=^Cascade-Research-Op: commissions_import$", "-E").stdout.split()
    if not imp:
        raise SystemExit("no import commit in the store: nothing to reverse")
    commits = run(store, "rev-list", "--reverse", f"{imp[0]}..HEAD").stdout.split()
    replayed, skipped = [], []
    for c in commits:
        if c in done:
            skipped.append(c); continue
        if run(store, "show", "-s", "--format=%B", c).stdout.find("Cascade-Research-Op: commissions_reversed") >= 0:
            continue
        files = run(store, "diff-tree", "--no-commit-id", "--name-only", "-r", "--no-renames", c).stdout.split()
        if not any(f.startswith(DST + "/") for f in files):
            done[c] = None; continue                      # the store's own bookkeeping (legacy/), nothing to replay
        patch = run(store, "diff-tree", "-p", "--binary", "--no-renames", c, "--", DST).stdout
        pr = subprocess.run(["git", "-C", str(card), "apply", "--directory=research/", "--whitespace=nowarn", "-"],
                            input=patch.encode(), capture_output=True)
        if pr.returncode:
            raise SystemExit(f"cannot replay {c[:12]} onto the card repository: {pr.stderr.decode()[-300:]}")
        info = run(store, "show", "-s", "--format=%an%x1f%ae%x1f%aI%x1f%B", c).stdout.rstrip("\n").split("\x1f", 3)
        msg = info[3].rstrip() + f"\nCascade-Research-Alias: {c}\n"
        run(card, "add", "-A", SRC)
        run(card, "-c", f"user.name={info[0]}", "-c", f"user.email={info[1]}", "commit", "-q", "--date", info[2], "-m", msg,
            env={"GIT_COMMITTER_DATE": info[2]})
        done[c] = run(card, "rev-parse", "HEAD").stdout.strip()
        replayed.append(c)
    tdst, tsrc = root / "transcripts", croot / "transcripts"
    copied = 0
    if tsrc.is_dir():
        tdst.mkdir(exist_ok=True)
        for p in sorted(tsrc.rglob("*")):
            if p.is_file() and not (tdst / p.relative_to(tsrc)).exists():
                (tdst / p.relative_to(tsrc)).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(p, tdst / p.relative_to(tsrc)); copied += 1
    mapf.write_text(json.dumps(done, indent=1, sort_keys=True) + "\n")
    run(store, "add", "-A")
    if run(store, "diff", "--cached", "--quiet", check=False).returncode:
        run(store, "commit", "-q", "-m", "Reversal replay map\n\nCascade-Research-Op: commissions_reversed\nCascade-Research-Principal: cutover")
    print(json.dumps({"replayed": len(replayed), "already_replayed": len(skipped), "transcripts_copied": copied,
                      "card_head": run(card, "rev-parse", "HEAD").stdout.strip()}))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=("export", "verify", "reverse"))
    ap.add_argument("--research-root", required=True)
    ap.add_argument("--commissions-root", required=True)
    ap.add_argument("--force", action="store_true")
    a = ap.parse_args()
    return {"export": export, "verify": verify, "reverse": reverse}[a.cmd](a) or 0


if __name__ == "__main__":
    sys.exit(main())
