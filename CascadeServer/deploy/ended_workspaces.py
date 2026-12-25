#!/usr/bin/env python3
"""One time only: the workspaces of finished commissions.

    ended_workspaces.py survey [--to DIR]                      as root
    ended_workspaces.py remove [--and COMMISSION] [--apply]    as root

survey: every Lean file in their Git stores, their checkouts, the bundles of commits held for them and the stores of workspaces
handed on, whose bytes the server's copy of GitHub never held, and in which a declaration bears a name no Lean file there
bears. Each is copied to DIR with INDEX.json: its workspaces, its paths and those names. Nothing else is written, and
nothing is deleted.

remove: the checkouts, Git stores, records and held commits of every workspace whose commission is stopped or closed, live
or retired, and of retired ones of COMMISSION (this one, at its end); the end-to-end tests' old stores; and the marks of
commits that ended commissions published. A workspace of an open commission stays, and so does one made without any.
Without --apply it says what would go.
"""
import argparse
import calendar
import collections
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
import time

ENV = os.environ
ENV["GIT_NO_LAZY_FETCH"] = "1"
ROOT = pathlib.Path(ENV.get("CASCADE_ROOT", "/srv/cascade"))
STATE = pathlib.Path(ENV.get("CASCADE_GW_STATE", ROOT / "state/gateway"))
REGISTRY = pathlib.Path(ENV.get("CASCADE_COMMISSIONS_ROOT", "/srv/cascade-commissions")) / "repo/commissions"
MOUNTS = ROOT / "mounts"
WORK, STORES, HELD = ROOT / "workspaces", STATE / "git", STATE / "held-commits"
MIRROR = ROOT / "shared/mirror/repo.git"
HERE = WORK / "cascade-research/repo/scratch/unpublished"          # a workspace of CE-40, which reads them
LIMIT = 2 << 20
FAILED = []
DECL = re.compile(rb"^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)[ \t]+)*"
                  rb"(?:theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom)[ \t]+([^\s:({\[]+)", re.M)


def git(store, *args, **kw):
    r = subprocess.run(["git", "-c", "safe.directory=*", "-C", str(store), *args], capture_output=True, **kw)
    if r.returncode:
        FAILED.append(f"{store}: git {args[0]}: {r.stderr.decode(errors='replace')[:200].strip()}")
    return r.stdout


def blobs(store):
    """The id and size of every file version in a Git store, whatever refers to it."""
    out = git(store, "cat-file", "--batch-all-objects", "--batch-check=%(objecttype) %(objectname) %(objectsize)")
    return {n: int(s) for t, n, s in (x.split() for x in out.decode().splitlines()) if t == "blob"}


def contents(store, ids):
    with tempfile.TemporaryFile() as asked:
        asked.write("".join(i + "\n" for i in ids).encode()); asked.seek(0)
        with subprocess.Popen(["git", "-c", "safe.directory=*", "-C", str(store), "cat-file", "--batch"],
                              stdin=asked, stdout=subprocess.PIPE) as p:
            while head := p.stdout.readline():
                f = head.split()
                if f[1] == b"missing":
                    continue
                data = p.stdout.read(int(f[2])); p.stdout.read(1)
                yield f[0].decode(), data


def names(data):
    return {n.rsplit(b".", 1)[-1].decode("utf-8", "replace") for n in DECL.findall(data)}


def lean_paths(store):
    """Where a Git store's Lean files lie, by id: every commit it holds, whether a branch reaches it or not."""
    out = collections.defaultdict(set)
    objects = git(store, "cat-file", "--batch-all-objects", "--batch-check=%(objecttype) %(objectname)").decode().splitlines()
    for tree in {data[5:45].decode() for _, data in contents(store, [x.split()[1] for x in objects if x.startswith("commit ")])}:
        for row in git(store, "ls-tree", "-rz", tree).split(b"\0"):
            if row.endswith(b".lean"):
                meta, path = row.split(b"\t", 1)
                out[meta.split()[2].decode()].add(path.decode("utf-8", "replace"))
    return out


def state(commission):
    try:
        m = re.search(r"^state: *(\S+)", (REGISTRY / commission / "COMMISSION.md").read_text(), re.M)
    except OSError:
        return None
    return m and m[1]


def survey(to):
    published = blobs(MIRROR)
    known = set()
    for _, data in contents(MIRROR, [i for i, n in published.items() if n <= LIMIT]):
        known |= names(data)
    if FAILED or not known:
        raise SystemExit(f"the copy of GitHub cannot be read: {FAILED[:3]}")
    print(f"GitHub's copy: {len(published)} file versions, {len(known)} names")
    metas = {}
    for f in (STATE / "workspaces").glob("*.json"):
        try:
            metas[f.stem] = json.loads(f.read_text())
        except (OSError, ValueError):
            metas[f.stem] = {}
    open_, kinds, sizes = set(), collections.Counter(), []
    for ws, m in metas.items():
        s = state(m["commission"]) if m.get("commission") else None
        live = not m.get("retired_at")
        kinds[f"{'live' if live else 'retired'}, commission {s or 'none'}"] += 1
        if live and s == "open":
            open_.add(ws); print(f"open: {ws} of {m['commission']}")
    found = {}

    def take(i, data, ws, path):
        new = sorted(names(data) - known)
        if new:
            row = found.setdefault(i, {"workspaces": set(), "paths": set(), "new": new, "bytes": len(data)})
            row["workspaces"].add(ws); row["paths"].add(path)
            row["data"] = data

    def store(s, ws):
        mine = {i: p for i, p in lean_paths(s).items() if i not in published}
        for i, data in contents(s, sorted(mine)):
            if len(data) > LIMIT:
                sizes.append([ws, sorted(mine[i])[0], len(data)]); continue
            for p in mine[i]:
                take(i, data, ws, p)

    stores = [(s, s.name[:-4]) for s in sorted(STORES.glob("*.git")) if s.name[:-4] not in open_]
    stores += [(s, s.parent.parent.name) for s in sorted(STATE.glob("handed-on/*/*/repo.git"))]          # of a workspace handed on
    for s, ws in stores:
        store(s, ws)
    trees = [d for d in sorted([*WORK.glob("*"), *WORK.glob(".retired/*")]) if (d / "repo").is_dir() and not (d.parent == WORK and d.name in open_)]
    for d in trees:
        for at, dirs, files in os.walk(d / "repo"):
            dirs[:] = [x for x in dirs if x not in (".lake", ".git")]
            for f in files:
                p = pathlib.Path(at) / f
                if f.endswith(".lean") and p.is_file() and not p.is_symlink():
                    if p.stat().st_size > LIMIT:
                        sizes.append([d.name, str(p.relative_to(d / "repo")), p.stat().st_size]); continue
                    data = p.read_bytes()
                    i = hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()
                    if i not in published:
                        take(i, data, d.name, str(p.relative_to(d / "repo")))
    bundles, unread = sorted(HELD.glob("*/*.bundle")), []
    for b in bundles:
        with tempfile.TemporaryDirectory() as t:
            subprocess.run(["git", "init", "-q", "--bare", t], check=True)
            pathlib.Path(t, "objects/info/alternates").write_text(f"{MIRROR}/objects\n{STORES / (b.parent.name + '.git')}/objects\n")
            if subprocess.run(["git", "-C", t, "-c", "safe.directory=*", "fetch", "-q", str(b), "+refs/*:refs/*"], capture_output=True).returncode:
                unread.append(str(b.relative_to(HELD))); continue
            pathlib.Path(t, "objects/info/alternates").unlink()                  # now its own objects alone
            own = {i: s for i, s in blobs(t).items() if i not in published and s <= LIMIT}
            for i, data in contents(t, sorted(own)):
                take(i, data, b.parent.name, "in a bundle")
    shutil.rmtree(to, ignore_errors=True); to.mkdir(parents=True)
    for i, r in found.items():
        (to / f"{i}.lean").write_bytes(r.pop("data"))
    index = {i: {**r, "workspaces": sorted(r["workspaces"]), "paths": sorted(r["paths"])[:20]} for i, r in sorted(found.items())}
    (to / "INDEX.json").write_text(json.dumps({"files": index, "too large": sizes, "bundles not read": unread, "not read": FAILED}, indent=1) + "\n")
    like = to.parent.parent.stat()
    for p in (to.parent, to, *to.iterdir()):
        os.chown(p, like.st_uid, like.st_gid); p.chmod(0o770 if p.is_dir() else 0o660)
    print(json.dumps({"workspaces": kinds, "stores": len(stores), "checkouts": len(trees), "bundles": len(bundles), "not read": len(unread) + len(FAILED), "for example": (unread + FAILED)[:5],
                      "files": len(found), "names": len({n for r in found.values() for n in r["new"]}), "too large": len(sizes)}, indent=1))


def loads(p):
    try:
        return json.loads(p.read_text())
    except (OSError, ValueError):
        return {}


def when(text):
    """`2026-12-20T10:11:12.5+00:00` and `20261220T101112Z` as seconds."""
    d = re.sub(r"\D", "", str(text or ""))[:14]
    return calendar.timegm(time.strptime(d, "%Y%m%d%H%M%S")) if len(d) == 14 else 0


def remove(also, apply):
    metas = {f.stem: loads(f) for f in sorted((STATE / "workspaces").glob("*.json"))}
    past = {a.parent: loads(a) for a in sorted(STATE.glob("handed-on/*/*/workspace.json"))}

    def ended(m):
        c = m.get("commission")
        return bool(c) and (state(c) in ("stopped", "closed") or c == also and bool(m.get("retired_at")))
    go, stay, units = [], collections.Counter(), []
    for ws, m in metas.items():
        if ws != m.get("ws", ws) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", ws):
            raise SystemExit(f"{ws}: its record names another workspace")
        if not ended(m):
            stay[f"{'retired' if m.get('retired_at') else 'live'}, commission {m.get('commission') or 'none'}"] += 1; continue
        if not m.get("retired_at"):
            units.append(ws); go += [WORK / ws, MOUNTS / ws, MOUNTS / f"{ws}.json"]
        go += [STORES / f"{ws}.git", HELD / ws, STATE / "workspaces" / f"{ws}.json"]
    go += [a for a, m in past.items() if ended(m)]
    of = [(ws, when(m.get("retired_at")), m) for ws, m in metas.items() if m.get("retired_at")]
    of += [(a.parent.name, when(m.get("retired_at")), m) for a, m in past.items()]
    of += [(a.parent.parent.name, when(m.get("retired_at")), {"test": True}) for a in STATE.glob("test-history/*/*/workspace.json") for m in (loads(a),)]
    for d in sorted((WORK / ".retired").glob("*")):
        name, _, stamp = d.name.removesuffix(".json").rpartition("-")
        whose = [m for ws, t, m in of if ws == name and abs(t - when(stamp)) < 300]
        if name.startswith("e2e-") or whose and all(m.get("test") or ended(m) for m in whose):
            go.append(d)
        else:
            stay["retired checkout of " + ("another commission or none" if whose else "no known workspace")] += 1
            print(f"stays: {d.name}")
    go += sorted((STATE / "test-history").glob("*"))
    go += [f for f in sorted((STATE / "published").glob("*.json")) if ended({**loads(f), "retired_at": "x"})]
    go = [p for p in go if p.exists() or p.is_symlink()]
    busy = [ws for ws in units if any(j.get("workspace") == ws for j in loads(STATE / "jobs-active.json").get("jobs", []))]
    print(json.dumps({"apply": apply, "live ones": len(units), "at work": busy, "places": dict(collections.Counter(str(p.parent) for p in go).most_common(12)),
                      "stay": stay}, indent=1))
    if busy:
        raise SystemExit("nothing was removed: a workspace is at work")
    if not apply:
        return
    for ws in units:
        for m in (MOUNTS / ws / "foundation", MOUNTS / ws / "packages"):
            if os.path.ismount(m):
                subprocess.run(["umount", str(m)], check=True)
        user = loads(MOUNTS / f"{ws}.json").get("user") or f"cascade-w-{ws}"
        subprocess.run(["usermod", "--lock", "--expiredate", "1", user], capture_output=True)       # as when one is retired
    mounted = [x.split()[1] for x in pathlib.Path("/proc/mounts").read_text().splitlines()]
    for p in go:
        if any(x == str(p) or x.startswith(f"{p}/") for x in mounted):
            raise SystemExit(f"{p} still has a mount in it; stopped there")
        shutil.rmtree(p) if p.is_dir() and not p.is_symlink() else p.unlink()
    print(f"removed: {len(go)}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("what", choices=("survey", "remove"))
    ap.add_argument("--to", type=pathlib.Path, default=HERE)
    ap.add_argument("--and", dest="also")
    ap.add_argument("--apply", action="store_true")
    a = ap.parse_args()
    survey(a.to) if a.what == "survey" else remove(a.also, a.apply)
