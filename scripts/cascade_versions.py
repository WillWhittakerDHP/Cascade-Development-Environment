#!/usr/bin/env python3
"""Resolve Cascade releases and computational builds from VERSIONS.json — the one place that does.

    python3 -I scripts/cascade_versions.py                  # the active release, its source and ordinary build
    python3 -I scripts/cascade_versions.py --release 1.0.0  # a named release
    python3 -I scripts/cascade_versions.py --build NAME     # a named build (explicit historical/alternative work)
    python3 -I scripts/cascade_versions.py --check          # registry rules, and every live-doc pointer (exit 1 on a breach)
    python3 -I scripts/cascade_versions.py --pointers       # every place the active release is stated: registry and docs
    python3 -I scripts/cascade_versions.py --sync-docs      # rewrite the live-doc pointers from the registry

Code never states a release: it resolves this module. Prose that states the live release does it inside a marked
pointer, which --check holds to the registry and --sync-docs rewrites:

    <!-- pointer:active_release -->1.0.1<!-- /pointer -->     <!-- pointer:ordinary_build -->1.0.1+lean4.36.0<!-- /pointer -->

Every file in LIVE_DOCS must carry at least one active_release pointer, so a live doc that states the release only in
plain text fails CI. Historical text (receipts, notes, handoff history, commission records) names releases as
identities and is never rewritten.

Release statuses (RELEASE_STATUSES): candidate, prerelease, adopted, superseded (with superseded_by). While a move
between releases is open, `cascade.transition` records it: {from, to, opened, deployer, commission, open: [what is
still on `from`]}; it selects nothing and is deleted when `open` is empty. `deployer` names the one session or
connection that deploys while the move is open (#191); `commission` is the one engineering commission (CE-nn) its
sweep writes go under (#190).

Importable: active_release(), release(v), build(name), ordinary_build(v), check(), source_pin(source_id),
transition(), doc_pointers(), sync_docs().
"""
import argparse, json, re, sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]


# Live docs: prose that states the release in use today. Add a file here when it starts saying which release is live.
LIVE_DOCS = ["README.md", "GUIDANCE/ENVIRONMENT.md", "CascadeServer/README.md"]
POINTER = re.compile(r"<!-- pointer:(active_release|ordinary_build) -->(.*?)<!-- /pointer -->")


class VersionError(Exception):
    pass


def load(repo=REPO):
    return json.loads((Path(repo) / "VERSIONS.json").read_text())


def source_pin(source_id, v=None):
    """The exact archive pin for a historical source identity (N, N-r2, …); never renamed."""
    v = v or load()
    f = (v.get("foundations") or {}).get(source_id)
    if f is None:
        raise VersionError(f"no source pin for {source_id} (VERSIONS.json foundations)")
    return {"id": source_id, **{k: f[k] for k in ("archive", "archive_sha256", "native_manifest_sha256", "native_files")},
            **({"source_commit": f["source_commit"]} if f.get("source_commit") else {}),
            "build_key": f["runtime"]["build_key"], "receipt": f.get("receipt")}


def active_release(v=None):
    v = v or load()
    return v["cascade"]["active_release"]


def release(version=None, v=None):
    v = v or load()
    version = version or active_release(v)
    rel = v["cascade"]["releases"].get(version)
    if rel is None:
        raise VersionError(f"unknown Cascade release {version}")
    return {"version": version, **rel, "source_pin": source_pin(rel["source"], v)}


def build(name, v=None):
    v = v or load()
    b = v["cascade"]["builds"].get(name)
    if b is None:
        raise VersionError(f"unknown build {name}")
    return {"name": name, **b, "toolchain_pin": v["toolchains"][b["toolchain"]],
            "source_pin": source_pin(v["cascade"]["releases"][b["release"]]["source"], v)}


def ordinary_build(version=None, v=None):
    """The build the release names as `ordinary_build` (notes T-1): an explicit choice, the Owner's.

    A build's `status` says only what happened when it was built (verified, candidate, incompatible); it never
    selects. The named build must be listed under the release and be `verified`; anything else is an error,
    never a fallback to another build."""
    v = v or load()
    rel = release(version, v)
    name = rel.get("ordinary_build")
    if not name:
        raise VersionError(f"release {rel['version']} names no ordinary_build (VERSIONS.json)")
    if name not in rel["builds"]:
        raise VersionError(f"release {rel['version']}: ordinary_build {name} is not listed in its builds")
    status = v["cascade"]["builds"][name]["status"]
    if status != "verified":
        raise VersionError(f"release {rel['version']}: ordinary_build {name} has status {status}, not verified")
    return build(name, v)


RELEASE_STATUSES = {
    "candidate": "registered for building and evidence; never used for ordinary work",
    "prerelease": "a published candidate (e.g. 1.0.1-rc.2); never used for ordinary work",
    "adopted": "the Owner adopted it; exactly one adopted release is active, unless a transition away from another is open",
    "superseded": "was adopted; a later adopted release replaced it (superseded_by). Its builds stay for explicit "
                  "historical work and its ordinary_build stays named",
}


def transition(v=None):
    """The open move between releases, if any: {from, to, opened, open: [items still on `from`]}. Recorded only
    while a move is open; deleted when its open list is empty. It never selects a release: active_release does."""
    v = v or load()
    return v["cascade"].get("transition")


BUILD_STATUSES = {
    "candidate": "registered; not yet built, or built and not yet reviewed (never selected)",
    "verified": "built and verified on the server (identity.json status verified-build)",
    "incompatible": "built and failed (identity.json status incompatible); kept as evidence, never selected",
}
SERVER_STATUS = {"verified": "verified-build", "incompatible": "incompatible"}
TOOLCHAIN_PIN = ("elan", "lean_commit", "release_tarball_sha256", "bundles")


def reconcile(server, v=None):
    """Registry against the server's builds (notes T-2). `server` maps build name -> identity.json status (or None
    when the build isn't on this host). Returns (contradictions, notices): a contradiction is registry verified vs
    server incompatible (or the reverse); a notice is a candidate the server has already judged, or a registered
    build missing on this host."""
    v = v or load()
    bad, notes = [], []
    for name, b in v["cascade"]["builds"].items():
        st, srv = b.get("status"), server.get(name)
        if srv is None:
            notes.append(f"{name}: registered ({st}) but not built on this host")
        elif st == "candidate":
            notes.append(f"{name}: registry candidate; this server says {srv}: record it in VERSIONS.json")
        elif SERVER_STATUS.get(st) != srv:
            bad.append(f"{name}: registry says {st}, this server says {srv}")
    return bad, notes


def check(v=None):
    """Registry rules for every release; returns a list of breaches (empty = consistent)."""
    v = v or load()
    c, bad = v["cascade"], []
    rels = c.get("releases", {})
    active = c.get("active_release")
    if active not in rels:
        bad.append(f"active_release {active} is not a registered release")
    elif rels[active].get("status") != "adopted":
        bad.append(f"active_release {active} has status {rels[active].get('status')}, not adopted")
    t = c.get("transition")
    if t is not None:
        need = {"from", "to", "opened", "deployer", "commission", "open"}
        if not isinstance(t, dict) or set(t) - need - {"note"} or not need <= set(t):
            bad.append("transition: exactly from, to, opened, deployer, commission, open (a list) and an optional note")
        else:
            if t["from"] not in rels:
                bad.append(f"transition from {t['from']}: not a registered release")
            if t["to"] != active:
                bad.append(f"transition to {t['to']}: a transition moves to the active release ({active})")
            if not isinstance(t["deployer"], str) or not t["deployer"].strip():
                bad.append("transition.deployer: the one session or connection that deploys while the move is open")
            if not isinstance(t["commission"], str) or not re.fullmatch(r"CE-\d{2,3}", t["commission"]):
                bad.append("transition.commission: the engineering commission (CE-nn) for the move's sweep writes")
            if not isinstance(t["open"], list) or not t["open"] or not all(isinstance(x, str) and x for x in t["open"]):
                bad.append("transition.open: a non-empty list of what is still on the old release (delete the "
                           "transition when nothing is left)")
    for name, b in c.get("builds", {}).items():
        if b.get("status") not in BUILD_STATUSES:
            bad.append(f"build {name}: unknown status {b.get('status')} (one of {', '.join(BUILD_STATUSES)})")
    for tc, pin in v.get("toolchains", {}).items():
        missing = [k for k in TOOLCHAIN_PIN if not pin.get(k)]
        if missing:
            bad.append(f"toolchain {tc}: pin lacks {', '.join(missing)} (notes T-5)")
    for ver, rel in rels.items():
        st = rel.get("status")
        if st not in RELEASE_STATUSES:
            bad.append(f"release {ver}: unknown status {st} (one of {', '.join(RELEASE_STATUSES)})")
        if st == "superseded":
            by = rel.get("superseded_by")
            if by not in rels:
                bad.append(f"release {ver} is superseded but superseded_by ({by}) is not a registered release")
            elif rels[by].get("status") not in ("adopted", "superseded") or by == ver:
                bad.append(f"release {ver} is superseded by {by}, which is {rels[by].get('status')}, not adopted")
            if ver == active:
                bad.append(f"release {ver} is superseded but still the active release")
        elif rel.get("superseded_by"):
            bad.append(f"release {ver} names superseded_by but its status is {st}")
        if st == "adopted" and ver != active and not (t and isinstance(t, dict) and t.get("from") == ver):
            bad.append(f"release {ver} is adopted but not active: mark it superseded (superseded_by: {active}) or "
                       f"record the open transition from it")
    for ver, rel in rels.items():
        for name in rel.get("builds", []):
            b = c["builds"].get(name)
            if b is None:
                bad.append(f"release {ver} lists unknown build {name}")
            elif b.get("release") != ver:
                bad.append(f"build {name} belongs to release {b.get('release')}, listed under {ver}")
            elif b.get("toolchain") not in v.get("toolchains", {}):
                bad.append(f"build {name} names unregistered toolchain {b.get('toolchain')}")
        if rel.get("status") in ("adopted", "superseded") or ver == c.get("active_release"):
            try:
                ordinary_build(ver, v)
            except VersionError as e:
                bad.append(str(e))
        elif rel.get("ordinary_build"):
            bad.append(f"release {ver} is {rel.get('status')}, not adopted or superseded, but names an ordinary_build")
    return bad


def pointer_values(v=None):
    v = v or load()
    a = active_release(v)
    return {"active_release": a, "ordinary_build": ordinary_build(a, v)["name"]}


def doc_pointers(repo=REPO):
    """Every marked pointer in the live docs: (file, line, kind, stated value)."""
    out = []
    for rel in LIVE_DOCS:
        f = Path(repo) / rel
        if not f.exists():
            out.append((rel, 0, "missing-file", None)); continue
        for n, line in enumerate(f.read_text().splitlines(), 1):
            out.extend((rel, n, m[1], m[2]) for m in POINTER.finditer(line))
    return out


def check_docs(repo=REPO, v=None):
    want, bad = pointer_values(v or load(repo)), []
    ptrs = doc_pointers(repo)
    for rel in LIVE_DOCS:
        if not any(p[0] == rel and p[2] == "active_release" for p in ptrs):
            bad.append(f"{rel}: live doc without an active_release pointer (state the release as "
                       f"<!-- pointer:active_release -->{want['active_release']}<!-- /pointer -->)")
    for rel, n, kind, val in ptrs:
        if kind == "missing-file":
            bad.append(f"{rel}: listed in LIVE_DOCS but missing")
        elif val != want[kind]:
            bad.append(f"{rel}:{n}: {kind} pointer says {val}, the registry says {want[kind]} (run --sync-docs)")
    return bad


def sync_docs(repo=REPO, v=None):
    want, changed = pointer_values(v or load(repo)), []
    for rel in LIVE_DOCS:
        f = Path(repo) / rel
        if not f.exists():
            continue
        s = f.read_text()
        t = POINTER.sub(lambda m: f"<!-- pointer:{m[1]} -->{want[m[1]]}<!-- /pointer -->", s)
        if t != s:
            f.write_text(t); changed.append(rel)
    return changed


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--release"); ap.add_argument("--build"); ap.add_argument("--repo", default=REPO)
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--pointers", action="store_true"); ap.add_argument("--sync-docs", action="store_true")
    ap.add_argument("--reconcile", metavar="STORE", help="compare build statuses with a server's foundation store")
    a = ap.parse_args()
    v = load(a.repo)
    if a.reconcile:
        server = {}
        for name in v["cascade"]["builds"]:
            ident = Path(a.reconcile) / name / "identity.json"
            server[name] = json.loads(ident.read_text()).get("status") if ident.exists() else None
        bad, notes = reconcile(server, v)
        print(json.dumps({"ok": not bad, "contradictions": bad, "notices": notes}, indent=1)); return 1 if bad else 0
    if a.pointers:
        c = v["cascade"]
        print(json.dumps({"registry": {"active_release": c["active_release"], "transition": c.get("transition"),
                                       "releases": {k: {"status": r.get("status"), "ordinary_build": r.get("ordinary_build"),
                                                        **({"superseded_by": r["superseded_by"]} if r.get("superseded_by") else {})}
                                                    for k, r in c["releases"].items()}},
                          "resolves_to": pointer_values(v),
                          "live_docs": [{"file": f, "line": n, "pointer": k, "states": s} for f, n, k, s in doc_pointers(a.repo)],
                          "breaches": check(v) + check_docs(a.repo, v)}, indent=1)); return 0
    if a.sync_docs:
        print(json.dumps({"rewritten": sync_docs(a.repo, v), "breaches": check_docs(a.repo, v)}, indent=1)); return 0
    if a.check:
        bad = check(v) + check_docs(a.repo, v)
        print(json.dumps({"ok": not bad, "breaches": bad}, indent=1)); return 1 if bad else 0
    try:
        if a.build:
            out = build(a.build, v)
        else:
            rel = release(a.release, v)
            out = {"active_release": active_release(v), "release": rel, "ordinary_build": ordinary_build(rel["version"], v)["name"]}
    except VersionError as e:
        print(json.dumps({"ok": False, "error": str(e)})); return 1
    print(json.dumps(out, indent=1)); return 0


if __name__ == "__main__":
    sys.exit(main())
