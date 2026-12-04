#!/usr/bin/env python3
"""The checked build: fail when a lesson says something about Cascade that is no longer true.

    python3 Lessons/check.py [--declarations FILE | --server-root DIR | --no-declarations] [--json]

For every lesson it builds the page (without case originals), runs it headless, and checks, station by station:
  1. declarations  every Lean name the lesson cites (Cascade.…) is in the active release's declaration directory
                   (the server's index for the ordinary build; --server-root defaults to /srv/cascade);
  2. sections      every § reference (kicker, "Where in the book", inline) names a section of the active release's
                   books. A cited title fails if it matched its heading in the version the lesson teaches and no
                   longer matches; a title that never matched (a description such as "last bullet") is a note;
  3. the run       every station opens, and every option, toggle, checkbox and select in it runs, with no script
                   error (Node + jsdom, Lessons/check/extract.js).
Exit status 1 when anything fails. Style is not checked.
"""
import argparse, json, os, pathlib, re, subprocess, sys, tempfile, zipfile

HERE = pathlib.Path(__file__).resolve().parent
NODE_MODULES = None   # --node-modules: where jsdom is installed, when not in Lessons/check/node_modules
REPO = pathlib.Path(os.environ.get("CASCADE_LESSONS_REPO") or HERE.parent)   # VERSIONS.json, sources/, scripts/
sys.path.insert(0, str(REPO / "scripts"))
import cascade_versions as CV  # noqa: E402

REF = re.compile(r"(?:Book\s+(I{1,2})\s+)?§\s*(\d+(?:\.\d+)*)(?:\s*[–-]\s*(?:§\s*)?(\d+(?:\.\d+)*))?\s*(.*)")
NUM = re.compile(r"(?:Book\s+I{1,2}\s+)?§\s*\d+(?:\.\d+)*(?:\s*[–-]\s*(?:§\s*)?\d+(?:\.\d+)*)?")
RUNIN = re.compile(r"^\*\*(.+?)[.:]?\*\*")
HEAD = re.compile(r"^#{2,4}\s+(\d+(?:\.\d+)*)\.?\s+(.+?)\s*$")


def norm(t):
    t = t.replace("’", "'").replace("“", '"').replace("”", '"').lower()
    return re.sub(r"[^a-z0-9]+", " ", t).strip()


def books_of(source_id, versions):
    """{'Book I': {'9.3': 'Title', ...}, 'Book II': {...}} and the books' sha256 prefixes, from the registered archive."""
    import hashlib
    f = versions["foundations"][source_id]
    out, shas = {}, {}
    with zipfile.ZipFile(REPO / f["archive"]) as z:
        for book, member in (("Book I", "NATIVE/BOOK/BookI.md"), ("Book II", "NATIVE/BOOK/BookII.md")):
            raw = z.read(member)
            shas[book] = hashlib.sha256(raw).hexdigest()
            heads, cur = {}, None   # number -> [heading title, then subsection titles and bold run-in heads within it]
            for line in raw.decode("utf-8").splitlines():
                m = HEAD.match(line)
                if m:
                    cur = m.group(1)
                    heads.setdefault(cur, [m.group(2)])
                    parts = cur.split(".")
                    for k in range(1, len(parts)):          # a subsection's title also belongs to its ancestors
                        heads.setdefault(".".join(parts[:k]), ["(untitled)"]).append(m.group(2))
                    continue
                r = RUNIN.match(line)
                if r and cur:
                    parts = cur.split(".")
                    for k in range(1, len(parts) + 1):
                        heads.setdefault(".".join(parts[:k]), ["(untitled)"]).append(r.group(1))
            out[book] = heads
    return out, shas


def declaration_names(args, versions):
    if args.no_declarations:
        return None, "not checked (--no-declarations)"
    if args.declarations:
        p = pathlib.Path(args.declarations)
    else:
        name = CV.ordinary_build(None, versions)["name"]
        ident = json.loads((pathlib.Path(args.server_root) / "shared/foundations" / name / "identity.json").read_text())
        p = pathlib.Path(args.server_root) / "shared/directory" / ident["build_id"] / "declarations.jsonl"
    if not p.is_file():
        sys.exit(f"check: no declaration index at {p} (use --declarations FILE, or --no-declarations)")
    names = set()
    with open(p, encoding="utf-8") as f:
        for line in f:
            names.add(json.loads(line)["name"])
    return names, str(p)


def resolve(ref, default_book, active, taught):
    """Check one § reference. Returns (failures, notes)."""
    m = REF.match(ref)
    if not m:
        return [f"cannot read the reference “{ref}”"], []
    book = f"Book {m.group(1)}" if m.group(1) else default_book
    nums = [m.group(2)] + ([m.group(3)] if m.group(3) else [])
    title = m.group(4).strip().rstrip("…").strip()
    if book is None:      # opening and closing stations: the book must be unambiguous
        hits = [b for b in active if all(n in active[b] for n in nums)]
        if len(hits) != 1:
            return [f"“{ref}”: the station belongs to no book and the reference doesn't say which"
                    + (f" (found in {', '.join(hits)})" if hits else " (in neither book)")], []
        book = hits[0]
    fails, notes = [], []
    for n in nums:
        if n not in active[book]:
            was = taught.get(book, {}).get(n)
            fails.append(f"“{ref}”: {book} has no §{n} in the active release" + (f" (it was “{was[0]}”)" if was else ""))
    if fails or not title or len(nums) > 1:
        return fails, notes
    have, had = active[book][nums[0]], taught.get(book, {}).get(nums[0])

    def ok(titles):          # every ;-separated part names the heading, a subsection or a run-in head inside it
        if titles is None:
            return False
        return all(any(norm(p) and (norm(p) in norm(t) or norm(t) in norm(p)) for t in titles if t != "(untitled)")
                   for p in title.split(";"))
    if ok(have):
        return [], []
    if ok(had):
        return [f"“{ref}”: {book} §{nums[0]} no longer contains it (now “{have[0]}”; was “{had[0]}”)"], []
    return [], [f"“{ref}”: {book} §{nums[0]} is “{have[0]}”; the cited words are not a heading in it"]


def check_lesson(lesson_dir, built_html, decls, active, taught, active_shas):
    lesson = json.loads((lesson_dir / "lesson.json").read_text(encoding="utf-8"))
    env = dict(os.environ, **({"NODE_PATH": NODE_MODULES} if NODE_MODULES else {}))
    r = subprocess.run(["node", str(HERE / "check/extract.js"), str(built_html)], capture_output=True, text=True,
                       timeout=900, env=env)
    if r.returncode != 0 or not r.stdout.strip():
        return {"lesson": lesson["id"], "fatal": "headless run failed: " + (r.stderr or r.stdout)[-800:]}
    ex = json.loads(r.stdout)
    if ex.get("fatal"):
        return {"lesson": lesson["id"], "fatal": ex["fatal"] + "; " + "; ".join(ex.get("errors", [])[:3])}
    stations, cited = [], set()
    for s in ex["stations"]:
        fails, notes = [], []
        for e in s["errors"]:
            fails.append(f"script error while running the station: {e}")
        for n in s["names"]:
            cited.add(n)
            if decls is not None and n not in decls:
                fails.append(f"{n} is not a declaration of the active release")
        # kicker and inline mentions: numbers only; "Where in the book" items: number and title
        refs = [m.group(0) for m in NUM.finditer(s["kicker"])] + s["inline"]
        for item in s["sources"]:
            m = re.search(r"(?:Book\s+I{1,2}\s+)?§", item)
            if m:
                refs.append(item[m.start():])
        seen = set()
        for ref in refs:
            if ref in seen:
                continue
            seen.add(ref)
            f, nt = resolve(ref, s["book"], active, taught)
            fails += f
            notes += nt
        if fails or notes:
            stations.append({"n": s["n"], "id": s["id"], "title": s["title"], "failures": fails, "notes": notes})
    teaches = lesson["teaches"]
    changed = [b for b, prefix in teaches.get("books", {}).items() if not active_shas[b].startswith(prefix)]
    return {"lesson": lesson["id"], "teaches": teaches["foundation"], "stations_run": len(ex["stations"]),
            "interactions": ex["clicks"], "cited_declarations": sorted(cited),
            "books_changed_since_written": changed, "stations": stations,
            "failed": sum(1 for s in stations if s["failures"])}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--declarations", help="a declarations.jsonl to check against")
    g.add_argument("--server-root", default="/srv/cascade", help="resolve the active build's index here")
    g.add_argument("--no-declarations", action="store_true")
    ap.add_argument("--built", help="check this built site directory instead of building one")
    ap.add_argument("--node-modules", help="directory holding jsdom (default: Lessons/check/node_modules)")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    global NODE_MODULES
    NODE_MODULES = a.node_modules
    versions = CV.load(REPO)
    rel = CV.release(None, versions)
    active, active_shas = books_of(rel["source"], versions)
    decls, decl_src = declaration_names(a, versions)
    with tempfile.TemporaryDirectory() as tmp:
        site = pathlib.Path(a.built) if a.built else pathlib.Path(tmp)
        if not a.built:
            subprocess.run([sys.executable, "-I", str(HERE / "build.py"), "--out", str(site), "--no-originals"],
                           check=True, capture_output=True)
        results = []
        for lj in sorted(HERE.glob("*/lesson.json")):
            lesson = json.loads(lj.read_text(encoding="utf-8"))
            taught, _ = books_of(lesson["teaches"]["foundation"], versions)
            results.append(check_lesson(lj.parent, site / lesson["path"].strip("/") / "index.html", decls, active,
                                        taught, active_shas))
    report = {"active_release": rel["version"], "source": rel["source"], "declarations": decl_src, "lessons": results}
    failed = any(r.get("fatal") or r.get("failed") for r in results)
    if a.json:
        print(json.dumps(report, indent=1, ensure_ascii=False))
    else:
        print(f"Checked against Cascade {rel['version']} (source {rel['source']}); declarations: {decl_src}")
        for r in results:
            if r.get("fatal"):
                print(f"\n{r['lesson']}: FAILED TO RUN: {r['fatal']}")
                continue
            print(f"\n{r['lesson']} (teaches {r['teaches']}): {r['stations_run']} stations run, "
                  f"{r['interactions']} interactions; cites {', '.join(r['cited_declarations']) or 'no declarations'}")
            if r["books_changed_since_written"]:
                print(f"  note: {' and '.join(r['books_changed_since_written'])} changed since the version this lesson teaches")
            for s in r["stations"]:
                for f in s["failures"]:
                    print(f"  FAIL  station {s['n']} “{s['title']}” ({s['id']}): {f}")
            for s in r["stations"]:
                for nt in s["notes"]:
                    print(f"  note  station {s['n']} ({s['id']}): {nt}")
            print(f"  {'FAILED' if r['failed'] else 'passed'}: {r['failed']} station(s) with failures")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
