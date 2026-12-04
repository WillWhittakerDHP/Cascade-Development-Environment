#!/usr/bin/env python3
"""Build the hosted lessons into a static directory.

    python3 Lessons/build.py --out DIR [--originals DIR] [--commit SHA] [--no-originals]

Each lesson directory holds a lesson.json naming its shell, styles, engine (models, UI) and content (stations,
questions, case readings). Case-bank originals are not in this repository: the deploy reads them from a private
directory on the server (--originals) and checks each against the hash recorded in the lesson's cases.json.
--no-originals builds without them (for checks only; the case boxes then say the text is not in this build).
"""
import argparse, hashlib, html, json, pathlib, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent


def die(msg):
    sys.exit(f"build: {msg}")


def cases_js(lesson_dir, spec, originals_dir, need):
    cases = json.loads((lesson_dir / spec["public"]).read_text(encoding="utf-8"))
    originals = {}
    if originals_dir is not None:
        p = originals_dir / spec["originals"]
        if not p.is_file():
            die(f"{p} missing (case-bank originals are kept on the server, not in Git)")
        originals = json.loads(p.read_text(encoding="utf-8"))
    out = {}
    for cid, c in cases.items():
        o = originals.get(cid)
        if o is None:
            if need:
                die(f"no original for {cid} in {spec['originals']}")
            o = "(The case text is not included in this build.)"
        elif hashlib.sha256(o.encode("utf-8")).hexdigest() != c["sha"]:
            die(f"original for {cid} does not match its recorded sha256")
        # key order as in the original artifact: id, family, slot, batch, original, sha, reading
        row = {}
        for k, v in c.items():
            if k == "sha":
                row["original"] = o
            row[k] = v
        out[cid] = row
    return "(function(){var C=" + json.dumps(out, ensure_ascii=False) + \
        ";for(var k in C)window.App.cases[k]=C[k];})();\n\n"


def stamp(page, lesson, commit):
    t = lesson["teaches"]
    label = f"Books I–II · teaches {t['label']}" + (f" · build {commit[:7]}" if commit else "")
    old = "<small>Books I–II · Version N</small>"
    if old not in page:
        die("version label not found in the shell")
    page = page.replace(old, f"<small>{html.escape(label)}</small>", 1)
    meta = (f'<meta name="cascade-teaches" content="{html.escape(t["foundation"])}">'
            f'<meta name="lesson-build" content="{html.escape(commit or "")}">')
    return page.replace("<title>", meta + "<title>", 1)


def build_lesson(lesson_dir, originals_dir, need, commit, raw=False):
    lesson = json.loads((lesson_dir / "lesson.json").read_text(encoding="utf-8"))
    rd = lambda rel: (lesson_dir / rel).read_text(encoding="utf-8")
    parts = []
    for rel in lesson["engine"]:
        parts.append(f"/* {pathlib.Path(rel).name} */\n" + rd(rel))
    parts.append("/* cases.js */\n" + cases_js(lesson_dir, lesson["cases"], originals_dir, need))
    for rel in lesson["content"]:
        parts.append(f"/* {pathlib.Path(rel).name} */\n" + rd(rel))
    scripts = "".join(parts)
    page = rd(lesson["shell"]).replace("{{STYLES}}", rd(lesson["styles"]), 1).replace("{{SCRIPTS}}", scripts, 1)
    return lesson, (page if raw else stamp(page, lesson, commit))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True, type=pathlib.Path)
    ap.add_argument("--originals", type=pathlib.Path)
    ap.add_argument("--no-originals", action="store_true")
    ap.add_argument("--commit", default="")
    ap.add_argument("--raw", action="store_true", help="no version stamp (reproduces the source artifact)")
    a = ap.parse_args()
    if a.originals is None and not a.no_originals:
        die("--originals DIR is required (or --no-originals for a check build)")
    commit = a.commit
    if not commit:
        try:
            commit = subprocess.run(["git", "-C", str(HERE), "rev-parse", "HEAD"], capture_output=True,
                                    text=True, check=True).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            commit = ""
    a.out.mkdir(parents=True, exist_ok=True)
    built = []
    for lj in sorted(HERE.glob("*/lesson.json")):
        lesson, page = build_lesson(lj.parent, a.originals, not a.no_originals, commit, a.raw)
        dest = a.out / lesson["path"].strip("/")
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "index.html").write_text(page, encoding="utf-8")
        built.append({"id": lesson["id"], "path": lesson["path"], "teaches": lesson["teaches"]["foundation"],
                      "sha256": hashlib.sha256(page.encode("utf-8")).hexdigest()})
    (a.out / "version.json").write_text(json.dumps({"build": commit, "lessons": built}, indent=1) + "\n")
    for b in built:
        print(f"built {b['id']} at {b['path']} (teaches {b['teaches']}, {b['sha256'][:12]})")


if __name__ == "__main__":
    main()
