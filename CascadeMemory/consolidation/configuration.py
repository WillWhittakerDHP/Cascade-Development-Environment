#!/usr/bin/env python3
"""Two checks on the consolidation tools' own configuration, so that no setting can be read as architecture after
the thing it names has gone.

  paths        Every location the tools are configured to read exists in the tree: `integrity.json`'s
               `maintained_dirs`, `historical_dirs`, `labels`, `labels_tool`, `foundation_plan` and
               `negative_controls`; `settings.json`'s `tree_root` and `compiled` roots; and every repository path
               written into a tool's own defaults.  A tree that was deleted, renamed or never created cannot sit in a
               live configuration where the next engineer meets it, infers it was intended and keeps it working.
  exceptions   Every `historical_dirs` entry exists and still holds at least one file.  That list exempts its files
               from the registered-label check, so while it names material that is gone the exemption outlives what
               it covered and silences the check for nothing.

Both are enforced: a finding fails the check.  A third, `excludes`, is reported only -- `settings.json`'s `exclude`
names components to skip under the tree root, and one that matches nothing skips nothing, so it is stale rather
than wrong.

The checks need no Lean, no build and no network: they read the configuration and the tree.  Run
`python3 -I -B CascadeMemory/consolidation/configuration.py` from the repository root; `--json` prints the findings,
`--self-test` plants a stale path and an emptied exception in a scratch copy and verifies that each is refused.
"""
from __future__ import annotations

import ast
import json
import pathlib
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOLS = ("integrity.py", "tree.py", "consolidate.py", "migrate.py", "index.py", "views.py")
ENFORCED = ("paths", "exceptions")


def _load(path: pathlib.Path) -> dict:
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError):
        return {}


def configured_paths(repo: pathlib.Path) -> list[tuple[str, str]]:
    """Every repository path the configuration names, as (where it is written, the path)."""
    found: list[tuple[str, str]] = []
    integrity = _load(repo / "CascadeMemory/consolidation/integrity.json")
    for key in ("labels", "labels_tool", "foundation_plan", "negative_controls"):
        if isinstance(integrity.get(key), str):
            found.append((f"integrity.json:{key}", integrity[key]))
    for key in ("maintained_dirs", "historical_dirs"):
        for value in integrity.get(key) or []:
            if isinstance(value, str):
                found.append((f"integrity.json:{key}", value))

    settings = _load(repo / "CascadeMemory/consolidation/settings.json")
    if isinstance(settings.get("tree_root"), str):
        found.append(("settings.json:tree_root", settings["tree_root"]))
    for value in (settings.get("compiled") or {}):
        if isinstance(value, str):
            found.append(("settings.json:compiled", value))

    found += tool_defaults(repo)
    return found


def tool_defaults(repo: pathlib.Path) -> list[tuple[str, str]]:
    """Repository paths written into the tools' own default settings.

    Only dictionary literals bound to a configuration name are read, so prose, examples and messages elsewhere in a
    tool are not mistaken for configuration.  A default is what the tool uses when no settings file answers, which is
    exactly when a stale one goes unnoticed.
    """
    names = {"DEFAULTS", "cfg", "COMPILED_DEFAULT", "SETTINGS"}
    found: list[tuple[str, str]] = []
    for tool in TOOLS:
        path = repo / "CascadeMemory/consolidation" / tool
        if not path.exists():
            continue
        try:
            tree = ast.parse(path.read_text())
        except SyntaxError:
            continue
        for node in ast.walk(tree):
            if not isinstance(node, ast.Assign):
                continue
            if not any(isinstance(t, ast.Name) and t.id in names for t in node.targets):
                continue
            for text in ast.walk(node.value):
                if isinstance(text, ast.Constant) and isinstance(text.value, str):
                    if text.value.startswith("CascadeMemory/"):
                        found.append((f"{tool}:{node.lineno}", text.value))
    return found


def check_paths(repo: pathlib.Path) -> list[str]:
    return [f"{where} names {what}, which is not in the tree"
            for where, what in configured_paths(repo) if not (repo / what).exists()]


def check_exceptions(repo: pathlib.Path) -> list[str]:
    """`historical_dirs` entries whose material is gone: the exemption has outlived what it covered."""
    out = []
    for entry in _load(repo / "CascadeMemory/consolidation/integrity.json").get("historical_dirs") or []:
        if not isinstance(entry, str):
            continue
        directory = repo / entry
        if not directory.exists():
            out.append(f"historical_dirs names {entry}, which is not in the tree: remove the entry")
        elif not any(p.is_file() for p in directory.rglob("*")):
            out.append(f"historical_dirs names {entry}, which holds no file: the exemption has expired, remove it")
    return out


def check_excludes(repo: pathlib.Path) -> list[str]:
    settings = _load(repo / "CascadeMemory/consolidation/settings.json")
    root = repo / (settings.get("tree_root") or "CascadeMemory")
    return [f"settings.json:exclude names {name}, which is nowhere under the tree root: it skips nothing"
            for name in settings.get("exclude") or []
            if isinstance(name, str) and not (root / name).exists()]


def run(repo: pathlib.Path) -> dict:
    findings = {"paths": check_paths(repo), "exceptions": check_exceptions(repo), "excludes": check_excludes(repo)}
    return {"schema": "CASCADE-CONFIGURATION-1", "enforced": list(ENFORCED), "findings": findings,
            "refused": sorted(c for c in ENFORCED if findings[c])}


def self_test() -> int:
    """Plant each defect in a scratch copy and verify it is refused; the clean tree must pass."""
    ok = True
    with tempfile.TemporaryDirectory() as tmp:
        scratch = pathlib.Path(tmp) / "repo"
        for part in ("CascadeMemory/consolidation", "ci", "CascadeServer/research"):
            (scratch / part).mkdir(parents=True, exist_ok=True)
        for name in ("integrity.json", "settings.json") + TOOLS:
            src = HERE / name
            if src.exists():
                shutil.copy2(src, scratch / "CascadeMemory/consolidation" / name)
        # Give the scratch tree exactly what its own configuration names, so the clean control depends on no list
        # kept here: a path with a suffix becomes a file, anything else a directory holding one file.
        for _where, what in configured_paths(scratch):
            target = scratch / what
            if pathlib.PurePath(what).suffix:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("{}" if target.suffix == ".json" else "# control\n")
            else:
                target.mkdir(parents=True, exist_ok=True)
                (target / "Kept.lean").write_text("-- control\n")
        settings = _load(scratch / "CascadeMemory/consolidation/settings.json")
        integrity = _load(scratch / "CascadeMemory/consolidation/integrity.json")
        integrity["historical_dirs"] = [*(integrity.get("historical_dirs") or []), "CascadeMemory/Held"]
        (scratch / "CascadeMemory/consolidation/integrity.json").write_text(json.dumps(integrity))
        (scratch / "CascadeMemory/Held").mkdir()
        (scratch / "CascadeMemory/Held/Kept.lean").write_text("-- control\n")
        for name in settings.get("exclude") or []:
            if isinstance(name, str):
                ((scratch / (settings.get("tree_root") or "CascadeMemory")) / name).mkdir(parents=True, exist_ok=True)

        clean = run(scratch)
        if clean["refused"]:
            ok = False
            print(f"CONTROL FAILED: a clean tree was refused for {clean['refused']}: {clean['findings']}")
        else:
            print("control: a clean configuration passes")

        integrity["historical_dirs"].append("CascadeMemory/Departed")
        (scratch / "CascadeMemory/consolidation/integrity.json").write_text(json.dumps(integrity))
        planted = run(scratch)
        for check in ("paths", "exceptions"):
            if check not in planted["refused"]:
                ok = False
                print(f"CONTROL FAILED: a configured path that is not in the tree was not refused by {check}")
        if ok:
            print("control: a configured path naming material that is gone is refused")

        integrity["historical_dirs"] = [e for e in integrity["historical_dirs"] if e != "CascadeMemory/Departed"]
        (scratch / "CascadeMemory/consolidation/integrity.json").write_text(json.dumps(integrity))
        emptied = "CascadeMemory/Held"
        for p in (scratch / emptied).rglob("*"):
            if p.is_file():
                p.unlink()
        expired = run(scratch)
        if "exceptions" not in expired["refused"]:
            ok = False
            print("CONTROL FAILED: an exception whose material is gone was not refused")
        else:
            print("control: an exception that no longer covers anything is refused")
    return 0 if ok else 1


def main(argv: list[str]) -> int:
    if "--self-test" in argv:
        return self_test()
    res = run(ROOT)
    if "--json" in argv:
        print(json.dumps(res, indent=1))
        return 1 if res["refused"] else 0
    for check, findings in res["findings"].items():
        mark = "REFUSED" if check in res["refused"] else ("reported" if findings else "ok")
        print(f"{check}: {mark}" + (f" ({len(findings)})" if findings else ""))
        for f in findings:
            print(f"  - {f}")
    print("VERDICT: " + (f"refused by {', '.join(res['refused'])}" if res["refused"]
                         else "the configuration names only what is there"))
    return 1 if res["refused"] else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
