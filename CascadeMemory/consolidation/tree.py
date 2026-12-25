#!/usr/bin/env python3
"""The successor tree as one library: module names, local imports, an incremental build (CE-36).

    tree.py normalize              move the case-colliding top directories, then rewrite every local import to the
                                   one module name its file has in the tree (run once on the verbatim baseline)
    tree.py graph [--json FILE]    modules, local imports, unresolved names, cycles
    tree.py build [-j N] [--only PREFIX ...] [--keep-going] [--quiet]
                                   compile every module (or those under the prefixes, with what they import) into
                                   $CASCADE_CONSOLIDATION_BUILD (default .work/consolidation/build); a module is
                                   recompiled only when its text or anything it imports changed
    tree.py status [--json FILE]   the last build: how many ok, failed or blocked by a failed import; each failure's first
                                   error is in the JSON

A module's name is its path under the tree root (`Research/B005/Core.lean` is `Research.B005.Core`; a directory
that is not a Lean identifier is quoted, `COMMISSIONS.«B3-A10».histories.Justification`). One file, one name: the
research runner (`scripts/research-lean.py`, and so the Lab's `lean_check`) resolves such a name from any file in
the tree, because it tries the importing file's directory and then every parent. Everything else in an import
line is the foundation or Mathlib, read from the prepared build pinned to the Lab workspace.

The build is the ordinary `lean -o`, one process per module, against that build: fresh elaboration of the research
files, not a re-check of the foundation. `sorry` is reported, not refused (the admission audit stays with
`lean_check`)."""
import argparse
import concurrent.futures
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
import uuid

REPO = pathlib.Path(__file__).resolve().parents[2]


CANDIDATE_ENV = "CASCADE_CONSOLIDATION_CANDIDATE"
# repository directory -> the directory its files are named from (`settings`, `compiled`)
COMPILED_DEFAULT = {}
FROM_ENV = object()


def candidate_dir():
    """The candidate foundation this process was told to use (a directory `candidate.py` staged and built), or
    None.  Only the environment names one, and a Lab job starts with an empty environment, so nothing selects a
    candidate by default: `candidate.py run` sets the variable for the one command it starts."""
    value = os.environ.get(CANDIDATE_ENV)
    return (REPO / value).resolve() if value else None


def settings(candidate=FROM_ENV, environment=True):
    """Where the tools look, as repository-relative paths: `settings.json` beside this file, each entry overridden
    by its environment variable.  A Lab job starts with an empty environment, so the file is what a workspace
    changes; the defaults are the candidate tree and a git-ignored scratch directory.  With a candidate foundation
    selected, the scratch directory and the index are that candidate's own (`data/` and `index/` beside its
    project), whatever `settings.json` says: results against a candidate never land in the ordinary directories.

    The layout (CE-38): `module_root` is the directory Lean names the tree's files from (repository-relative; the
    default, the tree root itself, is the legacy layout in which `A/B.lean` is module `A.B` and a maintained file
    outside the tree is named from the repository, `../Corpus/X.lean` = `CascadeMemory.Corpus.X`).  With
    `"module_root": "."` and `"tree_root": "CascadeMemory"` a file `Support/X.lean` is `CascadeMemory.Support.X`,
    imports resolve as plain Lean does (the name as a path from the module root), and nothing is "outside".
    `exclude` lists directories under the tree root that are not part of it (`consolidation/`, `tools/`, ...).

    `compiled` maps repository directories to the directory Lean names their files from: material outside the
    tree's population that a tree file may import.  Such a
    file joins the graph when a tree file imports it, is compiled with its own module root and read with the tree,
    and is never edited, moved or renamed by the tools (`fixed`)."""
    cfg = {"tree_root": "CascadeMemory", "data": ".work/consolidation",
           "index": "CascadeMemory/consolidation/index", "module_root": ""}
    exclude = []
    compiled = dict(COMPILED_DEFAULT)
    path = pathlib.Path(__file__).resolve().parent / "settings.json"
    if path.is_file():
        stored = json.loads(path.read_text())
        cfg.update({k: v for k, v in stored.items() if k in cfg and isinstance(v, str)})
        if isinstance(stored.get("exclude"), list) and all(isinstance(v, str) for v in stored["exclude"]):
            exclude = stored["exclude"]
        if isinstance(stored.get("compiled"), dict) and all(isinstance(v, str) for v in stored["compiled"].values()):
            compiled = stored["compiled"]
    if environment and os.environ.get("CASCADE_CONSOLIDATION_EXCLUDE") is not None:
        exclude = [v for v in os.environ["CASCADE_CONSOLIDATION_EXCLUDE"].split(",") if v]
    if environment and os.environ.get("CASCADE_CONSOLIDATION_COMPILED") is not None:
        compiled = dict(v.split("=", 1) for v in os.environ["CASCADE_CONSOLIDATION_COMPILED"].split(",") if "=" in v)
    cfg["compiled"] = {k.strip("/"): (v.strip("/") or ".") for k, v in sorted(compiled.items()) if k.strip("/")}
    cfg["exclude"] = sorted({v.strip("/") + "/" for v in exclude if v.strip("/")})
    cand = candidate_dir() if candidate is FROM_ENV else candidate
    if cand is not None:
        cfg.update(data=str(cand / "data"), index=str(cand / "index"))
    for key, var in (("tree_root", "CASCADE_CONSOLIDATION_TREE"), ("data", "CASCADE_CONSOLIDATION_DATA"),
                     ("index", "CASCADE_CONSOLIDATION_INDEX"), ("module_root", "CASCADE_CONSOLIDATION_MODULE_ROOT")):
        if environment and os.environ.get(var):
            cfg[key] = os.environ[var]
    return cfg


def _data_dir(cfg):
    """The scratch directory.  A workspace that already holds the earlier default `.work/ce36` keeps using it."""
    chosen = (REPO / cfg["data"]).resolve()
    earlier = REPO / ".work" / "ce36"
    if cfg["data"] == ".work/consolidation" and earlier.is_dir() and not chosen.is_dir():
        return earlier.resolve()
    return chosen


SETTINGS = settings()
ROOT = (REPO / SETTINGS["tree_root"]).resolve()
TREE_PREFIX = ROOT.relative_to(REPO).as_posix() + "/"      # a tree file's path in the repository
DATA = _data_dir(SETTINGS)
INDEX = (REPO / SETTINGS["index"]).resolve()


class Layout:
    """How a tree names its files: the directory Lean names them from (`base`), the module-name prefix that gives
    (the tree root's path under `base`), and the directories under the tree root left out."""

    def __init__(self, root, base=None, exclude=(), compiled=None):
        self.root = pathlib.Path(root).resolve()
        self.base = pathlib.Path(base).resolve() if base else self.root
        self.prefix = list(self.root.relative_to(self.base).parts)     # refuses a base that does not hold the root
        self.exclude = tuple(sorted({e.strip("/") + "/" for e in exclude if e.strip("/")}))
        # (directory, the directory its modules are named from), absolute; longest directory first
        self.compiled = tuple(sorted(((pathlib.Path(d).resolve(), pathlib.Path(b).resolve())
                                      for d, b in (compiled or {}).items()), key=lambda x: -len(x[0].parts)))

    @property
    def legacy(self):
        return not self.prefix

    def describe(self):
        """The layout as records keep it: every path from the repository (from the module base, for a tree outside
        it), so that two checkouts of one revision describe themselves alike."""
        at = REPO if self.root == REPO or REPO in self.root.parents else self.base
        name = lambda p: os.path.relpath(p, at).replace(os.sep, "/")  # noqa: E731
        return {"tree_root": name(self.root), "module_root": name(self.base), "prefix": ".".join(self.prefix),
                "exclude": list(self.exclude), "compiled": {name(d): name(b) for d, b in self.compiled}}

    def compiled_of(self, path):
        """(directory, module base) of the compiled directory holding `path`, or None."""
        path = pathlib.Path(os.path.normpath(path))
        for d, b in self.compiled:
            if path == d or d in path.parents:
                return d, b
        return None


LAYOUTS = {}


def set_layout(root, base=None, exclude=(), compiled=None):
    """Name the files of the tree at `root` from `base` (a tree other than the configured one: a fixture, a copy).
    `compiled` maps directories (absolute, or relative to the repository above `root`) to their module bases."""
    lay = Layout(root, base, exclude, compiled)
    LAYOUTS[lay.root] = lay
    return lay


def layout(root=None):
    root = pathlib.Path(root or ROOT).resolve()
    if root in LAYOUTS:
        return LAYOUTS[root]
    if root == ROOT:
        base = (REPO / SETTINGS["module_root"]).resolve() if SETTINGS["module_root"] else ROOT
        return LAYOUTS.setdefault(root, Layout(ROOT, base, SETTINGS["exclude"], configured_compiled()))
    return Layout(root)


def configured_compiled(repo=None, compiled=None):
    """The `compiled` setting as absolute paths."""
    repo = pathlib.Path(repo or REPO)
    return {(repo / d).resolve(): (repo / b).resolve() for d, b in (compiled or SETTINGS["compiled"]).items()}


def compiled_of(rel, root=None):
    """The compiled directory (and its module base) a graph file lies in: outside the population (`settings`)."""
    lay = layout(root)
    return lay.compiled_of(lay.root / rel) if lay.compiled else None


def fixed(rel, root=None):
    """A file of the graph that the tools compile and read but never edit, move or rename: it lies in a compiled
    directory."""
    return compiled_of(rel, root) is not None


def compiled_rel(root, name):
    """The graph path of the compiled file an import names (`CascadeMemory.Tooling.A` -> `../Tooling/A.lean`
    from a legacy tree, `Tooling/A.lean` from the destination), or None."""
    lay = layout(root)
    ps = name_parts(name)
    if not lay.compiled or not ps:
        return None
    for d, b in lay.compiled:
        path = b.joinpath(*ps[:-1], ps[-1] + ".lean")
        if (d == path or d in path.parents) and path.is_file():
            return os.path.relpath(path, lay.root).replace(os.sep, "/")
    return None
OUT = pathlib.Path(os.environ.get("CASCADE_CONSOLIDATION_BUILD", DATA / "build")).resolve()
MOVES = [("RESEARCH/", "RECOVERIES/"), ("research/", "Research/")]   # one directory on a case-insensitive disk
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_'!?]*$")


def clean(text):
    """`text` with comments and strings blanked, line structure kept (so an import in a comment selects nothing)."""
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1; out.append("  "); i += 2
            elif text.startswith("-/", i):
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif string:
            if text[i] == "\\":
                out.append("  "); i += 2
            else:
                string = text[i] != '"'
                out.append("\n" if text[i] == "\n" else " "); i += 1
        elif text.startswith("/-", i):
            depth = 1; out.append("  "); i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.append(" " * (end - i)); i = end
        else:
            string = text[i] == '"'
            out.append(" " if string else text[i]); i += 1
    return "".join(out)


IMPORT_LINE = re.compile(r"(?m)^(\s*(?:(?:public|private|meta)\s+)*import\s+)([^\n]+)")
NAME = re.compile(r"(?:«[^»]+»|[^\s«])+")


def import_spans(text):
    """(start, end, name) of every imported module name in `text`."""
    spans = []
    for m in IMPORT_LINE.finditer(clean(text)):
        base = m.start(2)
        for n in NAME.finditer(m[2]):
            spans.append((base + n.start(), base + n.end(), text[base + n.start():base + n.end()]))
    return spans


def name_parts(name):
    return [a or b for a, b in re.findall(r"«([^»]+)»|([^.«»]+)", name)]


def module_of(rel, root=None):
    """The module Lean names a tree file by: its path under the module root (`layout`).  A file outside the tree
    (`../X.lean`, legacy layout) is named from the repository."""
    comp = compiled_of(rel, root)
    if comp:
        path = pathlib.Path(os.path.normpath(layout(root).root / rel))
        parts = list(path.relative_to(comp[1]).with_suffix("").parts)
    elif outside(rel):
        parts = [OUTSIDE] + list(pathlib.PurePosixPath(rel[3:]).with_suffix("").parts)
    else:
        parts = layout(root).prefix + list(pathlib.PurePosixPath(rel).with_suffix("").parts)
    return ".".join(p if IDENT.match(p) else f"«{p}»" for p in parts)


def files(root=ROOT):
    lay = layout(root)
    root = pathlib.Path(root)
    out = []
    for p in root.rglob("*.lean"):
        rel = p.relative_to(root).as_posix()
        if not any(rel.startswith(e) for e in lay.exclude):
            out.append(rel)
    return sorted(out)


OUTSIDE = "CascadeMemory"     # a module named from the repository root: a maintained subject's file


def outside(rel):
    """A file outside the tree that a tree file imports (a maintained subject's): its path starts with `../`."""
    return rel.startswith("../")


def outside_rel(root, name):
    """`CascadeMemory.Corpus.Withdrawal.Core` -> `../Corpus/Withdrawal/Core.lean` when the repository has it."""
    parts = name_parts(name)
    if not layout(root).legacy or len(parts) < 2 or parts[0] != OUTSIDE or parts[1] == root.name:
        return None
    path = root.parent.joinpath(*parts[1:-1], parts[-1] + ".lean")
    return "../" + path.relative_to(root.parent).as_posix() if path.is_file() else None


def module_root(root, rel):
    """What Lean names a file by: tree files by their path under the tree, outside files by their path in the
    repository."""
    comp = compiled_of(rel, root)
    if comp:
        return comp[1]
    return root.parent.parent if outside(rel) else layout(root).base


def olean_of(root, out, rel):
    comp = compiled_of(rel, root)
    if comp:
        path = pathlib.Path(os.path.normpath(layout(root).root / rel))
        return out / path.relative_to(comp[1]).with_suffix(".olean")
    if outside(rel):
        rel = OUTSIDE + "/" + rel[3:]
    else:
        rel = "/".join(layout(root).prefix + [rel])
    return out / pathlib.PurePosixPath(rel).with_suffix(".olean")


def ilean_of(root, out, rel):
    """Lean's reference data for a compiled file (`lean -i`): every global constant's definition and use ranges."""
    return olean_of(root, out, rel).with_suffix(".ilean")


def resolve(rel, name, available, root=None):
    """The research runner's rule: the name as a path, tried in the importing file's directory, then each parent.
    In a layout with a module root above the tree (`layout`), plain Lean's rule: the name as a path from there."""
    parts = name_parts(name)
    if not parts:
        return None
    lay = layout(root)
    if not lay.legacy:
        if parts[:len(lay.prefix)] != lay.prefix or len(parts) <= len(lay.prefix):
            return None
        cand = "/".join(parts[len(lay.prefix):]) + ".lean"
        return cand if cand in available else None
    target = pathlib.PurePosixPath(*parts[:-1], parts[-1] + ".lean")
    directory = pathlib.PurePosixPath(rel).parent
    for base in [directory, *directory.parents]:
        cand = (base / target).as_posix()
        if cand in available:
            return cand
    return None


def moved(rel):
    for old, new in MOVES:
        if rel.startswith(old):
            return new + rel[len(old):]
    return rel


def normalize(root=ROOT):
    before = files(root)
    available = set(before)
    targets = {rel: moved(rel) for rel in before}
    clash = [t for t in set(targets.values()) if list(targets.values()).count(t) > 1]
    if clash:
        raise SystemExit(f"two files would take one path: {clash[:5]}")
    rewritten = edits = 0
    texts = {}
    for rel in before:
        text = (root / rel).read_text(encoding="utf-8")
        out, last, changed = [], 0, False
        for start, end, name in import_spans(text):
            dep = resolve(rel, name, available)
            if dep:
                canon = module_of(targets[dep])
                if canon != name:
                    out.append(text[last:start]); out.append(canon); last = end
                    changed = True; edits += 1
        out.append(text[last:])
        texts[rel] = "".join(out)
        rewritten += changed
    for rel in before:
        (root / rel).unlink()
    for rel, text in texts.items():
        dest = root / targets[rel]
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8")
    for d in sorted((p for p in root.rglob("*") if p.is_dir()), reverse=True):
        if not any(d.iterdir()):
            d.rmdir()
    print(f"{len(before)} files; {sum(1 for r in before if targets[r] != r)} moved; "
          f"{edits} import names rewritten in {rewritten} files")
    return {rel: targets[rel] for rel in before if targets[rel] != rel}


def graph(root=ROOT):
    """Imports between the tree's files.  A tree file may also import a maintained subject's file by its
    repository name (`CascadeMemory.Corpus...`); those files join the graph under paths that start with `../`.
    A file in a compiled directory (`settings`) joins it the same way when imported, under its path from the
    tree root; it is compiled and read, never edited (`fixed`)."""
    rels = files(root)
    by_module = {module_of(r, root): r for r in rels}
    g, external, unresolved_local = {}, {}, {}
    todo = list(rels)
    while todo:
        rel = todo.pop()
        if rel in g:
            continue
        text = (root / rel).read_text(encoding="utf-8")
        deps, ext = [], []
        for _, _, name in import_spans(text):
            canon = ".".join(p if IDENT.match(p) else f"«{p}»" for p in name_parts(name))
            far = compiled_rel(root, name) or outside_rel(root, name)
            if canon in by_module and not outside(rel):
                deps.append(by_module[canon])
            elif far:
                deps.append(far); todo.append(far)
            else:
                ext.append(name)
                if not outside(rel) and resolve(rel, name, set(rels), root):
                    unresolved_local.setdefault(rel, []).append(name)   # resolvable by the runner, not canonical
        g[rel] = sorted(set(deps))
        external[rel] = sorted(set(ext))
    return g, external, unresolved_local


def cycles(g):
    state, found = {}, []

    def visit(n, stack):
        state[n] = 1
        for d in g[n]:
            if state.get(d) == 1:
                found.append(stack[stack.index(d):] + [d] if d in stack else [n, d])
            elif d not in state:
                visit(d, stack + [d])
        state[n] = 2
    sys.setrecursionlimit(10000)
    for n in sorted(g):
        if n not in state:
            visit(n, [n])
    return found


def lean_tree_digest(project):
    """(digest, files) of a Lean project's sources, computed as the server's `release_check` computes
    `lean_tree_sha256`: every `.lean` file outside dot-directories, by content and by path under the project."""
    rows = []
    for directory, dirs, names in os.walk(project):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for name in names:
            if name.endswith(".lean"):
                path = os.path.join(directory, name)
                rows.append(f"{file_sha(path)}  {os.path.relpath(path, project)}")
    return hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest(), len(rows)


CANDIDATE_SCHEMA = "CASCADE-CONSOLIDATION-CANDIDATE-1"
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml")
SHARED_PINS = ("lean-toolchain", "lake-manifest.json")     # a candidate is compiled against the workspace's packages


def candidate_lib(cand):
    return cand / "project" / ".lake" / "build" / "lib" / "lean"


def candidate_state(cand, base_build, lean):
    """What a candidate directory holds now, read from its files: the sources, the pins, every compiled artifact,
    and the server build and compiler it was compiled with."""
    project, lib = cand / "project", candidate_lib(cand)
    sources, count = lean_tree_digest(project)
    artifacts = sorted((p.relative_to(lib).as_posix(), file_sha(p))
                       for p in lib.rglob("*") if p.is_file() and ".olean" in p.name)
    return {"lean_tree_sha256": sources, "lean_files": count,
            "pins": {name: file_sha(project / name) for name in PIN_FILES if (project / name).is_file()},
            "base_build": base_build, "lean": lean, "modules": len(artifacts), "artifacts": digest_obj(artifacts)}


def candidate_build_id(commit, state):
    return f"candidate-{commit[:12]}-{digest_obj([commit, state])[:16]}"


def verified_candidate(cand, base_project, base_build, lean):
    """The build ID of the candidate foundation in `cand` and what it is, or a refusal: the receipt must be of a
    completed build, and the sources, pins, compiled artifacts, server build and compiler must all be the ones it
    records.  The commit is what the caller declared when staging; the source digest is what ties it to content."""
    receipt = read_json(cand / "CANDIDATE.json")
    if receipt.get("schema") != CANDIDATE_SCHEMA or receipt.get("state") != "complete":
        raise SystemExit(f"{cand} holds no completed candidate foundation build; run candidate.py stage and build")
    state = candidate_state(cand, base_build, lean)
    for name in SHARED_PINS:
        if state["pins"].get(name) != file_sha(base_project / name):
            raise SystemExit(f"the candidate's {name} is not this workspace's ({base_build}): the packages compiled "
                             "here are not the ones the candidate pins")
    differs = sorted(key for key in state if receipt.get(key) != state[key])
    build_id = candidate_build_id(str(receipt.get("commit")), state)
    if differs or build_id != receipt.get("build_id"):
        raise SystemExit(f"the candidate foundation in {cand} is not the one its receipt records "
                         f"({', '.join(differs) or 'build_id'} differ); stage and build it again")
    return build_id, {"commit": receipt["commit"], "lean_tree_sha256": state["lean_tree_sha256"],
                      "base_build": base_build, "artifacts": state["artifacts"]}


def selected_build():
    """The foundation build ID this process's Lean stages are set to use, as recorded and not verified here: a
    selected candidate's, else the workspace's own (`CASCADE_BUILD_ID`; nothing off the server)."""
    cand = candidate_dir()
    if cand is not None:
        return read_json(cand / "CANDIDATE.json").get("build_id") or f"a candidate without a completed build ({cand})"
    return os.environ.get("CASCADE_BUILD_ID")


def refuse_shared_results(*directories):
    """Results against a candidate foundation go to directories of their own: never the ordinary build's scratch
    directory, never the committed index."""
    cfg = settings(candidate=None, environment=False)
    ordinary = {(REPO / d).resolve() for d in (".work/consolidation", ".work/ce36", cfg["data"],
                                              "CascadeMemory/consolidation/index", cfg["index"])}
    for directory in directories:
        path = pathlib.Path(directory).resolve()
        if any(path == o or o in path.parents for o in ordinary):
            raise SystemExit(f"{path} belongs to the ordinary build or the committed index; results against a "
                             "candidate foundation need their own directory (candidate.py run sets one)")


def lean_env(expect_build=None, candidate=FROM_ENV):
    """Select the actual workspace build, an explicitly supplied portable build, or, when the caller named one and
    pins it with `expect_build`, a candidate foundation compiled in this workspace (`candidate.py`)."""
    root = os.environ.get("CASCADE_FOUNDATION")
    build_id = os.environ.get("CASCADE_BUILD_ID")
    cand = candidate_dir() if candidate is FROM_ENV else candidate
    server = os.environ.get("CASCADE_WORK") == "/work" and root == "/lab/foundation"
    if server:
        cascade = json.loads((REPO / "VERSIONS.json").read_text())["cascade"]
        ordinary = cascade["releases"][cascade["active_release"]]["ordinary_build"]
        if not build_id or not re.fullmatch(r"[^/]+-[0-9a-f]{16}", build_id):
            raise SystemExit("the consolidation tools need a pinned foundation workspace; use a research workspace's python_script")
        kind = "server-ordinary" if build_id.rsplit("-", 1)[0] == ordinary else "server-alternate"
        if cand is not None and not expect_build:
            raise SystemExit(f"a candidate foundation is selected ({cand}); pass --expect-build with its build ID "
                             "(candidate.py id prints it)")
        if kind == "server-alternate" and not expect_build:
            raise SystemExit(f"workspace build {build_id} differs from {ordinary}; pass --expect-build to use this pin")
    elif cand is not None:
        raise SystemExit("a candidate foundation is compiled and used in a Lab research workspace (candidate.py); "
                         "a local run uses the portable build of a candidate checkout")
    elif os.environ.get("CASCADE_CONSOLIDATION_PORTABLE") == "1" and root and pathlib.Path(root).is_absolute():
        kind = "portable"
    else:
        raise SystemExit("Run the Lean stages through Lab python_script. Portable reproduction requires "
                         "CASCADE_CONSOLIDATION_PORTABLE=1 and an explicit, prebuilt CASCADE_FOUNDATION.")
    project = pathlib.Path(root).resolve()
    if not server and (project / "NATIVE" / "LEAN" / "lean-toolchain").is_file():
        project = project / "NATIVE" / "LEAN"
    lib = project / ".lake" / "build" / "lib" / "lean"
    paths = [lib, *sorted(project.glob(".lake/packages/*/.lake/build/lib/lean"))]
    if cand is not None:
        # The candidate's own modules and the workspace build's packages; the adopted Cascade is never on the path.
        base_project, base_build, kind = project, build_id, "server-candidate"
        project, lib = cand / "project", candidate_lib(cand)
        paths = [lib, *paths[1:]]
        if read_json(cand / "CANDIDATE.json").get("state") != "complete" or not lib.is_dir():
            raise SystemExit(f"{cand} holds no completed candidate foundation build; run candidate.py stage and build")
    lean_bin = shutil.which("lean")
    if not lean_bin or not lib.is_dir():
        raise SystemExit("Lean or the compiled foundation is missing from the selected environment")
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    env["PATH"] = os.path.dirname(lean_bin) + os.pathsep + env.get("PATH", "")
    try:
        # Use the pinned compiler even if the portable PATH points at an elan shim.
        prefix = subprocess.check_output([lean_bin, "--print-prefix"], cwd=project, env=env, text=True).strip()
        compiler = pathlib.Path(prefix) / "bin" / "lean"
        lean = subprocess.check_output([str(compiler), "--version"], cwd=project, env=env, text=True).strip()
        pins = {name: file_sha(project / name) for name in ("lean-toolchain", "lake-manifest.json")}
        for name in ("lakefile.lean", "lakefile.toml"):
            if (project / name).is_file():
                pins[name] = file_sha(project / name)
    except (OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"cannot identify the selected toolchain and foundation: {exc}") from exc
    env["PATH"] = str(compiler.parent) + os.pathsep + env["PATH"]
    if kind == "portable":
        # Portable builds have no server receipt. Identify the compiled inputs by content.
        entries = compiled_entries([*paths, pathlib.Path(prefix) / "lib" / "lean"], project, prefix)
        build_id = "portable-" + digest_obj([pins, lean, sorted(entries)])
    if kind == "server-candidate":
        build_id, described = verified_candidate(cand, base_project, base_build, lean)
    if expect_build and build_id != expect_build:
        raise SystemExit(f"expected foundation build {expect_build}; workspace supplies {build_id}")
    identity = {"build_id": build_id, "kind": kind, "lean": lean, "pins": pins}
    if kind == "server-candidate":
        identity["candidate"] = described
        refuse_shared_results(DATA, INDEX, OUT)
    return env, list(map(str, paths)), identity, project


def compiled_entries(bases, project, prefix):
    """(path, SHA-256) of every compiled module under `bases`.  A file whose size, times and inode are those of the
    last reading is not read again: hashing Mathlib takes a minute, and every stage identifies its foundation."""
    kept = DATA / "portable-files.json"
    try:
        known = read_json(kept)
    except (OSError, ValueError):
        known = {}
    entries, now, project, prefix = [], {}, str(project) + os.sep, str(prefix) + os.sep
    for base in bases:
        for folder, _, names in os.walk(base):
            for name in names:
                path = os.path.join(folder, name)
                if ".olean" not in name or not os.path.isfile(path):
                    continue
                st = os.stat(path)
                mark = [st.st_size, st.st_mtime_ns, st.st_ctime_ns, st.st_ino, st.st_dev]
                had = known.get(path)
                sha = had[1] if isinstance(had, list) and len(had) == 2 and had[0] == mark else file_sha(path)
                now[path] = [mark, sha]
                entries.append((path[len(project):] if path.startswith(project) else
                                "toolchain/" + path[len(prefix):], sha))
    if now != known:
        try:
            DATA.mkdir(parents=True, exist_ok=True)
            write_json(kept, now)
        except OSError:
            pass                            # a read-only data directory: hashed again next time
    return entries


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def digest_obj(obj):
    return digest(json.dumps(obj, sort_keys=True))


def file_sha(path):
    sha = hashlib.sha256()
    with pathlib.Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def rows_digest(rows):
    """A digest of build rows by what was built, not by how long it took: two builds of one revision agree on it."""
    return digest_obj({rel: {k: v for k, v in row.items() if k != "secs"} for rel, row in rows.items()})


def plain(text, *named):
    """Text of Lean's with this machine's directories named instead of written out, so that a recorded message does not
    depend on where the checkout is.  `named`: further (directory, name) pairs."""
    known = {str(d): n for d, n in [(REPO, "<repository>"), (DATA, "<data>"), *named] if d and str(d) != "/"}
    if not known or "/" not in text:
        return text
    longest = sorted(known, key=len, reverse=True)
    return re.sub("(" + "|".join(map(re.escape, longest)) + r")(?![\w.-])", lambda m: known[m.group(1)], text)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {}


def write_json(path, value):
    temp = path.with_name(f".{path.name}.{uuid.uuid4().hex}.tmp")
    try:
        with temp.open("x", encoding="utf-8") as stream:
            json.dump(value, stream, sort_keys=True)
            stream.write("\n")
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)


@contextmanager
def build_lock(out):
    out.mkdir(parents=True, exist_ok=True)
    with (out / "LOCK").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit(f"the build directory is in use: {out}") from None
        yield


def source_hashes(root, graph):
    return {rel: file_sha(root / rel) for rel in sorted(graph)}


def checkout_id():
    p = subprocess.run(["git", "rev-parse", "--verify", "HEAD"], cwd=REPO, capture_output=True, text=True)
    return p.stdout.strip() if p.returncode == 0 else None


def checked_build(root=ROOT, out=OUT, foundation=None):
    """Read a completed receipt and its exact rows for the current sources."""
    receipt = read_json(out / "BUILD.json")
    rows = read_json(out / "STATUS.json")
    g, _, _ = graph(root)
    if (receipt.get("state") != "complete" or receipt.get("rows") != rows_digest(rows)
            or receipt.get("sources") != digest_obj(source_hashes(root, g))
            or receipt.get("tool") != file_sha(__file__)
            or (foundation is not None and receipt.get("foundation") != foundation)):
        raise SystemExit(f"build evidence in {out} is missing, incomplete or stale; run tree.py build")
    return receipt, rows


MESSAGES = 200                       # diagnostics a row keeps (errors and warnings with kind and position)
ARTIFACTS = (".olean", ".ilean")     # what a compiled row leaves; a row missing one is compiled again


def row_keys(g, external, sources, foundation, tool=None, root=None):
    """The key a build records in a file's row: the foundation, this tool, the file's text, the outside modules it
    imports and the keys of the tree files it imports.  A row is current exactly when its key is this one.  A file
    in an import cycle, or importing one, has no key."""
    tool = tool or file_sha(__file__)
    cyc = {n for c in cycles(g) for n in c}
    order, seen = [], set()

    def topo(n):
        if n in seen:
            return
        seen.add(n)
        for d in g[n]:
            topo(d)
        order.append(n)
    sys.setrecursionlimit(10000)
    for n in sorted(g):
        topo(n)
    keys = {}
    for rel in order:
        if rel not in cyc and all(d in keys for d in g[rel]):
            keys[rel] = digest_obj([foundation, tool, rel, sources[rel], external[rel], [keys[d] for d in g[rel]],
                                    list(ARTIFACTS), module_of(rel, root)])
    return keys


def build(root=ROOT, out=OUT, jobs=4, only=(), timeout=3600, quiet=False, dependents=False, expect_build=None,
          setup=None):
    """`setup` is a prepared `(env, paths, foundation, project)` in place of `lean_env`'s: `candidate.py` compiles
    a candidate foundation's own sources with it."""
    out = pathlib.Path(out).resolve()
    with build_lock(out):
        return _build(root, out, jobs, only, timeout, quiet, dependents, expect_build, setup)


def _build(root, out, jobs, only, timeout, quiet, dependents, expect_build, setup=None):
    g, external, _ = graph(root)
    env, paths, foundation, project = setup or lean_env(expect_build)
    if foundation.get("kind") == "server-candidate":
        refuse_shared_results(out)
    env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
    sources = source_hashes(root, g)
    tool = file_sha(__file__)
    want = set(g)
    if only:
        seeds = {r for r in g if any(r.startswith(p) or module_of(r, root).startswith(p) for p in only)}
        if dependents:                       # and every file that imports one of them, directly or not
            importers = {}
            for r, ds in g.items():
                for d in ds:
                    importers.setdefault(d, set()).add(r)
            todo = list(seeds)
            while todo:
                n = todo.pop()
                for r in importers.get(n, ()):
                    if r not in seeds:
                        seeds.add(r); todo.append(r)
        if not seeds:
            raise SystemExit("no tree files matched --only")
        want, todo = set(), list(seeds)
        while todo:
            n = todo.pop()
            if n not in want:
                want.add(n); todo.extend(g[n])
    result = {}      # rel -> row
    order, seen = [], set()

    def topo(n):
        if n in seen:
            return
        seen.add(n)
        for d in g[n]:
            topo(d)
        order.append(n)
    sys.setrecursionlimit(10000)
    for n in sorted(g):
        topo(n)
    cyc = {n for c in cycles(g) for n in c}
    keys = row_keys(g, external, sources, foundation, tool, root)
    order = [rel for rel in order if rel in want]

    def compile_one(rel):
        t0 = time.time()
        olean = olean_of(root, out, rel)
        olean.parent.mkdir(parents=True, exist_ok=True)
        # Lean is run from the module root and given the file from there: the linter's log in an .olean keeps the
        # file's name as it was given, and with it an .olean would differ from one checkout to the next
        base = pathlib.Path(module_root(root, rel)).resolve()
        try:
            p = subprocess.run(["lean", "--json", "--root=.", "-o", str(olean), "-i", str(olean.with_suffix(".ilean")),
                                os.path.relpath((root / rel).resolve(), base)],
                               cwd=base, env=env, capture_output=True, text=True, timeout=timeout)
            code, text = p.returncode, p.stdout + p.stderr
        except subprocess.TimeoutExpired:
            code, text = 124, json.dumps({"severity": "error", "data": f"timeout after {timeout}s", "pos": None})
        says = lambda s: plain(s, (out, "<build>"), (project, "<foundation>"))[:2000]  # noqa: E731
        msgs = []
        for line in text.splitlines():
            try:
                m = json.loads(line)
            except ValueError:
                if line.strip():
                    msgs.append({"severity": "error" if code else "information", "data": says(line), "pos": None})
                continue
            if isinstance(m, dict) and "severity" in m:
                msgs.append({"severity": m["severity"], "data": says(str(m.get("data", ""))), "pos": m.get("pos"),
                             "kind": m.get("kind")})
        errors = [m for m in msgs if m["severity"] == "error"]
        row = {"ok": code == 0 and not errors, "exit": code, "secs": round(time.time() - t0, 1),
               "errors": errors[:8], "error_count": len(errors),
               "sorry": sum(1 for m in msgs if "declaration uses `sorry`" in m["data"] or "declaration uses 'sorry'" in m["data"]),
               "warnings": sum(1 for m in msgs if m["severity"] == "warning")}
        kept = [m for m in msgs if m["severity"] != "information"]     # every diagnostic, warnings included
        row["messages"] = kept[:MESSAGES]
        if len(kept) > MESSAGES:
            row["messages_truncated"] = len(kept)
        if not row["ok"]:
            for artifact in (olean, olean.with_suffix(".ilean")):
                if artifact.exists():
                    artifact.unlink()
        return row

    pending = {rel: set(d for d in g[rel] if d in want) for rel in order}
    done = cyc & want
    for rel in done:
        result[rel] = {"ok": False, "state": "cycle", "errors": [], "error_count": 0}
    rows_path = out / "STATUS.json"
    receipt_path = out / "BUILD.json"
    previous = read_json(receipt_path)
    receipt = {"state": "running", "foundation": foundation, "checkout": checkout_id(),
               "sources": digest_obj(sources), "tool": tool, "only": list(only), "dependents": dependents,
               "artifacts": list(ARTIFACTS), "layout": layout(root).describe()}
    same_inputs = all(previous.get(field) == receipt[field] for field in ("foundation", "sources", "tool"))
    old = {rel: row for rel, row in read_json(rows_path).items()
           if (rel in keys and row.get("key") == keys[rel]
               and (not row.get("ok") or all(olean_of(root, out, rel).with_suffix(s).is_file() for s in ARTIFACTS)))
           or (same_inputs and rel in g and row.get("state") in {"cycle", "blocked"})}
    write_json(receipt_path, receipt)
    keep = {olean_of(root, out, rel) for rel, row in old.items() if row.get("ok")}
    for stale in out.rglob("*.olean"):
        if stale not in keep:
            for artifact in [*stale.parent.glob(stale.name + "*"), stale.with_suffix(".ilean")]:
                if artifact.exists():
                    artifact.unlink()
    t_start = time.time()
    compiled = reused = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while len(done) < len(order):
            progressed = False
            for rel in order:
                if rel in done or rel in running.values() or not pending[rel] <= done:
                    continue
                bad = [d for d in g[rel] if d in want and not result[d]["ok"]]
                if bad:
                    olean = olean_of(root, out, rel)
                    for artifact in [*olean.parent.glob(olean.name + "*"), olean.with_suffix(".ilean")]:
                        if artifact.exists():
                            artifact.unlink()
                    result[rel] = {"ok": False, "state": "blocked", "blocked_by": bad[:5], "errors": [], "error_count": 0}
                    done.add(rel); progressed = True
                    continue
                prev = old.get(rel)
                if prev and prev.get("ok"):
                    result[rel] = prev
                    done.add(rel); reused += 1; progressed = True
                    continue
                if len(running) < jobs:
                    fut = pool.submit(compile_one, rel)
                    running[fut] = rel
                    progressed = True
            if running:
                finished, _ = concurrent.futures.wait(list(running), return_when=concurrent.futures.FIRST_COMPLETED)
                for fut in finished:
                    rel = running.pop(fut)
                    row = fut.result()
                    row["key"] = keys[rel]
                    row["state"] = "ok" if row["ok"] else "failed"
                    result[rel] = row
                    done.add(rel); compiled += 1
                    if not quiet:
                        mark = "ok  " if row["ok"] else "FAIL"
                        print(f"[{len(done)}/{len(order)} {int(time.time() - t_start)}s] {mark} {rel} ({row['secs']}s)",
                              flush=True)
                    if compiled % 20 == 0:
                        write_json(rows_path, {**old, **result})
            elif not progressed:
                break
    merged = {**old, **result}
    if source_hashes(root, graph(root)[0]) != sources:
        raise SystemExit("sources changed while building; use a fresh output directory with stable inputs")
    write_json(rows_path, merged)
    write_json(receipt_path, {**receipt, "state": "complete", "rows": rows_digest(merged),
                              "selected": sorted(want)})
    counts = {}
    for rel in order:
        counts[result[rel]["state"] if "state" in result[rel] else ("ok" if result[rel]["ok"] else "failed")] = \
            counts.get(result[rel].get("state", "ok"), 0) + 1
    print(json.dumps({"modules": len(order), "compiled": compiled, "reused": reused, **counts,
                      "secs": int(time.time() - t_start), "foundation": foundation}))
    return result


def status(root=ROOT, out=OUT, json_out=None):
    receipt, rows = checked_build(root, out)
    g, external, _ = graph(root)
    states = {}
    for rel in g:
        row = rows.get(rel)
        states.setdefault(row["state"] if row else "not built", []).append(rel)
    doc = {"build": receipt, "counts": {k: len(v) for k, v in sorted(states.items())},
           "failed": {rel: {"first_error": (rows[rel]["errors"] or [{}])[0], "errors": rows[rel]["error_count"]}
                      for rel in sorted(states.get("failed", []))},
           "blocked": {rel: rows[rel].get("blocked_by") for rel in sorted(states.get("blocked", []))},
           "cycle": sorted(states.get("cycle", [])),
           "sorry": {rel: rows[rel]["sorry"] for rel in sorted(g) if rows.get(rel, {}).get("sorry")}}
    if json_out:
        pathlib.Path(json_out).write_text(json.dumps(doc, indent=1, sort_keys=True) + "\n")
    print(json.dumps({"counts": doc["counts"], "foundation": receipt["foundation"], "sources": receipt["sources"]}))
    return doc


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    np = sub.add_parser("normalize")
    np.add_argument("--root", type=pathlib.Path, default=ROOT)
    gp = sub.add_parser("graph"); gp.add_argument("--json")
    bp = sub.add_parser("build")
    bp.add_argument("-j", type=int, default=4)
    bp.add_argument("--only", nargs="*", default=[])
    bp.add_argument("--dependents", action="store_true", help="with --only: also every file that imports them")
    bp.add_argument("--timeout", type=int, default=3600)
    bp.add_argument("--quiet", action="store_true")
    bp.add_argument("--out", help="build directory (default $CASCADE_CONSOLIDATION_BUILD or build/ under the data directory)")
    bp.add_argument("--expect-build", help="assert the workspace's exact build ID")
    sp = sub.add_parser("status"); sp.add_argument("--json", help="also write the rows to this file"); sp.add_argument("--out")
    a = ap.parse_args(argv)
    if a.cmd == "normalize":
        normalize(a.root)
    elif a.cmd == "graph":
        g, external, loose = graph()
        cyc = cycles(g)
        doc = {"modules": len(g), "local_imports": sum(len(v) for v in g.values()),
               "not_canonical": loose, "cycles": cyc[:20],
               "external": sorted({n for v in external.values() for n in v})}
        if a.json:
            pathlib.Path(a.json).write_text(json.dumps({**doc, "graph": g}, indent=1, sort_keys=True) + "\n")
        print(json.dumps({k: (v if isinstance(v, int) else len(v)) for k, v in doc.items()}))
        for rel, names in sorted(loose.items())[:20]:
            print("not canonical:", rel, names)
    elif a.cmd == "build":
        build(out=pathlib.Path(a.out) if a.out else OUT, jobs=a.j, only=a.only, timeout=a.timeout, quiet=a.quiet,
              dependents=a.dependents, expect_build=a.expect_build)
    else:
        status(out=pathlib.Path(a.out) if a.out else OUT, json_out=a.json)


if __name__ == "__main__":
    sys.exit(main())
