"""Which Cascade mathematical foundation the Lab is working with.

Inside the Cascade repository the Lab asks the repository's resolver (`scripts/foundation.py`, which reads
VERSIONS.json): by default the source of `cascade.active_release`; `cascadelab --foundation ID ...` (or $CASCADE_FOUNDATION) selects
another registered one explicitly.  A standalone copy of the Lab, with no repository beside it, names the release it
was made for (`cascadelab/__init__.py`) and holds no archive of it: that is looked for beside the Lab, at the path the
repository keeps it at.

Everything source-dependent in the Lab reads this context: the scratch source location, native verification, the
Lean client's project, the runtime lock passed to CascadeRuntime, directory identities and experiment records.
Source-independent instruments (Book I oracle and generators, finite relational/history/relations enumerations, the
case-bank ledger) do not depend on it, except that their records name the foundation in force when written.
"""
import importlib.util
import os
from pathlib import Path

from . import FOUNDATION_ARCHIVE, FOUNDATION_ARCHIVE_SHA256, FOUNDATION_ID, FOUNDATION_MANIFEST_SHA256, FOUNDATION_NATIVE_FILES

LAB_ROOT = Path(__file__).resolve().parent.parent
REPO = LAB_ROOT.parent
_EXPLICIT = None
_CACHE = {}
# In a research-server job, cascade-job sets $CASCADE_FOUNDATION to the mounted build's PATH; an explicit selection
# below overwrites that variable with an id for child processes, so the path is kept here first (1.7.0: before this,
# `--foundation ID` in a server job never found its mounted build and fell back to fetching Mathlib).
_p = os.environ.get("CASCADE_FOUNDATION", "")
SERVER_FOUNDATION_PATH = _p if "/" in _p else os.environ.get("CASCADELAB_SERVER_FOUNDATION", "")
if SERVER_FOUNDATION_PATH:
    os.environ["CASCADELAB_SERVER_FOUNDATION"] = SERVER_FOUNDATION_PATH     # children (selftest, N tools) keep it


class FoundationUnavailable(SystemExit):
    pass


def select(foundation):
    """Explicit selection for this process and every child it starts (CascadeRuntime, N's tools)."""
    global _EXPLICIT
    _EXPLICIT = foundation
    _CACHE.clear()
    if foundation:
        os.environ["CASCADE_FOUNDATION"] = foundation


def repo():
    """The repository whose VERSIONS.json decides: $CASCADE_VERSIONS_JSON's directory (a Lab copy installed apart
    from its repository, as on the research server), else the repository this Lab sits in."""
    v = os.environ.get("CASCADE_VERSIONS_JSON")
    return Path(v).expanduser().resolve().parent if v else REPO


def resolver():
    R = repo()
    f = R / "scripts" / "foundation.py"
    if not ((R / "VERSIONS.json").is_file() and f.is_file()):
        return None
    if "mod" not in _CACHE:
        spec = importlib.util.spec_from_file_location("cascade_foundation", f)
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        _CACHE["mod"] = m
    return _CACHE["mod"]


def current():
    """The selected foundation's context (see scripts/foundation.py for the keys)."""
    if "ctx" in _CACHE:
        return _CACHE["ctx"]
    fnd = resolver()
    if fnd is None:
        if _EXPLICIT and _EXPLICIT != FOUNDATION_ID:
            raise FoundationUnavailable(f"foundation {_EXPLICIT}: this standalone Lab works with {FOUNDATION_ID} alone")
        ctx = {"id": FOUNDATION_ID, "label": f"Cascade {FOUNDATION_ID}", "standing": "standalone Lab default",
               "adopted": None, "is_adopted": None, "selected_by": "standalone Lab (no repository VERSIONS.json)",
               "archive_path": str(REPO / FOUNDATION_ARCHIVE), "archive_sha256": FOUNDATION_ARCHIVE_SHA256,
               "native_manifest_sha256": FOUNDATION_MANIFEST_SHA256, "native_files": FOUNDATION_NATIVE_FILES, "lock_path": None,
               "build_key": None, "receipt": None}
    else:
        try:
            ctx = fnd.resolve(_EXPLICIT)
        except fnd.FoundationError as e:
            raise FoundationUnavailable(str(e))
        if _EXPLICIT:
            ctx["selected_by"] = "explicit --foundation"
    _CACHE["ctx"] = ctx
    return ctx


def identity():
    """The compact identity stamped into Lab records."""
    c = current()
    return {"foundation": c["id"], "archive_sha256": c["archive_sha256"], "manifest_sha256": c["native_manifest_sha256"],
            "selected_by": c["selected_by"], **({"adopted": c["adopted"]} if c.get("adopted") else {})}


def work_dir():
    w = os.environ.get("CASCADELAB_WORK")
    if w:
        return Path(w).resolve()
    fnd = resolver()
    return fnd.lab_work() if fnd else LAB_ROOT / "work"


def default_root():
    c = current()
    return work_dir() / "foundations" / f"{c['id']}-{c['native_manifest_sha256'][:16]}"
