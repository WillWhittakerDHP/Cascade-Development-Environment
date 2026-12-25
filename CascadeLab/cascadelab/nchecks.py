"""The foundation's own README checks, executed against the scratch build (a Lab smoke run, NOT a closeout).

Source-specific: the commands below are those of the foundation's `NATIVE/README.md`.  Before
running, `compatibility()` checks that the selected foundation ships every file the checks use; a foundation that
does not is reported `incompatible`. The source holds the foundation's Lean alone; the README, tools and documents these
checks read are unpacked from the archive into a temporary directory in CI's release tier, for the run only. Anywhere
else the answer is `unavailable` (no check is run and nothing is reported as a failure of its mathematics).

Runs exactly the commands of N `NATIVE/README.md` "Building and checking", each as its own process,
and records exit, wall time and output digests.  Contracts:
  test files      must elaborate (exit 0)
  controls        must FAIL to elaborate / be rejected (exit ≠ 0).  The README's `!` checks only the
                  exit status; a Lean control also needs an error diagnostic located in the
                  control file itself (an environment failure is not a rejection).  This still does NOT
                  certify that a control failed for its intended reason (that is the closeout's detached job).
  scripts         check_imports / check_books on the compiled graph: exit 0; negative sources: exit ≠ 0
A Lab smoke pass is not the qualified N verification rerun (see LOCK_RECORD): do not report it as one.
"""
import json
import os
import sys
import tempfile
import zipfile
from pathlib import Path

from . import foundation
from .env import LEAN_ALONE, n_lean_dir, n_root, server_build, verify_archive, verify_members, verify_n
from .run import new_run_dir, preserve, run

# The test files and Lean controls come from the selected foundation's own README ("Building and checking"), so the
# smoke run follows the foundation; the lists here are the active release's, for a tree whose README is not at hand.
LAB_EXTRA_TESTS = ["tests/DocExamples.lean"]       # the Lab's own addition, not in the README; required
_N_TESTS = ["tests/CaseBank.lean", "tests/ParitySetting.lean", "tests/ImplicationRoute.lean",
            "tests/ReplyScope.lean", "tests/CellScope.lean", "tests/CtorIdxGenuine.lean"]
_N_CONTROLS = ["ConflictingIdentifier", "InvalidEligibility", "FalseCertificate", "FalsePossibleAnswers",
               "NeverAnswers", "FalseScopeWarranted", "FalseScopeEssential", "FalseEmptyDetermined",
               "FalseCellListed", "FalseUnclassifiedListed", "ListingHypothesisNeeded", "CtorIdxLyingImpl",
               "CtorIdxLyingKernelValue", "CtorIdxPermuted", "CtorIdxTamperedImpl", "CtorIdxSingleCtor", "CtorIdxBorrowedImpl"]


def readme_checks(root=None):
    """(tests, controls) named by the foundation's NATIVE/README.md: every `lake env lean tests/X.lean` line, and the
    names of the `for c in …; do ! lake env lean controls/$c.lean` loop. Refuses (ValueError) if either is not found,
    rather than guessing."""
    import re
    text = (Path(root or n_root()) / "NATIVE" / "README.md").read_text()
    tests = re.findall(r"^lake env lean (tests/[A-Za-z0-9_]+\.lean)", text, re.M)
    loops = re.findall(r"for c in ((?:[A-Za-z0-9_ ]|\\\n)+?); do\s*\n\s*! lake env lean controls/\$c\.lean", text)
    if not tests or len(loops) != 1:
        raise ValueError("NATIVE/README.md: could not find its test files and its single control loop")
    controls = loops[0].replace("\\\n", " ").split()
    return tests + [t for t in LAB_EXTRA_TESTS if t not in tests], controls


def _lists():
    try:
        return readme_checks()
    except (OSError, ValueError):
        return _N_TESTS + LAB_EXTRA_TESTS, _N_CONTROLS


TESTS, CONTROLS = _N_TESTS + LAB_EXTRA_TESTS, _N_CONTROLS        # run_all() reads the README


SORRY_RE = __import__("re").compile(r"declaration uses [`']sorry[`']")


def uses_sorry(text):
    """Lean 4.35 prints "declaration uses `sorry`" (backticks); older releases used quotes.  Both
    are matched."""
    return SORRY_RE.search(text) is not None


def located_error(text, file):
    """A Lean control 'fails as intended' only if Lean reports an error located IN the control file
    (`controls/X.lean:LINE:COL: error`).  A missing module/olean, a crashed process or an error elsewhere also exits
    nonzero, but is an environment failure, not a rejected proof.  (Still not a certificate of the intended reason.)"""
    import re
    m = re.search(rf"{re.escape(file)}:(\d+):(\d+): error[^\n]*", text)
    return m.group(0)[:300] if m else None


def first_error(text):
    for line in text.splitlines():
        if "error" in line:
            return line[:300]
    return None


def required(tests, controls):
    return ([f"LEAN/{t}" for t in tests] + [f"LEAN/controls/{c}.lean" for c in controls] + _REQUIRED_FIXED)


_REQUIRED_FIXED = (["LEAN/scripts/ModGraph.lean", "LEAN/scripts/check_imports.py", "LEAN/scripts/check_books.py",
             "LEAN/controls/NegBookI.lean", "LEAN/controls/NegBookIRoute.lean", "LEAN/controls/NegUntaggedRoute.lean",
             "tools/check_docs.py", "tools/check_order.py", "LEAN/controls/OrderPlantedBookI.md",
             "LEAN/controls/OrderPlantedDoc.lean"])
REQUIRED = required(TESTS, CONTROLS)


def compatibility(root=None):
    native = Path(root or n_root()) / "NATIVE"
    try:
        tests, controls = readme_checks(root)
        src = "NATIVE/README.md"
    except (OSError, ValueError) as e:
        return {"foundation": foundation.current()["id"], "compatible": False, "missing": [], "why": str(e)}
    missing = [r for r in required(tests, controls) if not (native / r).is_file()]
    return {"foundation": foundation.current()["id"], "compatible": not missing, "missing": missing,
            "tests": tests, "controls": controls, "lists_from": src}


def unpack_beside(root):
    """What the archive ships beside its Lean, unpacked under `root` next to a link to the Lean in use."""
    archive = foundation.current()["archive_path"]
    if not verify_archive(archive)["ok"]:
        raise SystemExit(f"{archive}: not the selected foundation's archive")
    with zipfile.ZipFile(archive) as z:
        if not verify_members(z)["ok"]:
            raise SystemExit(f"{archive}: its files differ from its manifest")
        z.extractall(root, [n for n in z.namelist() if not n.startswith(LEAN_ALONE)])
    (Path(root) / "NATIVE" / "LEAN").symlink_to(n_lean_dir())


def run_all(include_docs=True):
    if verify_n()["part"] != "NATIVE/LEAN":
        return _run_all(n_root(), include_docs)
    if os.environ.get("CASCADE_VERIFY_TIER") != "release" or server_build():
        return {"status": "unavailable", "passed": 0, "total": 0, "failed": [],
                "why": "this source holds the foundation's Lean alone, without its README, tools and documents; these "
                       "checks run in CI's release tier"}
    with tempfile.TemporaryDirectory() as td:
        unpack_beside(td)
        return _run_all(Path(td), include_docs)


def _run_all(source, include_docs):
    comp = compatibility(source)
    if not comp["compatible"]:
        return {"status": "incompatible", "passed": 0, "total": 0, "failed": [], "compatibility": comp,
                "why": "these README checks are N's; the selected foundation does not ship the files they use"}
    d = new_run_dir("nchecks")
    L = n_lean_dir()
    # `-B` stops N's tools WRITING their shipped __pycache__, but Python still READS a cache whose
    # header matches its source.  An empty run-local pycache prefix means the shipped caches are neither read nor
    # written.  This is a Lab workaround; it does not repair N's packaging (F1 stays with the N repair).
    pyc = d / "pycache_prefix"
    pyc.mkdir()
    rows = []
    rows.append({"check": "verify_n_before", "ok": verify_n()["ok"]})

    def go(name, cmd, expect_fail=False, cwd=L, timeout=1800, diag_file=None):
        script = next((a for a in cmd if isinstance(a, str) and a.endswith(".py")), None)
        if script and not (Path(cwd) / script).is_file():         # a missing tool is never a rejected control
            rows.append({"check": name, "expect": "fail" if expect_fail else "pass", "exec_class": "missing_tool",
                         "exit": None, "wall_s": 0, "ok": False, "uses_sorry": False, "crashed": True,
                         "first_error": f"{script} not found in {cwd}", "located_diagnostic": None})
            return {"stdout": "", "stderr": "", "exit": None, "exec_class": "missing_tool"}
        r = run(cmd, cwd=cwd, timeout=timeout)
        preserve(d, name.replace("/", "_"), r)
        sorry = uses_sorry(r["stdout"] + r["stderr"])
        crashed = "Traceback (most recent call last)" in (r["stdout"] + r["stderr"])
        # a crashed tool is not a control that "failed as expected"
        ok = (r["exec_class"] == "nonzero_exit" and not crashed) if expect_fail else (r["exec_class"] == "ok" and not sorry)
        loc = located_error(r["stdout"] + r["stderr"], diag_file) if diag_file else None
        if expect_fail and diag_file and not loc:
            ok = False                                   # nonzero exit without a diagnostic in the control
        rows.append({"check": name, "expect": "fail" if expect_fail else "pass", "exec_class": r["exec_class"],
                     "exit": r["exit"], "wall_s": r["wall_s"], "ok": ok, "uses_sorry": sorry, "crashed": crashed,
                     "first_error": first_error(r["stdout"] + r["stderr"]) if expect_fail else None,
                     "located_diagnostic": loc})
        return r

    tests, controls = readme_checks(source)
    for t in tests:
        go(t, ["lake", "env", "lean", t])
    g = go("ModGraph", ["lake", "env", "lean", "--run", "scripts/ModGraph.lean"])
    graph = d / "graph.tsv"
    graph.write_text(g["stdout"])
    go("check_imports", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "scripts/check_imports.py", str(graph)])
    go("check_books", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "scripts/check_books.py", str(graph)])
    for c in ("NegBookI", "NegBookIRoute"):
        go(f"check_books_neg_{c}", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "scripts/check_books.py", str(graph), "--source", f"controls/{c}.lean"], expect_fail=True)
    go("check_books_neg_NegUntaggedRoute", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "scripts/check_books.py", str(graph), "--source",
                                           "controls/NegUntaggedRoute.lean", "--layer", "technical"], expect_fail=True)
    for c in controls:
        go(f"control_{c}", ["lake", "env", "lean", f"controls/{c}.lean"], expect_fail=True, diag_file=f"controls/{c}.lean")
    if include_docs:
        # The docs/order tools live in the foundation's NATIVE/ tree (tools/ and what they read).
        root = source / "NATIVE"
        go("check_docs", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "tools/check_docs.py", "--examples"], cwd=root)
        go("check_order", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "tools/check_order.py", "--no-lean"], cwd=root)
        go("check_order_plant_book_i", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "tools/check_order.py", "--no-lean", "--plant-book-i",
                                        "LEAN/controls/OrderPlantedBookI.md"], cwd=root, expect_fail=True)
        go("check_order_plant_doc", [sys.executable, "-I", "-B", "-X", f"pycache_prefix={pyc}", "tools/check_order.py", "--no-lean", "--plant-doc",
                                     "Cascade.Answer.Setting=LEAN/controls/OrderPlantedDoc.lean"], cwd=root, expect_fail=True)
    rows.append({"check": "verify_n_after", "ok": verify_n()["ok"]})
    summary = {"foundation": foundation.identity(), "run_dir": str(d), "passed": sum(r["ok"] for r in rows), "total": len(rows),
               "failed": [r["check"] for r in rows if not r["ok"]], "rows": rows,
               "caveat": "Lab smoke of README checks; Lean controls must fail with an error located in the control file (other controls: exit status); not the N closeout"}
    (d / "summary.json").write_text(json.dumps(summary, indent=1))
    return summary
