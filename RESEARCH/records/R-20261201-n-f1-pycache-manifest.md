+++
id = "R-20261201-n-f1-pycache-manifest"
kind = "obligation"
status = "resolved"
targets = ["Book I", "Book II", "verification"]
sources = ["B3-A01 foundation lock, 2026-12-02, N-r2 commit 1487703e509d: COMMISSIONS/B3-A01/FOUNDATION_LOCK.md and repair/README.md", "N closeout FINDINGS_FOR_ADJUDICATION.md F1, via the CL-04 packet copy INPUTS/N_CLOSEOUT_FINDINGS.md (sha256 f0a21b9e…3c38); closeout return archive identity not supplied to CL-04", "CascadeLab/docs/MATH_RETURN.md O-1 and 'CL-02 additions' (repository commit 7947b53; Lab 1.0.0 manifest 4789a058…)"]
aliases = ["N-closeout:F1", "CL-01:O-1"]
disposition = "Resolved for Book III by accepted N-r2 at 1487703e509d. The original finding still describes original N."
+++
# Running N's documented checks rewrites a manifest-pinned bytecode cache

**Accepted disposition.** See the [N-r2 lock](../../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) and [repair evidence](../../COMMISSIONS/B3-A01/repair/README.md). The account below describes the finding on original N.


After `run_checks.sh` on a fresh extraction, `NATIVE/tools/__pycache__/gen_docs.cpython-313.pyc` changes (373/374 manifest match). Cause: ZIP two-second mtimes make the cache stale; `python3 -I` ignores `PYTHONDONTWRITEBYTECODE`. The rewritten cache unmarshals equal. The claim 'the documented checks leave the shipped identity unchanged' is unwarranted for this archive. CL-02 found `-B` stops writes but not reads; the Lab also passes `-X pycache_prefix=`. That workaround avoids the symptom; it does **not** close F1. Options (closeout): (a) judge identity on the 372 non-cache files; (b) exclude `__pycache__/` in a successor identity; (c) `-B` in a detached harness (hides, not changes).
