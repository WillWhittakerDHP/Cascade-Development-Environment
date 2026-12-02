+++
id = "R-20261201-n-c3-stale-marker-docstrings"
kind = "obligation"
status = "resolved"
targets = ["Book II"]
sources = ["B3-A01 foundation lock, 2026-12-02, N-r2 commit 1487703e509d: COMMISSIONS/B3-A01/FOUNDATION_LOCK.md and repair/README.md", "N closeout FINDINGS_FOR_ADJUDICATION.md C3, via the CL-04 packet copy INPUTS/N_CLOSEOUT_FINDINGS.md (sha256 f0a21b9e…3c38); closeout return archive identity not supplied to CL-04"]
aliases = ["N-closeout:C3"]
related = ["R-20261202-n-obl-cell-scope"]
disposition = "Resolved for Book III by accepted N-r2 at 1487703e509d. The original finding still describes original N."
+++
# Superseded marker wording in Lean docstrings and the generated reference

**Accepted disposition.** See the [N-r2 lock](../../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) and [repair evidence](../../COMMISSIONS/B3-A01/repair/README.md). The account below describes the finding on original N.


`LEAN/Organization/CellScope.lean` (lines 39–43, 286–288, 295), `LEAN/Cascade/AskScoped.lean:30–31`, and generated `BOOK/technical/01_answering.md` keep the pre-r4 wording; code behaves as the corrected books say. A fix touches locked Lean source, so it is a successor-identity matter or a recorded erratum.
