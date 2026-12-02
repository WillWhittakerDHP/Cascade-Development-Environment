+++
id = "R-20261201-n-c4-cases-q5-marker"
kind = "obligation"
status = "resolved"
targets = ["Book II"]
sources = ["B3-A01 foundation lock, 2026-12-02, N-r2 commit 1487703e509d: COMMISSIONS/B3-A01/FOUNDATION_LOCK.md and repair/README.md", "N closeout FINDINGS_FOR_ADJUDICATION.md C4, via the CL-04 packet copy INPUTS/N_CLOSEOUT_FINDINGS.md (sha256 f0a21b9e…3c38); closeout return archive identity not supplied to CL-04"]
aliases = ["N-closeout:C4"]
related = ["R-20261202-n-obl-cell-scope"]
disposition = "Resolved for Book III by accepted N-r2 at 1487703e509d. The original finding still describes original N."
+++
# CASES.md Q5 states a marker value the compiled test contradicts

**Accepted disposition.** See the [N-r2 lock](../../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) and [repair evidence](../../COMMISSIONS/B3-A01/repair/README.md). The account below describes the finding on original N.


`BOOK/CASES.md:1280` says the marker is `listed` for `12`; `LEAN/tests/CellScope.lean:52` guards `unclassifiedAlong [(0,[12])]` and passes. False statement in a canonical companion.
