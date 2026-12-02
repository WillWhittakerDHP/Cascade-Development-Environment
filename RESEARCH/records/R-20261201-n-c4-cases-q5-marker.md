+++
id = "R-20261201-n-c4-cases-q5-marker"
kind = "obligation"
status = "deferred"
targets = ["Book II"]
sources = ["N closeout FINDINGS_FOR_ADJUDICATION.md C4, via the CL-04 packet copy INPUTS/N_CLOSEOUT_FINDINGS.md (sha256 f0a21b9e…3c38); closeout return archive identity not supplied to CL-04"]
aliases = ["N-closeout:C4"]
related = ["R-20261202-n-obl-cell-scope"]
disposition = "Awaiting the Owner's adjudication in the separate N repair; locked N is unchanged and this register does not authorize a repair."
+++
# CASES.md Q5 states a marker value the compiled test contradicts

`BOOK/CASES.md:1280` says the marker is `listed` for `12`; `LEAN/tests/CellScope.lean:52` guards `unclassifiedAlong [(0,[12])]` and passes. False statement in a canonical companion.
