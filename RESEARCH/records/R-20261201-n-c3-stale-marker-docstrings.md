+++
id = "R-20261201-n-c3-stale-marker-docstrings"
kind = "obligation"
status = "deferred"
targets = ["Book II"]
sources = ["N closeout FINDINGS_FOR_ADJUDICATION.md C3, via the CL-04 packet copy INPUTS/N_CLOSEOUT_FINDINGS.md (sha256 f0a21b9e…3c38); closeout return archive identity not supplied to CL-04"]
aliases = ["N-closeout:C3"]
related = ["R-20261202-n-obl-cell-scope"]
disposition = "Awaiting the Owner's adjudication in the separate N repair; locked N is unchanged and this register does not authorize a repair."
+++
# Superseded marker wording in Lean docstrings and the generated reference

`LEAN/Organization/CellScope.lean` (lines 39–43, 286–288, 295), `LEAN/Cascade/AskScoped.lean:30–31`, and generated `BOOK/technical/01_answering.md` keep the pre-r4 wording; code behaves as the corrected books say. A fix touches locked Lean source, so it is a successor-identity matter or a recorded erratum.
