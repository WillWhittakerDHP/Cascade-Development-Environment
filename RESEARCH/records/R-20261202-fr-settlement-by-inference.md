+++
id = "R-20261202-fr-settlement-by-inference"
kind = "opportunity"
status = "open"
targets = ["Book I", "execution"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligations SR-4 and OP-1.b; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-settlement-by-inference.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:SR-4", "FR:OP-1.b"]
related = ["R-20261201-n-oq-complete-settlement", "R-20261202-fr-direct-path-class-extensions", "R-20261202-n-live-e3-beyond-implication-constraints"]
+++
# Settlement by a counted inference step

A proved step that derives settled literals from world-restricting constraints by inference (for example unit
propagation through implications), with its work counted (SR-4). The same step would admit non-literal premises to the
direct path (OP-1.b). Present settlement (`Reduce.known`, `gEval3`) is sound detected settlement. A separating case is
kernel-checked: two consistent coupled literals entail a gate atom that literal settlement leaves unsettled (register
CV-09). The refinement law covers only strengthening of settled premises. Version N's implication class computes forced
tuples for open structural tuples (live E3, P1); whether that machinery yields gate settlement on the direct path is the
open question.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-settlement-by-inference.md). Historical source scope and residuals are retained.
