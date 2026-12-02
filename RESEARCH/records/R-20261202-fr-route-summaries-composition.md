+++
id = "R-20261202-fr-route-summaries-composition"
kind = "opportunity"
status = "open"
targets = ["Book I", "execution"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligations OP-4, SUM-3, CP-3; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Cascade.Standin.glue_interval`, `Cascade.Family.materialize_mem`", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-route-summaries-composition.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:OP-4", "FR:SUM-3", "FR:CP-3"]
related = ["R-20261202-fr-counted-direct-path-conditions", "R-20261202-n-live-i1-extremal-summaries-under-disjunctive"]
+++
# Route summaries: composition across shared ports and constructive witnesses

Route summaries exist: one for a known interior and a threshold summary for an unknown interior (Version N:
`Combined.Summary`, `Cascade.Standin.Summary`). Three things remain open (OP-4's residue).
- **Composition (SUM-3, partly discharged).** Composing port-distance matrices with an exterior agreed with brute force
  on interval interiors, and the Pareto antichain was exact for correlated ones. Both results are Python rival
  experiments, not proofs. In Lean, `Cascade.Standin.glue_interval` is a premise-free identity about edge intervals.
  There is no `glue` operation on stand-ins, so its premise (each side's exclusions already in its upper list) is
  checked nowhere. Wanted: `glue` with a disjointness check, and that the family of a glue is the image of the product.
- **Constructive witnesses (CP-3).** `lift` proves that a witness exists. It does not materialize one for a summary
  connection. For stand-ins, `yesW` / `noW` already return realized completions.
- **Gated summaries** (the register's SUM-4) need same-world witnesses.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-route-summaries-composition.md). Historical source scope and residuals are retained.
