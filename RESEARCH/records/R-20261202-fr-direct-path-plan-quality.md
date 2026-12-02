+++
id = "R-20261202-fr-direct-path-plan-quality"
kind = "opportunity"
status = "open"
targets = ["Book I", "execution"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligations OP-6.a and OP-6.c (from OP-6); the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-direct-path-plan-quality.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:OP-6.a", "FR:OP-6.c"]
related = ["R-20261202-fr-counted-direct-path-conditions", "R-20261202-n-live-e3-beyond-implication-constraints"]
+++
# Certificate tightness and a sub-exponential plan for non-unate gates

- **OP-6.a:** certificates on the direct path carry measured slack (the register reports about 2.3× at k = 6 and
  1.3× at k = 120, executed). There is no tightness theorem.
- **OP-6.c:** a sub-exponential plan for non-unate gates. The unate eligibility check is sound and not complete
  (register CV-10). Version N's boundary result (`Cascade.Language.Boundary.crossing_no_decider`: mixed-polarity
  correlations have no decider at the constructed extremes) bounds what an extremes-based plan can do. It does not settle
  other plans.
The mask limit (OP-6.b) is a condition of use, recorded with the counted-path conditions.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-direct-path-plan-quality.md). Historical source scope and residuals are retained.
