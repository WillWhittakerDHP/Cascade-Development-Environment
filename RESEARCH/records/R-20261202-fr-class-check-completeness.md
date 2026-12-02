+++
id = "R-20261202-fr-class-check-completeness"
kind = "idea"
status = "open"
targets = ["Book I"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation OP-1.f; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Ops.classB_sound`", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-class-check-completeness.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:OP-1.f"]
related = ["R-20261201-n-oq-complete-settlement", "R-20261202-fr-direct-path-class-extensions"]
+++
# Is the direct path's class check complete?

Only soundness of `classB` is proved (`Ops.classB_sound`). Completeness relative to `ClassOK` is neither proved nor
refuted. Across the repertoire, syntactic checkers are sound and not complete (the register's CV-09, CV-10). A
discriminator would be a request in `ClassOK` that `classB` refuses (refuting completeness), or a proof that none
exists. Related: N's complete-settlement question (settlement is propositional validity).

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-class-check-completeness.md). Historical source scope and residuals are retained.
