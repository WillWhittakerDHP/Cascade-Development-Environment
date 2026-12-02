+++
id = "R-20261202-fr-pre-grounding-reduction"
kind = "obligation"
status = "resolved"
targets = ["Book I"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation SR-8; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Inquiry.closureRun_sound`, `Inquiry.closureRun_complete`, `Inquiry.sol_split`", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-pre-grounding-reduction.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:SR-8"]
related = ["R-20261202-n-obl-org-sufficiency"]
disposition = "Provided natively in Version N at polar/acyclic scope (Inquiry.closureRun_sound); residual carried by ORG-SUFFICIENCY."
+++
# Pre-grounding dependency reduction with a separate guard

SR-8 asked to drop the constraints, reports or descriptions that cannot interact with the question, with a
separately computed guard for the dropped part, and to prove answer preservation including `noAdmissible`. Version N
provides this for polar questions on acyclic organizations. `Inquiry.closureRun` separates the question's relevance
closure (checked by `sepCheck`, split by `Inquiry.sol_split`) and decides the rest by a separate guard. Every returned
verdict is `semanticAnswer`, including `noAdmissible` (`closureRun_sound`). Residual: other question kinds and automatic
view discovery; see ORG-SUFFICIENCY.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-pre-grounding-reduction.md). Historical source scope and residuals are retained.
