+++
id = "R-20261202-fr-standin-applicability"
kind = "obligation"
status = "open"
targets = ["Book I"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation SI-2; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Cascade.Standin.Outcome` has no inapplicable or malformed case", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-standin-applicability.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:SI-2"]
related = ["R-20261202-b3-pa-a03-unsupplied-meaning-inapplicability-emptiness"]
+++
# Applicability and malformed declarations for route stand-ins

Partly repaired: a stand-in now declines (`unsupported`) when an endpoint is not known present, instead of
answering no. Still current in Version N:
- `Cascade.Standin.Outcome` has no `inapplicable` and no `malformed` case;
- ports ⊆ known-present and named ⊆ known-present ∪ maybe are not checked;
- an out-of-universe edge is reported as `noAdmissible`;
- an empty source list answers no.
Any claim that a stand-in route distinguishes presupposition failure or malformed input depends on these.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-standin-applicability.md). Historical source scope and residuals are retained.
