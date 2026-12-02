+++
id = "R-20261201-n-oq-admission-cost"
kind = "opportunity"
status = "open"
targets = ["execution"]
sources = ["N archive 023f045e…5e91 (native manifest 554151c1…34d2), NATIVE/BOOK/technical/09_limits_and_open_questions.md §9.4 item 17 (file sha256 89a5894c…02c5)", "Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), entry ADM-3; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261201-n-oq-admission-cost.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["N:tech09:9.4.17", "FR:ADM-3"]
related = ["R-20261202-n-live-c3-organization-validation-cost-all"]
+++
# Polynomial admission on shared containment

A polynomial exact form of `Cascade.Input.checkWF` for the polar, `which` and organization settings (as `Combined.Public.wfC` is for requests and stand-ins) is not provided.

Standing: open question stated in locked N; nothing here is a new result.

CL-05: the stabilization's ADM-3 is the same gap. The established `checkWF` is exponential as defined on DAG organizations (`acyclicCheck` unrolls shared subblobs: 2^(d+1)−1 calls on a ladder, executed). The polynomial `wfC` is proved equal as a Boolean, but the established route and the general core still call `checkWF`.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261201-n-oq-admission-cost.md). Historical source scope and residuals are retained.
