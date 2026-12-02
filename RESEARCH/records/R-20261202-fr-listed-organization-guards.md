+++
id = "R-20261202-fr-listed-organization-guards"
kind = "obligation"
status = "open"
targets = ["Book I"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation SI-4; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Cascade.Alternatives.runF`, `Cascade.Alternatives.runF_sound`"]
aliases = ["FR:SI-4"]
related = ["R-20261202-n-obl-org-varying"]
+++
# Listed alternative organizations: port count and total budget

Repaired after critique: the port guard covers the question, every law body and every constraint, every alternative
must contain the declared ports, and refusals combine with a precedence independent of list order. Still current in
Version N (`Cascade.Alternatives.runF`): the port count `k` is a declaration passed with the call, not a field of the
stand-in, and the budget is per alternative, so total work is bounded only by the sum. There is no total or
alternative-count budget.
