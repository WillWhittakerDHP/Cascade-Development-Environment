+++
id = "R-20261202-fr-summary-round-cap"
kind = "opportunity"
status = "open"
targets = ["Book I", "execution"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation SUM-1; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: capped reach `routeGCap` uses min ℓ n rounds (Combined.Public)"]
aliases = ["FR:SUM-1"]
related = ["R-20261202-fr-counted-direct-path-conditions", "R-20261202-fr-route-summaries-composition"]
+++
# Summary construction rounds capped at min(ℓ, n)

The capped reach of the public path is proved to depend on ℓ only through min ℓ n (Version N, `Combined.Public`).
The summary constructors still run ℓ rounds. The unknown-interior summary's threshold scan also visits every bound up
to ℓmax + 1 per port pair. That min(ℓ, n) rounds suffice for summary construction is unproved (SUM-1).
