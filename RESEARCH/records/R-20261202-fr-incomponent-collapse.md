+++
id = "R-20261202-fr-incomponent-collapse"
kind = "idea"
status = "open"
targets = ["Book I", "Book II"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligation XW-7; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Cascade.inComponent_coarsen`"]
aliases = ["FR:XW-7"]
related = ["R-20261202-n-obl-org-varying"]
+++
# Component membership when a coarsening merges all components

`Cascade.inComponent_coarsen` (Version N) transports component membership along a relabelling of components only
when the whole stays partitioned under both labellings. When the coarsening merges every component, the whole is no
longer partitioned, and the transport needs a different contract (XW-7). Nothing states it.
