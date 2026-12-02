+++
id = "R-20261202-n-obl-org-sufficiency"
kind = "obligation"
status = "open"
targets = ["Book I", "Book II"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry ORG-SUFFICIENCY"]
aliases = ["N:OBLIGATIONS:ORG-SUFFICIENCY"]
+++
# Question-relative views with construction, global guard and total cost (N obligation ORG-SUFFICIENCY)

**Original row:** N `OBLIGATIONS.md` `ORG-SUFFICIENCY` · Question-relative views with construction, global guard and total cost (F).

*Originals:* FO O2.4a/b; LBO O2-04; ADD (local views). *Contract.*  A reduced evaluator states its view, constructs and checks it, keeps a global consistency guard, and is
proved equal to the semantic verdict; any efficiency claim counts construction and checking. *Status.*  Proved in several families: separated components with a global guard (`Inquiry.sol_split`,
`closureRun_sound`); amalgamation and field locality characterized (`fieldEq_iff_amalg`) and derived for cuts, trees
(`Tree.fieldEq_cut`) and splits with the global guard (`Split.askLocal_sound`; `LocalCases.Remote`: a remote
inconsistency gives *no admissible situation*); joint images vs marginals (`image_eq_iff_fields`). *Residual:* automatic
view discovery beyond these classes; end-to-end counted cost (LIVE L-E2).

Standing: carried from N's detached working register (not native mathematics); every status is that of the Version N candidate. Older originals named here (FO, LBO, FR, OQ, BB, ADD) were not supplied with N.
