+++
id = "R-20261202-n-obl-org-sufficiency"
kind = "obligation"
status = "open"
targets = ["Book I", "Book II"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry ORG-SUFFICIENCY", "Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), entry SR-1 (reduction fidelity beyond routes); the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "01_FORMAL_OBLIGATIONS.md (sha256 2556cc15…3b20; supplied by the Owner after ChatGPT's PR #6 review (Cascade_Remaining_Research_Register_Originals.zip, 2026-12-02); identity by digest; the commission archives that originally carried it were not supplied)", "Later_Book_Obligations.md, 21 November 2026 (sha256 7dc67680…f5bd; supplied by the Owner after ChatGPT's PR #6 review (Cascade_Remaining_Research_Register_Originals.zip, 2026-12-02); identity by digest; the commission archives that originally carried it were not supplied)", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-n-obl-org-sufficiency.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["N:OBLIGATIONS:ORG-SUFFICIENCY", "FR:SR-1", "FO:O2.4", "LBO:O2-04", "LBO:OC-03"]
related = ["R-20261202-fr-hierarchy-reduction", "R-20261202-fr-pre-grounding-reduction"]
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

CL-05: the stabilization's SR-1 is this contract restricted to the reductions of further supply kinds: Admissible ⇒ (Sem_k ⇔ Sem(R_k)), proved then for gated existential links only. The generic sufficient-view theorem (`Cascade.Family.field_view`) is active in N, and no non-route reduction is built.

CL-05 (phase 4): LBO OC-03 (preserve accurate locality and global consistency) is this contract. Its discriminator is kept: a remote inconsistent constraint must produce `noAdmissible` even when a local reduced computation remains satisfiable, and a cross-system correlation may change a local answer. N's §3 table groups OC-03 with OC-01–OC-04 without placing it individually.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-n-obl-org-sufficiency.md). Historical source scope and residuals are retained.
