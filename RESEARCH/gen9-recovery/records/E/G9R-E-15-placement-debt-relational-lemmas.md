---
id: G9R-E-15
title: X-16 placement debt — relational step lemmas belong in Book I: discharged by N's `Cascade.Relational`, but recurs for `Organization.Grain`
kind: amendment-proposal
status: partially-resolved
classification: superseded
books: [I, II]
origin: Governor
origin_date: 2026-11-19
gen9_sources: ["coverage/CROSS_BOOK_MAP.md:142,160", "coverage/BOOK_II_MATRIX.md:492", "coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:56,113"]
recovery_records: [E-41, E-46, E-57]
n_evidence: [Cascade.Relational.push, Cascade.Relational.push_tc_le, Cascade.Relational.push_comp_eq_of_back, Organization.Correspondence.push_comp_eq_of_back_via_graph, Organization.Grain.coarsen, Organization.Grain.Homog, Organization.Grain.comp, Organization.Correspondence.allT]
recovery_lean: []
depends_on: [G9R-E-08]
importance: low
---
## Historical observation (Gen 9)
Steward/Governor (G-2M05, CP02, G-2M07): statements that use only relations and a vertex map lived in Book II and belonged in Book I — `StepSound` (duplicated as `OrderUse.StepRespect`), reflexive-input projection, `StepMaps`/`pathIn_maps`, `DirectRealized`, `ProjStep`, `stepSound_of_projStep`, `projStep_offdiag_unique`. Interface conflicts between the two merged branches: duplicate `img`/`image`, two statements under the name `reach_projects`, different readability domains. A migration with name map was the waiting step; **not discharged**. Gen 9's rule (kept after the repeal): place a result at the earliest book that can state it.

## Present assessment against Version N (2026-12-01)
For maps, N does what the debt asked: push, pull, the back condition, exactness of composition and closure and the zoom theorem are Book I (`Cascade.Relational`, cited in Book I §10), and Book II's module says it uses them "not restated". The Gen 9 declarations themselves are superseded; nothing is owed to them.
The same pattern reappears in N one level up, for relations instead of maps:
- `Organization.Grain` (`coarsen`, `ExT`, `Inh`, `Homog`, `Covers`, `comp`, and their composition laws) imports only Mathlib, mentions no organization, and is cited by no book chapter; `Organization.Correspondence.allT`, `transR`, `CBack` are likewise pure relational algebra placed in Book II §6.
- CascadeLab's own note (`T-CL03-INV-CORR-GRAPH`) records that `push_comp_eq_of_back_via_graph` re-proves Book I's `push_comp_eq_of_back` rather than using it.
Whether this is a debt depends on N's layering policy, which I have not been given; under Gen 9's "earliest book that can state it" rule it would be.

## Residual question and next discriminator
For Owner adjudication, not a repair: should correspondence transport (existential/universal transport, homogeneity, composition, the correspondence back condition) be Book I mathematics beside `Cascade.Relational`, with Book II reading it at organizations — which is also where G9R-E-06 (relational acts) and G9R-E-07 (two orders) would live? Check before proposing: `dir used-by Organization.Grain.coarsen` to see which Book II results would move with it.
