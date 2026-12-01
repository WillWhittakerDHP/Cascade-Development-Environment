---
id: G9R-A-19
title: Owner directive: tell a rebuilt later-book result from one preserved by an added definition (backward check)
kind: obligation
status: open
classification: genuine-obligation
books: placement-open
origin: Owner
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest09/authority/OWNER_DIRECTION.md:5-21", "series/MathTest/MathTest09/BACKWARD_CHECK.md:1-24", "series/MathTest/MathTest09/STEWARD_ACCOUNT.md:145-160", "series/MathTest/MathTest08/METHOD.md:39-48,109-138", "commissions/MathTest04/basis/MathTest03_TEST_REJECTION.md:5-25"]
recovery_records: [I01, I09, H11, B04]
n_evidence: [Cascade.Observation.restates_iff_coarsest, Cascade.Supply.conservative_iff, Cascade.Family.expand_all_questions_iff, Cascade.Support.recorded_iff_support]
recovery_lean: []
depends_on: [G9R-A-06]
importance: high
---
## Historical observation (Gen 9)
Owner (2026-11-16): "When can two observations support joining through one physical bearer even though neither observation identifies that bearer on its own? … Distinguish two records locating their subjects in the same place, two records concerning one physical bearer, and two records concerning distinct bearers connected by an independently warranted relation. Show what each licenses in the downstream proof." "A new entry point that hands the old theorem a ready-made shared bearer or registration map does not do this work." "If we have to concoct a convenient definition to make the old proof go through, that is a finding. Show me the first place we're tempted to do it." "An abbreviation is fine when it packages structure we have already earned. Any substantive new definition needs a mathematical job we can justify independently of preserving the old proof." "Carry forward a way to tell when a later-book result has genuinely been rebuilt from earlier foundations and when a definition has been added to preserve it. … The old mathematics is allowed to change."
Earlier, on MathTest03: "I don't reject the findings of MathTest03. I reject the test" (Owner); the Governor's analysis named the pattern: solve inside a supplied model, attach a downstream implication, and treat a check of it as evidence the case was modelled; a reviewer found that where the key is universally quantified "the hypothesis already is the conclusion".
Steward and reviewer (MathTest09) returned a procedure, used once: classify each consequential premise as reconstruction, justified abbreviation, hidden assumption, evidential premise, stipulated interpretation or gap; tests: conclusion-domain match; idle-theorem test (re-prove without the imported theorem); de-identification (give each observation its own copy of every shared field and count the equalities that must be added back); instance test; relocation flag (a premise equivalent to a hypothesis of the later theorem by a trivial iff is relocated, not reconstructed); ∀∃ versus ∃∀; deletion and grain collapse; after repair, a named-subject test and a list of declined de-identifications with countermodels. Where to try next: stitching with blocks defined from subjects; composites with a stated middle; forced walks with ≥ 2 internal places; combining records over a key.

## Present assessment against Version N (2026-12-01)
This is an Owner directive of method, addressed to all later books, and N neither carries nor contradicts it; the Version 7 Project Instructions §4.3 contain its general form (audit whether a premise or domain could supply the disputed answer; a reviewer answers before seeing the candidate). The specific tests of the MathTest09 procedure are not in the Instructions and are at risk of being lost.
N offers three exact tools that make parts of the check mechanical rather than a matter of judgment. (1) A definition that supplies the answer is, as an observation, one that restates the question (`Cascade.Observation.restates_iff_coarsest`). (2) A new definition that "changes no earlier answer" is a conservative act, and conservativity over every old question is equivalent to coverage (`Cascade.Supply.conservative_iff`, `Family.expand_all_questions_iff`); a definition added to preserve a proof typically fails coverage (it deletes the realizations where the junction is two bearers). (3) Whether a conclusion rests on the added item is a support question (`Support.recorded_iff_support`).
The Owner's three-way distinction (same place / one bearer / distinct bearers with a warranted relation) and what each licenses is answered in G9R-A-06 and G9R-A-20.

## Residual question and next discriminator
Owed: when Book III or later is built on N, apply the check to each result that reuses a Book I–II theorem, and record the classification. Concrete form using N: for each definition `D` introduced by the later book, exhibit the expansion it induces on the earlier family and prove `Cascade.Supply.Conservative` for it, or record it as restricting together with the realizations it removes. A restricting definition is the Owner's "finding".
Untested parts of the Gen 9 procedure: reopening and tracing dependents when a later book exposes a gap (designed only); two independent encoders per side.
