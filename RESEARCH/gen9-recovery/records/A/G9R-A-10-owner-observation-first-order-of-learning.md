---
id: G9R-A-10
title: Owner intention: observation-first inquiry; later-book evidence for earlier-book claims without a circle
kind: later-book-intention
status: partially-resolved
classification: genuine-opportunity
books: [I, II, III, IV]
origin: Owner
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest07/basis/OWNER_DIRECTION.md:11-27", "series/MathTest/MathTest07/WORKED_ACCOUNT.md:28-61", "series/MathTest/MathTest07/STEWARD_ACCOUNT.md:15-33,252-274", "series/MathTest/MathTest07/MathTest07.lean:38-61"]
recovery_records: [G01, G02, G08]
n_evidence: [Cascade.Observation.Resolves, Cascade.Observation.restates_iff_coarsest, Inquiry.field_iff_cond, Cascade.inquire, Cascade.Family.restrict, Cascade.Supply.shadow, Cascade.Supply.admit_new_not_commuting]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/NecessaryObservations.lean"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
Owner (2026-11-16), key sentences: Book II "has mathematics for reasoning from an organization once we have specified the bearers, memberships, and connections. An inspection often starts with those very things in question." "State change can establish organization and refine bearers." "Organization can establish membership or role. State and history can give us evidence of connection, continuity, or change. Physical interaction can tell us which parts actually participate and by what mechanism." "The order in which an inspector learns things and the order in which mathematical definitions depend on one another can differ. A later-book result about a response over time can supply evidence for an earlier-book claim about organization or reference. We still need to be able to trace the justification without a circle." "If the tests produce stable mathematics, we may ask Fable to rewrite Book I."
Steward (MathTest07): a seven-layer account in which each layer is defined only from earlier ones: observation events; anchors and a registration map; candidates (organization, response laws, readings of older records); for each event an outcome map *computed from the candidate*; the family as the fibre of the observed outcomes; questions with status, applicability first; a next test determines a question iff its outcome record does. Acyclicity rule, forced by a reviewer who found violations: "no outcome map used to infer an answer is defined as that answer". Five premise kinds accounted for every exclusion: registration grain, response or operating law, closure, stage match, non-coincidence.

## Present assessment against Version N (2026-12-01)
N keeps the family-first definition and says so ("A family is declared; nothing in this book constructs a family from physical evidence", Book I §2.4). Within that, the Owner's two directions of reasoning exist: observation to surviving alternatives is restriction (`Cascade.Family.restrict`, `Inquiry.field_iff_cond`); surviving alternatives to a discriminating observation is `Cascade.inquire` with split / reduce / resolve, and N proves that a ranking by answers left cannot tell an informative observation from one that restates the question (`Cascade.Observation.restates_iff_coarsest`). The reviewer's acyclicity rule is the semantic content of that theorem: an outcome map equal to the answer is a restating observation. The order-of-learning point has an N form too: evidence in new vocabulary acts on old questions as its shadow and cannot be moved before the expansion that introduces the vocabulary (`Cascade.Supply.shadow`, `admit_new_not_commuting`).
Not in N: candidates that carry response laws so that outcome maps are computed, the five premise kinds as a typed classification of supply, and any statement that a later-book result may be used as evidence for an earlier-book claim with the dependency traced. The Owner's non-circularity requirement is not discharged by N; it becomes concrete only when Book III/IV vocabularies exist.

## Residual question and next discriminator
Statement to carry into Books III/IV: when a later book adds vocabulary by an expansion `Γ′ → Γ` with trace `τ`, evidence stated in the later vocabulary restricts earlier-book questions exactly through `Cascade.Supply.shadow`. "Without a circle" is then checkable: the later book's definition of its outcome maps must not mention the earlier question (not be a restating observation of it on `Γ′`). Lean target once a Book III expansion exists: `Restates Γ′ outcome (q ∘ τ)` fails for every outcome map the book defines structurally.
Owner decision still his: whether Book I's opening should be rewritten around events and induced families. N's adoption is the present answer; the Owner's direction said "may".
