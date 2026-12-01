---
id: G9R-B-10
title: One-step participation — modular interventions (P3, P3s, P3E), route robustness, permitted versus realised steps
kind: later-book-intention
status: deferred
classification: later-book
books: [IV]
origin: Governor
origin_date: 2026-11-18
gen9_sources: ["work/1March03/OPENING_ACCOUNT.md:31-115", "work/1March03/review/REVIEW.md:29-112", "work/1March03/STEWARD_ACCOUNT.md:7-28,117-131", "work/1March03/lean_proposed/CascadeGen9/Books/I/OneStep.lean:70-71,122-123,134-135,165-170,214-227", "work/1March04/lean_candidate/CascadeGen9/Books/I/Steps.lean", "work/1March04/deliverables/COMPOSITION_RESULTS.md:27-44"]
recovery_records: [B-26, B-36]
n_evidence: [Cascade.Excursion.Sealed, Cascade.Excursion.route_congr_summary, Cascade.Family.twoSearch_exact_iff, Organization.Lift.ConverseRoute.converse_not_symmetric, Organization.Lift.Ex, Organization.Lift.All]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: [G9R-B-07, G9R-B-17]
importance: medium
---
## Historical observation (Gen 9)
Governor question (queue items 2, 7): what does participation in one step at a grain say? Steward: an account is an ordered relation `r`; `RouteVia r I a b := TransGen (fun x y => r x y ∧ (y = b ∨ y ∈ I)) a b`. `direct_iff_robust : r a b ↔ ∀ I, RouteVia r I a b` (within one account). Interventions need a modularity premise: P3 `ModularIntervention r r' m := ∀ x y, x ≠ m → y ≠ m → (r' x y ↔ r x y)`; step-level P3s; edge-set P3E `∀ x y, ¬E x y → (r' x y ↔ r x y)` (needed for a valve or seal acting on one pipe; P3 ⊊ P3s by example). Routes survive an intervention that preserves their own steps; a route is lost only by blocking (every route passes `m`, `m` has no steps afterwards, none added); of two routes with disjoint intermediates at most one is lost to a modular intervention at one bearer. Direction: "connected" Entailed in three families with direction statuses (E,E,E), (Mixed,Mixed,Excluded), (E,Excluded,Excluded): a connection-only record does not determine direction. Permitted versus realised steps (`realized ≤ permitted`); condition-indexed permission for a pressure-seated seal. Reviewer: D1 definitional; the survival premise on a route's own bearers is "restatement-level". Limits: a hazard touching more than one bearer violates single-bearer P3; temporal order outside. Regression finding (B-36): two earlier inferences silently assumed undirected pipes.

## Present assessment against Version N (2026-12-01)
The grain and direction parts are in N (G9R-B-07; converse is not symmetry). The intervention part is not, and N says so: "No temporal identity, state change, causal law" (Book II, Scope and limits); Book I §16.3. N's nearest structural tools: comparing two step relations with the same inside steps and excursions (`Cascade.Excursion.route_congr_summary`) is a *modularity theorem in disguise* — an intervention confined to the outside that leaves the excursion summary unchanged changes no inside route answer; and monotone questions over an interval of edge sets (`twoSearch_exact_iff`) decide "does a route survive every intervention that removes edges only from E". The permitted/realised pair is N's `possible`/`known` roles of a presentation (Book I §13.1), with the same inequality as a consistency condition.
Placement: an intervention is a relation between two accounts with a locality premise; that is a later-book (interaction/causal) object. I do not classify it as owed by Books I–II.

## Residual question and next discriminator
For the later book: (1) define a modular intervention over N as a pair of step relations `E, E'` agreeing outside an edge set `D`, and prove the two Gen 9 survival laws from N's own theorems: (a) a walk avoiding `D` survives (immediate); (b) for a sealed split with `D` inside the outside part, inside route answers change only if the excursion summary changes (`route_congr_summary` is the contrapositive). (2) The single-bearer/edge-set hierarchy P3 ⊊ P3s ⊊ P3E as choices of `D`. (3) Menger-type statement behind "two independent routes — at most one lost": k internally disjoint routes survive k−1 single-bearer modular interventions; unproved in Gen 9 beyond k = 2. (4) Condition-indexed permission requires a state index (Book III). The lead's `RepeatedChanges.lean` treats sufficiency along sequences of changes and is the natural neighbour.
