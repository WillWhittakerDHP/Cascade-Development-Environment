---
id: G9R-C-09
title: Directness ("nothing in between") is relative to register, grain and grammar — and N's certified coarsenings are a candidate admissible class
kind: conjecture
status: partially-resolved
classification: genuine-opportunity
books: [II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/II/Routes.lean:110-137,234-241", "work/2March04/review/STAGE2_REVIEW.md:83-92", "work/2March05/lean_candidate/CascadeGen9/Books/II/Incidence.lean:444-453,641-665", "work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean:120-129,334-391", "work/2March05/STEWARD_ACCOUNT.md:30-35,71,183-191", "work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean:50-57"]
recovery_records: [C-15, C-28, C-36]
n_evidence: [Organization.Incidence.CoMembership.combined_grammar_imports_adjacency, Cascade.Abstraction.zoom_bounded_false_path, Organization.Redescription.new_grain_not_coarse, Organization.Redescription.Gen.Coarsening, Organization.Redescription.Gen.Coarsening.ans_coarsen, Organization.Redescription.Gen.Section.route_fields_equal, Organization.Redescription.Joint.Atomic.single_not_joint, Organization.Redescription.Gen.PartScope.no_fine_route]
recovery_lean: []
depends_on: [G9R-C-19]
importance: high
---
## Historical observation (Gen 9)
**A definition defeated.** 2March03: `AdjacencyCandidate n s a b := a ≠ b ∧ rel n s a b ∧ ¬ ∃ m ≠ a, b, Route a m ∧ Route m b`.
Counterexample (reviewer R2): on the undirected path `0 — 1 — 2` the step `0 — 1` fails the candidate, because
`0 → 1 → 2` and `2 → 1` route through the end `1`. Corrected reading:
`AdjUnmediated g x y := x ≠ y ∧ g x y ∧ ¬ ∃ m ≠ x, y, RouteVia g {z | z ≠ x ∧ z ≠ y} x m ∧ RouteVia g {…} m y`. Controls:
`prim_mediated` (a primitive step that is mediated), `expansion_adds_intermediate` (register growth adds an
intermediate).

**Unproved claims.** (1) In an undirected grammar `AdjUnmediated` holds exactly for bridge steps. (2) The 2March03 form
fails for almost every step of a symmetric grammar. Missing: a link between "no registered intermediate" and Book I
`Register.RegisterExhaustive`.

**Instability.** `direct_resolves`: a coarse step `a – K`, with fine wholes `S`, `C` merged into `K`, is direct to `S` and
mediated to `C`. `merge_creates_direct`: fine `a → m → b`, merge `m` with `b`, and a direct coarse step appears.
`merge_erases_boundary`; `unmediated_not_stable` (`AdjUnmediated` holds coarsely and fails after a split under a
step-sound map). Finding: no compared reading of "direct" survives both splits and merges.

**Open (Steward).** A grain-relative directness pattern "needs a stated class of admissible splits and merges, which
nothing yet warrants".

**Architectural lemma.** `linked_of_le_connected`: any reading contained in the grammar's steps implies connection, so
"adjacent yet not connected" must live outside the route grammar.

## Present assessment against Version N (2026-12-01)
N defines no adjacency, and says why in the same terms: "Membership is not adjacency" (Book II, opening), and
`Organization.Incidence.CoMembership.combined_grammar_imports_adjacency` — a grammar that counts co-membership as a step
reaches what links do not, because the grammar declares it. That is the architectural lemma, as an example.

The two instabilities are established in N in route-length form. A merge creating a direct step is
`Cascade.Abstraction.zoom_bounded_false_path` (a quotient shortens walks even when it is exact for reachability). A
split resolving a direct step is `Organization.Redescription.new_grain_not_coarse` (the new-grain question is not a
function of the coarse completion).

**The open question has a candidate answer in N.** Gen 9 lacked a warranted class of admissible splits and merges. N
has one: `Organization.Redescription.Gen.Coarsening` (five premises, one executable check) and `Gen.Section` with its
licensing premise. Under any coarsening, `ans_coarsen` preserves every old-grain route question *for every length
bound* `ℓ`, so "a route of length 1 between two old-grain referents" — directness between things both descriptions
name — is stable. `Section.route_fields_equal` gives the same for the fields of the two families, and
`PartScope.no_fine_route` shows the licensing premise cannot be dropped. This is a statement about N's presentations,
not about Gen 9's `OrgAccount`, and it is restricted to referents present at the coarse grain; `direct_resolves` (a new
fine whole) is outside it, as it should be.

`Joint.Atomic.single_not_joint` adds a caution Gen 9 did not have: atomicity of a middle referent is a correlation
between route questions that no single route question sees, so stability of each length-1 question does not make
"which steps are direct" jointly stable.

The bridge claim (1) is, I believe, true by a standard argument: an edge `xy` of a symmetric graph is mediated in the
`AdjUnmediated` sense iff some `x`–`y` path avoids using `x`, `y` as interior points and has an interior point, iff the
edge lies on a cycle, iff it is not a bridge. It is not formalised by Gen 9, by N, or by me.

## Residual question and next discriminator
(1) Lean target: `AdjUnmediated g x y ↔ g x y ∧ x ≠ y ∧ ¬ ReflTransGen (g without the pair {x,y}) x y` for symmetric `g`.
This both proves the bridge claim and restates `AdjUnmediated` without `RouteVia`.
(2) Conjecture: for N's coarsenings, the set of length-1 route questions between coarse referents has equal *joint*
image at both grains exactly when `Joint.JointConservative` holds. If so, "directness pattern" is a corollary of N's
joint conservativity and needs no new definition.
(3) Not addressed by N at all: directness as a relation outside the route grammar (see G9R-C-19).
