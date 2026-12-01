---
id: G9R-C-10
title: Routes in the two-sorted incidence grammar are exactly routes of the co-membership and overlap projections; the relation ledger
kind: recovered-result
status: partially-resolved
classification: conservative-extension
books: [II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/II/Incidence.lean:11-28,121-131,146-209,212-299,553-627,686-816", "work/2March05/lean_candidate/CascadeGen9/Books/I/Reach.lean:284-381", "work/2March05/closeout/RELATION_LEDGER.md:12-52"]
recovery_records: [C-16, C-17]
n_evidence: [Organization.Incidence.ShareM, Organization.Incidence.ShareW, Organization.Incidence.shareM_tc_equivalence, Organization.Incidence.OverlapChain.closure_adds, Organization.Incidence.istar_eq_iff_nestClosed, Organization.Incidence.Nesting.empty_shared_sub, Organization.Incidence.Nesting.overlap_without_sharedSub, Organization.Incidence.CoMembership.same_incidence_different_links, Organization.Incidence.CoMembership.combined_grammar_imports_adjacency, Organization.Language.incInterp, Organization.Language.IncHom.shareM]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
`OrgAccount M W` had membership `mem : M → W → Prop`, immediate subwhole `sub`, and three kinds of ordered primitive
link. Three route grammars on `M ⊕ W`: `inc` (membership as an undirected two-sorted step), `links`, `nest`.

Projection theorems (Book I `Reach`, generic in an incidence `I`):
- `route_inl_inl_iff : Route (incStep I) (inl a) (inl b) ↔ Route (CoIn I) a b`
- `route_inr_inr_iff : Route (incStep I) (inr x) (inr y) ↔ Route (ShareIn I) x y`
- `route_inl_inr_iff : Route (incStep I) (inl a) (inr y) ↔ ∃ b, ReflTransGen (CoIn I) a b ∧ I b y`

Book II uses: `members_route_iff`, `wholes_route_iff`, `coMem_iff_two_step`, `not_inc_members`, `not_inc_wholes`.
The module noted that this incidence is part–whole membership and *not* the deferred interface incidence.

Relation ledger (2March05). Collapses by definition: containment = membership flipped; "adjacent by shared member" =
overlap; "adjacent by co-membership" = co-membership. Under `NestClosed` immediate and inherited membership,
co-membership and overlap coincide. A matrix account `Z` (members a–h, wholes W1–W7) witnesses every independence:
co-members unlinked; linked non-co-members; overlapping wholes disconnected in the whole-link grammar; disjoint wholes
linked; connected but not directly. The pair (grammar, reading) decides each cell. Reviewer R1: no theorem compares the
link grammar with the incidence grammar. `route_inl_inr_iff` has no consumer.

## Present assessment against Version N (2026-12-01)
N's Chapter 1 is this material's direct descendant, with other names. `Organization.Incidence.ShareM` is overlap,
`ShareW` is co-membership. The ledger's nesting facts are `istar_eq_iff_nestClosed`, `Nesting.empty_shared_sub`,
`Nesting.overlap_without_sharedSub`. The independence of links from incidence is
`CoMembership.same_incidence_different_links`. N goes further than Gen 9 on extension versus identity, the polarity
closure, and incidences as interpretations (`Organization.Language.incInterp`, `IncHom.shareM`).

What N does not contain is the two-sorted route. N *defines* "connected through a chain of overlaps" as
`Relation.TransGen (ShareM I)` and proves it an equivalence on inhabited wholes (`shareM_tc_equivalence`). It never
states that this is connectivity of the bipartite incidence graph on `M ⊕ W`, although `incInterp` already lives on
`M ⊕ W`. The Gen 9 theorems say the two agree, for wholes, for members, and across sorts. They change no N answer;
they justify N's definition and give the mixed-sort case N has no name for ("this participant is connected to that
whole").

The ledger's five independences are only partly in N: N has the co-membership/link pair in one small example and has no
whole-to-whole or member-to-whole links at all, since Book II reads edges only between blobs of a higraph.

## Residual question and next discriminator
(1) Port, over N's names: with `step : M ⊕ W → M ⊕ W → Prop` the symmetrised incidence,
`ReflTransGen step (inr w) (inr w') ↔ ReflTransGen (ShareM I) w w'` restricted to inhabited `w` (the Gen 9 statement
uses reflexive closure, N's uses `TransGen` on inhabited wholes — the reflexivity conventions differ and must be
reconciled; an empty whole reaches itself reflexively and overlaps nothing). The Gen 9 proof is in the rebuilt tree
(`(Gen 9 final Lean tree, see evidence/GEN9_FINAL_TREE.md)/CascadeGen9/Books/I/Reach.lean`).
(2) Reviewer R1 stands: when does a route in a link grammar imply, or follow from, a route in the incidence grammar?
Gen 9's `LinkWithinWhole` / `LinkFromCoMem` are the two obvious patterns; neither has an N counterpart.
(3) A consumer for the mixed-sort theorem: "is this bearer in the same overlap component as that whole" is a
constituency-like question N answers only through a hierarchy.
