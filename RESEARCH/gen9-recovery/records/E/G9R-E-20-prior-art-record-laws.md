---
id: G9R-E-20
title: Prior-art synthesis for records as a derived marginal (laws L1–L8) and the unbuilt contextual layer
kind: opportunity
status: partially-resolved
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/Repeal_Checkpoints_Definitions01/notes/PRIOR_ART.md:5-72", "work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:80-184"]
recovery_records: [E-60, E-52]
n_evidence: [Cascade.Answer.Field, Cascade.Family.pair_field_strict, Cascade.Decomposition.subset_marginalProduct, Cascade.Decomposition.corr_cross_query, Cascade.Assembly.rect_iff_product, Cascade.Assembly.CyclicMarginals.cyclic, Cascade.Agreement.Separating.marginals_not_joint, Organization.Perspectives.ParityAllowed.pairwise_not_joint, Cascade.Family.restrict, Organization.Incidence.Extensional, Organization.Incidence.EmptyWholes.not_extensional]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/FiniteViews.lean (lead: rejoin closure operator; parity triple)"]
depends_on: [G9R-E-03]
importance: medium
---
## Historical observation (Gen 9)
Prior-art worker (Steward side; several claims marked UNVERIFIED in the note). The two-record separating example is, in the literature, local sections versus marginals (Abramsky–Brandenburger), c-tables versus Codd/or-set tables (Imieliński–Lipski), and a lossy decomposition; every incidence-only structure (Barwise–Seligman classification, formal context, Chu space, per-record Belnap FOUR, default higraph edges) cannot separate it. Recommendation: records are a derived marginal `Rec(F) = {(b,w) | ∃ s ∈ F, s w = b}` of a primitive family `F ⊆ Conf = {s : W → B | ∀ w, s w ∈ cand w}`; distinctions ordered by kernel inclusion; "select witness, restrict bearer" has the shape of an infomorphism. Proposed laws: L1 `Rec` monotone and union-preserving; L2 not meet-preserving; L3 `F ⊆ Pool(Rec F)` with equality iff `F` is a product of its fibres; L4 `Rec` not injective; L5 `Rec (F ∩ Q) ⊆ Rec F`, the marginal at `w₀` commuting with selection when `Q` is local at `w₀`; L6 certain ⇒ possible only for nonempty `F`; L7 refinement-order laws; L8 glued ⇒ compatible, not conversely. Second separating example (possibilistic strong contextuality): three occurrences, two bearers, "same" on two pairwise contexts and "different" on the third. "Do not adopt": incidence as primitive; separability/extensionality of bearers as an axiom; Dempster's rule. End state: L3, L4 and both examples realized in RCD-A1 (`rejoin_spurious`, `pooled_loses_joint`, `contexts_consistent_jointly_inconsistent`); L1, L2, L5–L8 unproved; the per-context family layer unbuilt.

## Present assessment against Version N (2026-12-01)
N independently made the recommended choice: the family is primitive and `Rec` at an occurrence is the answer field of the coordinate question (`Cascade.Answer.Field`). Then: L1 = the monotone and union laws of the field (Book I §4.5); L3 = `Cascade.Decomposition.subset_marginalProduct` with equality iff rectangular (`Cascade.Assembly.rect_iff_product`); L4/L2 = `Cascade.Family.pair_field_strict`, `Cascade.Agreement.Separating.marginals_not_joint`; L5 first half = restriction shrinks fields, second half = projection exactness / trace law (Book I §5.2); L6 = determined requires a member (Book I §2.1); L7 = `Cascade.PriorArt.Partition` and Book I §6.2; L8 = `Cascade.Assembly.CyclicMarginals.cyclic` (the three-context example, with Vorob'ev cited) and `ParityAllowed.pairwise_not_joint`. The lead's `FiniteViews.lean` adds the rejoin closure operator. The "do not adopt extensionality" advice matches N (`Organization.Incidence.EmptyWholes.not_extensional`; bearers are bare tokens). So the laws are established in N or one line from it; the prior-art names differ (N cites Libkin, Vorob'ev, Beeri et al.; not Abramsky–Brandenburger or Imieliński–Lipski).
Not in N: the **contextual layer** — a family given only context by context (a presheaf of local families with no global family assumed). N always starts from a global family and derives marginals; the join-tree chapter (Book I §10.4) is the positive case (running intersection ⇒ local consistency is global).

## Residual question and next discriminator
(i) Bibliographic: decide whether `PRIOR_ART.md` of N should name Abramsky–Brandenburger and Imieliński–Lipski for the marginal/joint results (the Gen 9 note's attributions are marked unverified and must be checked at source first). (ii) Mathematical: for records that arrive as separate contexts, when does a global family exist and is it unique? N's `Cascade.JoinTree` gives existence under running intersection; the converse direction (Vorob'ev: every locally consistent assignment on a scheme glues iff the scheme is acyclic) is not proved in N — a well-posed Lean target.
