---
id: G9R-C-19
title: Rival structures for adjacency as distinct from connection — and N's occurrence incidence as the unexamined second incidence with sides
kind: open-question
status: open
classification: needs-new-construction
books: [II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean:482-758", "work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean:50-57,69-83,182-184", "work/2March08/STEWARD_ACCOUNT.md:34-41,61-66", "work/2March09/STEWARD_ACCOUNT.md:145-156,251-256", "work/2March04/review/STAGE2_REVIEW.md:142-155"]
recovery_records: [C-20, C-36, C-39]
n_evidence: [Organization.Incidence.CoMembership.combined_grammar_imports_adjacency, Organization.Occurrence.img_spanComp, Organization.Occurrence.forget_swap, Organization.Occurrence.all_factor_iff_injective, Organization.Occurrence.SameSite.occurrence_witness_fitting, Organization.Lift.Ex, Organization.Incidence.ShareM, Organization.Correspondence.Seam.seam_relates, Cascade.Standin.interval_needs_independence, Cascade.Standin.presenceInap_iff]
recovery_lean: []
depends_on: [G9R-C-05, G9R-C-18]
importance: high
---
## Historical observation (Gen 9)
Starting point: any reading contained in a route grammar's steps implies connection (`linked_of_le_connected`), so
"adjacent and not connected" needs structure outside the grammar. 2March08 mapped four candidates, each with its exact
extra premise and its failure.

- **A, supplied register.** A relation outside every grammar expresses the row with nothing joined (`register_row`).
  Warrant external.
- **B, second incidence** `inc₂ : M → W → Prop`.
  `SecondShared v w := v ≠ w ∧ (∃ m, inc₂ m v ∧ inc₂ m w) ∧ ¬ Overlap v w` expresses the row. Admitting `inc₂` to the
  grammar turns it into connection (`secondShared_conn_of_passable`) — but grammar-wide, not pair by pair: the non-row
  pair becomes connected too (`passable_not_pairwise`).
- **C, contact primitive.** Under `Overlap ⇒ con`, `con v w ↔ ExtCon v w ∨ Overlap v w` with
  `ExtCon := con ∧ ¬ Overlap`. Contact is blind to a joining link (`con_blind_to_join`).
- **D, feature-gated register.** `Gated J f L := ∀ x y, L x y ↔ J x y ∧ f x y`. `gate_triangle`, `L3_cell`.
  `gated_trivial`: the gate is always satisfiable with the feature equal to the link, so D has content only when
  register and feature are warranted independently. `pooled_gate_not_account`.

**Proposed obligation N1** (never adopted): construct and warrant a second, *interface* incidence at a stated grain and
test `SecondShared` under it. 2March09's verdict: N1 is one rival among several, fits only the "two spaces share a
separating element" case, and needs sidedness. Recommended set: A–D, N1 with sidedness, a metric/locative rival, a
multi-organization co-participation reading, an independently warranted assembly law. Rival B's pattern (contact
becomes connection once passable) had natural instances in the draw. Reviewer gaps (2March04) still open: the
mereological "external connection" reading and "induced adjacency" (some member of one linked to some member of the
other). The Owner rejected the 2March08 findings before adjudication; no rival was selected.

## Present assessment against Version N (2026-12-01)
N selects none either, and says so: "Membership is not adjacency; overlap is not contact" (Book II, opening). But N
contains building blocks for three of the four rivals that Gen 9 did not have, and nobody has put them against this
question.

- **A** is N's supplied link meaning: a request supplies what a connection between two blobs means (Book II §2.4).
- **Induced adjacency** is `Organization.Lift.Ex`, the some-pair lift; N adds that it is one of four inequivalent
  lifts. "External connection" would be `Ex R U V ∧ ¬ ShareM I U V`; not defined in N.
- **B is Chapter 5.** An occurrence structure is a second incidence: occurrences incident to their endpoints. Book II §5
  says so in one sentence — "Relation occurrences and wholes are the same mathematics of incidence, read with and
  without argument positions." Gen 9's `SecondShared v w` is "some occurrence has `v` and `w` as ends, and they do not
  overlap". N proves the composition law Gen 9 lacked (`Organization.Occurrence.img_spanComp`: composing through a
  middle endpoint keeps the witness) and the multiplicity facts (`all_factor_iff_injective`).
- **Sidedness comes with it.** N's occurrences have *ordered* ends (`ends : O → P × P`), and
  `Organization.Occurrence.forget_swap` is the statement that forgetting positions loses orientation. An occurrence
  read as a separating element with a first and a second end is a sided interface. This is the structure 2March09 said
  N1 was missing.
- **D** has an executable relative in `Cascade.Standin.Presence`: edges gated by a world, with
  `interval_needs_independence` showing that correlated presence and gate cannot be reduced to two graphs — the content
  of `pooled_gate_not_account`. `gated_trivial` has no N counterpart (see G9R-C-01).
- **C** has nothing in N.

`passable_not_pairwise` is, in N's vocabulary, the remark that a grammar is chosen once
(`combined_grammar_imports_adjacency`); a pair-local conversion needs a gate on the occurrence, which is D on top of B.

N's seam (`Organization.Correspondence.Seam.seam_relates`) is the other candidate for "share a separating element":
two coarse regions related through a shared fine portion with no fine relation crossing. The Gen 9 draw's caution
applies: belonging to both is not separating.

## Residual question and next discriminator
The construction Gen 9 asked for can now be stated over N without new primitives:
1. Wholes with a membership incidence `I` (Chapter 1) and an occurrence structure `ends : O → W × W` on the same wholes
   (Chapter 5).
2. `Adj v w := v ≠ w ∧ (∃ o, ends o = (v, w) ∨ ends o = (w, v)) ∧ ¬ ShareM I v w`.
3. `Passable : O → Prop` as a gate; connection is the route grammar over passable occurrences and overlaps.

Discriminators, in order of cost: (i) the row `Adj A B ∧ Adj B C ∧ ¬ Adj A C` with nothing connected — immediate;
(ii) pair-local conversion: making one occurrence passable connects its ends and no other pair — check that
`passable_not_pairwise` is avoided; (iii) the automorphism test of G9R-C-18 with positions kept and with positions
forgotten; (iv) stability under N's coarsenings — an occurrence both of whose ends merge becomes a loop
(`Organization.Occurrence.forget_loop` is the neighbouring fact), which is Gen 9's `merge_forgets_register`.
What this construction cannot do is *warrant* an occurrence. In every opened Gen 9 case the warrant was a pair-specific
contact observation or a locative statement (G9R-C-05). So the design question is settled only up to supply.
