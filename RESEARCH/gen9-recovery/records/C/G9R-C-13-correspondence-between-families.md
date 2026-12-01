---
id: G9R-C-13
title: Correspondence between two families of accounts — field transfer, readability as cofibre constancy, records across the relation
kind: recovered-result
status: resolved-by-recovery
classification: obtainable-from-N
books: [I]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["work/2March05/deliverables/QUEUE_INTAKE_AND_LIVE_STATE.md:38-45", "work/2March05/lean_candidate/CascadeGen9/Books/I/Correspondence.lean:116-135,163-342,374-414,438-440,510-545", "work/2March05/STEWARD_ACCOUNT.md:20-24,79-99", "work/2March05/review/STAGE2_REVIEW.md"]
recovery_records: [C-22, C-23, C-24, C-26]
n_evidence: [Cascade.Answer.Field, Cascade.Family.field_view, Cascade.Agreement.factors_iff, Cascade.Agreement.field_eq_of_image, Cascade.Sufficiency.image_update_iff, Cascade.Sufficiency.recognizes_iff_factor, Cascade.Relational.recognizes_univ_iff_rightSat, Organization.Grain.Homog, Organization.Grain.seam_no_homog, Organization.Correspondence.transR_comp_exact_iff, Cascade.Language.Iso.answer_eq, Cascade.Language.posEx_answer_eq_of_homEquiv]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Transfer.lean (scratch; Part A; one clean run, standard axioms only)"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
Origin: an Owner proposal approved 2026-11-18 (cited in the queue entry; the Owner document is not in the folder).
Two account types `A`, `B` and a relation `Rel : A → B → Prop` that may be partial, one-to-many or many-to-one, its
warrant external. `Covers Rel F G := ∀ a ∈ F, ∃ b ∈ G, Rel a b`; `CoveredBy` symmetric;
`Agree Rel F G φ ψ := ∀ a ∈ F, b ∈ G, Rel a b → (φ a ↔ ψ b)`.

- **`status_of_related`**: `Covers`, `CoveredBy`, `Agree` ⇒ inconsistent, entailed, excluded and mixed all transfer
  both ways. Proof through the span `{(a,b) | F a ∧ G b ∧ Rel a b}`. One-way forms and a countermodel for each missing
  premise (`agreement_without_coverage`, `coverage_without_agreement`, `possible_needs_covers`,
  `entailed_needs_inhabited`).
- **Readability**: `Readable Rel F G q := ∃ Q, Agree Rel F G q Q`;
  `readable_iff_cofiber_constant`: iff `q` is constant on members of `F` sharing a partner in `G`. Under the empty
  relation every question is readable (vacuity).
- **Records**: `image_qualify_comm` (a record and its counterpart commute with taking the image when they agree on
  related pairs). A first "unexpressed record" control used a bijective relation, where the record *is* expressible;
  the correct control needs one coarse account with two fine partners.
- **Two freedoms**: account variation at fixed distinctions (a record removes an account) and distinction variation at
  fixed accounts (one coarse subject, two fine subjects) are separate.

Reviewer: premises of two one-way lemmas were stronger than needed.

## Present assessment against Version N (2026-12-01)
N has no theorem relating two families by a *relation*. Its transfer theorems are along maps: views
(`Cascade.Family.field_view`, `Cascade.Agreement.field_eq_of_image`), isomorphisms and homomorphic equivalences of
interpretations (`Cascade.Language.Iso.answer_eq`, `posEx_answer_eq_of_homEquiv`). Its relational correspondences
(`Organization.Grain`, `Organization.Correspondence`) relate *elements* of two carriers inside one situation, not
situations of two families; `Organization.Grain.Homog` is Gen 9's `Agree` at that level.

The Gen 9 theorem is nevertheless a two-line consequence of N, and N makes it better. In the scratch file, over
`Cascade.Answer.Field` and for **any answer type**:

- `field_eq_of_related : Covers Rel Γ Δ → CoveredBy Rel Γ Δ → AgreeOn Rel Γ Δ q q' → Field Γ q = Field Δ q'`, proved by
  applying `Cascade.Family.field_view` to the two legs of the span. All four Gen 9 statuses are read off the field, so
  this one equation is `status_of_related`.
- `field_sub_of_covers` (forward coverage gives inclusion of fields) and `determined_iff_of_related`.
- `readable_iff_cofiber_constant`, for any inhabited answer type.

Because the answer type is arbitrary, the theorem at `Cascade.Ans` is already the Gen 9 partial-question report theorem
(see G9R-C-16). Gen 9 proved that separately, a day later, with its own machinery.

Records: for a map, N has the exact statement Gen 9 reached for — `Cascade.Sufficiency.image_update_iff`: the image of
the survivors is a function of the retained image iff the evidence is fibre-uniform. "An inexpressible record needs a
split" is the remark that fibre-uniformity can fail only on a fibre with two members. The relational version is not in
N.

The two freedoms are N's architecture: Book I varies the family; Book II §6 treats every redescription as "a relation
between two inputs".

## Residual question and next discriminator
(1) Adoption question, not a mathematical one: whether Book I should state field transfer along a span beside the view
theorem. It is conservative.
(2) Open mathematics: the relational form of `image_update_iff`. Conjecture: for `Rel` and a domain `D`, the image of
`restrict Γ e` under `Rel` is a function of the image of `Γ`, for all `Γ ⊆ D`, iff `e` is constant on each class of
co-participation generated by `Rel` on `D` (members sharing a partner, closed transitively). The transitive closure is
the new point; `Organization.Grain.seam_no_homog` is its one-step shadow.
(3) Vacuity: readability under an empty or non-covering relation. N's `Organization.Grain.Covers` is the guard at
element level; the family-level theorem should carry it in its statement of use.
(4) The warrant of `Rel` stays external in both projects.
