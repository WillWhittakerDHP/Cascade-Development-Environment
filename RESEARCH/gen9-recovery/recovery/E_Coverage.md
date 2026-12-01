# E — Coverage, cross-book map, checkpoints, and the Repeal_Checkpoints_Definitions01 definition work

All paths are relative to `/home/claude/gen9`. Dates are 2026.

## Coverage note

**Read in full**
- `coverage/BOOK_I_MATRIX.md`, `coverage/BOOK_II_MATRIX.md`, `coverage/CROSS_BOOK_MAP.md`, `coverage/CHAINS.md`, `coverage/INDEX.md`
- `coverage/checkpoints/` — all four files (CP-B2-01 candidate; CP-B1-02/CP-B2-02 joint candidate, row dispositions, Governor account)
- `work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md`; `commissions/InferenceCoverageSystem01/authority/OWNER_DIRECTION.md`
- `commissions/Repeal_Checkpoints_Definitions01/`: `COMMISSION.md`, `OWNER_DIRECTIVE.md`, `basis/prepared/*`, `basis/REFERENCE_INVENTORY.md`, `basis/evidence/CP03_GOVERNOR_ACCOUNT_historical.md`, `basis/CURRENT_from_2March09_packet.md`, `basis/source/Orders.lean` §§1–7
- `work/Repeal_Checkpoints_Definitions01/`: `impact/IMPACT_MAP.md`, `review/STAGE2_REVIEW_RCD-E1.md`, `review/STAGE2_REVIEW_RCD-E2.md`, `lean/Accounts_RCD-A1.lean`, `notes/*`, `freeze/*`
- `governing/Gen9_Mathematical_Formulation_Routine.md`; `commissions/InferenceSourceDependencyAmendment/authority/OWNER_DIRECTION.md`

**Sampled**
- `basis/Gen9_Hypothesis_Intake.md`: entries O–S read; D–N are the same text as queue items 30–40, read there.
- `work/InferenceCoverageSystem01/review/STAGE2_REVIEW.md`, `REREVIEW.md`, `GOVERNANCE_REVIEW.md`: outlines plus §1 residual and §2.1. Their mathematical content is already integrated into the matrix rows.
- `basis/source/book_i/Distinctions.lean` and `basis/source/OrderUse.lean`: declaration lists and the statements cited below.
- Outside my portion, for exact statements only: `work/2March07/.../Applicability.lean`, `Applicable.lean`; `work/2March05/.../Redescription.lean`; `work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md`.
- `commissions/GovernanceAmendments_2026-11-19/GOVERNOR_ACCOUNT.md` (first half).

**Skipped, with reason**
- Draw ledgers and originals (`work/Repeal_Checkpoints_Definitions01/draw/*`) and `review/STAGE1_ANSWERS_RCD-E*.md`: case narratives and exposure records, excluded by the brief.
- `placement/*.diff`, manifests, `consumers.json`, `INSPECT_OUT*.txt`, build logs: mechanics. I read only the build-log tail and the `Books_I_entry.diff`.
- `basis/source/reference/Cascade.lean` (3 MB inherited reference), `basis/governing/*` copies.
- `governing/Gen9_Inference_Coverage_and_Cross_Book_Reopening.md`: outline only; it is process, with no mathematical findings of its own.
- `sources/shared/GENERALIZATION_PROCEDURE.md`: grep and the domain table only. It is method; it records no theorem, conjecture or counterexample. The one reusable item is noted in record E-68.

**Things I could not find**
- No `STEWARD_ACCOUNT.md` for Repeal_Checkpoints_Definitions01 exists in the folder. The end state of that work is reconstructed from the Lean, the freezes, the two stage-2 reviews and the impact map.
- The CP02 reviewer probes `Stage2Probe.exists_dReading_fixed_iff`, `constancy_not_necessary` and `closed_pullback` are cited by the matrices but their Lean is not in the folder.

**Status conventions.** "Governor-fixed" means the row text was fixed by the external Governor's CP02 / 1March09 / 2March07 assessments on 11-19. Nothing in Gen9 was ever seated, released or enacted in the register (T-0000). The whole coverage system was repealed by the Owner on 11-19; the rows survive as historical records of open mathematics only.

---

## Part 1 — Book I matrix rows that were open, conditional, partial or debts

### E-01. r6 baseline never received its own assessment (B1-R00)
- kind: limitation
- origin: Steward (seed 11-18); Governor confirmed unresolved 11-19
- sources: coverage/BOOK_I_MATRIX.md:58-65, 367; coverage/checkpoints/CP-B1-02_CP-B2-02_GOVERNOR_ACCOUNT.md:17
- books: I
- statement: The 1March05 "r6" Book I tree (candidate families, coverage, agreement `S_a = S_b`, exclusion, sameness, scoped laws, record operations; 1,246 constants) is the base under every later row, but no Governor ruling on 1March04/05 was ever held. Statements were usable "at their exact identity" only through rulings that cite them (e.g. `transfer_of_attributedOn_scoped`, the `Agreement` results).
- evidence/status at Gen 9 end: unresolved standing; the mathematics itself was never reopened.
- why it may matter: any Version N evaluation should treat r6 results as checked Lean with no independent scientific assessment.
- importance: low

### E-02. Expansion preserves verdicts under a closed-world premise: sufficient only; relational form unbridged (B1-R05)
- kind: dependency-unestablished
- origin: Steward row; Governor qualification 11-19
- sources: coverage/BOOK_I_MATRIX.md:115-122, 369; basis/source/Orders.lean:359-362, 416-431 (under commissions/Repeal_Checkpoints_Definitions01/)
- books: I
- statement: `Revision.expansion_reopens` shows that adding alternatives to a family or register can reopen a settled answer. `expansion_preserves_of_closed` gives preservation under a closed-world premise. That premise is sufficient, not necessary (the prose once said necessary). A candidate relational form exists in `Orders`: `entailed_backward` — if `∀ s t, R s t → φ' t → φ s` and `TotalOn R F`, then `Entailed (img R F) φ' → Entailed F φ`; and `roundtrip_eq_iff` — `img (conv R) (img R F) = F ↔ TotalOn R F ∧ ∀ s s' t, F s → R s t → R s' t → F s'`. No theorem connects these to the `Revision` declarations.
- evidence/status at Gen 9 end: both sides proved in Lean separately; the bridge is "read, unchecked". Necessity is open. The trigger named is "any non-embedding expansion".
- why it may matter: a single relational statement of when expansion is harmless would subsume the closed-world lemma and connect revision to correspondence.
- importance: medium

### E-03. Finite support of entailment on decreasing chains: never exercised on real material (B1-R07)
- kind: limitation
- origin: Steward (1March06); Governor ruling records the limit
- sources: coverage/BOOK_I_MATRIX.md:136-145
- books: I (downstream III: accumulating records)
- statement: For a decreasing chain of families `F₀ ⊇ F₁ ⊇ …` with limit `⋂ Fₙ`, an entailment at the limit need not hold at any finite stage (`adverse_limit`, `adverse_no_finite_stage`, `adverse_rivals_infinite`): entailment is not Scott-open in general. Sufficient conditions for a finite witnessing stage: finitely many rivals (`finite_stage_of_finite_rivals`), a finite account space (`finite_stage_of_finite`), or stabilization (`finite_stage_of_stabilizes`).
- evidence/status at Gen 9 end: proved in Lean (1March06 `Revision`); "conditionally established at formal scope"; no populated application.
- why it may matter: this is the natural Book I input to Book III accumulating observations; the proposed smallest test was a drawn record with an accumulating observation chain.
- importance: medium

### E-04. Minimal settling options: uniqueness conditions formal only; one control degenerate (B1-R09, R10)
- kind: limitation
- origin: Steward; Governor (G-1M07) qualification
- sources: coverage/BOOK_I_MATRIX.md:157-176, 371-372
- books: I
- statement: With the readout class fixed before the query, `settles_iff_separates`; a minimal settling set exists in a finite setup (`exists_minimal`); minima can be incomparable (`incomparable_minimal_options`, but that control uses duplicated instruments — the non-degenerate example is `Population.probe_options`); uniqueness holds under intersection-closure or a necessary readout (`minimal_unique_of_inter_closed`, `necessary_unique_minimal`), which are sufficient conditions only; `pair_settles_neither_alone` gives joint sufficiency. Obstruction: `no_option_of_indistinguishable`. One performability control uses a query indicator; the genuine one is `probe_obstruction`.
- evidence/status at Gen 9 end: proved in Lean; uniqueness never applied to drawn material; performability stays a separate premise (cost, access and time are left to later books).
- why it may matter: the X-04 adequacy test was told not to presuppose a unique least repair precisely because of `incomparable_minimal_options`.
- importance: low

### E-05. Register growth needs an explicit injective correspondence; merges are outside scope (B1-R13, B1-R26)
- kind: limitation
- origin: Steward; Governor 11-19
- sources: coverage/BOOK_I_MATRIX.md:200-207, 338-342, 375, 386
- books: I
- statement: Listed answers and exclusions survive register growth along an explicit injective correspondence `j` (`listed_survives_growth`, `excluded_survives_growth`, `growth_names_unlisted`); silent substitution breaks them (`silent_substitution_breaks`). Not covered: non-injective correspondences (two register entries discovered to be one bearer), and one record carrying conflicting provenance labels. Many-to-one correspondence of *accounts* (B1-R28) was later represented, but an account relation is not a register correspondence (`same_name_not_same_subject`).
- evidence/status at Gen 9 end: injective case proved; merge case never constructed. The CP03 Governor account marked the provenance trigger "fired for review" on one drawn record.
- why it may matter: identity discovered later is a real pattern; no Gen9 theorem handles it.
- importance: medium

### E-06. Coarse attribution as a consumable premise; never consumed by Book II (B1-R14)
- kind: dependency-unestablished
- origin: Steward; Governor 11-19
- sources: coverage/BOOK_I_MATRIX.md:209-223, 376; coverage/CROSS_BOOK_MAP.md:18; basis/source/Orders.lean:487-495
- books: I → II
- statement: For a grain *function* `π : Cand → K`, `coarse_attributedOn_iff`: the occurrence is attributed to whole `A` at the coarse grain iff the family is inhabited, the occurrence is covered, and its alternatives lie in the fiber of `A`. `coarse_transfer`, `two_stage_iff`, `whole_settled_parts_open`. `Orders.pushF_eq_img : Coarse.pushF π F = img (pushRel π) F` (by `rfl`) and `pushF_qualify_comm` place the coarse push as a relational image.
- evidence/status at Gen 9 end: proved; conditional on a justified function grain map. `Coarse` and `Evidence` were never consumed as premises in Book II. Per the impact map, no Book II or case module uses `Attribution` or `Coarse` at all.
- why it may matter: Book II organization and Book I attribution were built as independent structures; their join is unbuilt (see E-45).
- importance: high

### E-07. Exclusive attribution among overlapping wholes not constructed (B1-R15)
- kind: open-question
- origin: Steward; 1March06 ruling limits
- sources: coverage/BOOK_I_MATRIX.md:225-232, 377
- books: I, II
- statement: `no_function_represents_overlap`: when wholes overlap, attribution to a whole cannot be expressed through a grain function; `WithinOn R` handles a membership relation `R` without exclusivity. A relational coarse setting with *exclusive* attribution (the occurrence belongs to this whole and not that overlapping one) was not built. Also unexamined: a non-functional *vertex* correspondence for routes (both redescription branches use a function on vertices).
- evidence/status at Gen 9 end: negative result proved; positive construction absent. RCD-A1's `coarsenWith`/`pushRelJ` (E-55) is a later partial step.
- importance: medium

### E-08. Coarse join → fine route: lift needs same-account fiber connectedness; projected self-loop hazard; entry-to-exit premise open (B1-R16, X-03)
- kind: limitation
- origin: Steward and reviewer (CP02 probes); Governor qualification 11-19
- sources: coverage/BOOK_I_MATRIX.md:234-245, 378; coverage/CROSS_BOOK_MAP.md:31-32, 133
- books: I, II (later: interface incidence)
- statement: (a) `route_projects`: a fine route projects to a coarse one. (b) The converse fails (`Grain.projected_join`, `Population.chain_stops_at_join`). (c) Repair: `join_of_witness` — a shared fine witness or a fine internal route in the *same account*; extended by `Lifting.lift_of_fiberConnected` to any finite coarse route when each fiber is connected in that same account. (d) CP02 finding: under `FiberConnected` the lift reaches *any* named members of the end fibers, so the module's phrase "not between bearers a query names" misdescribes the lemma (a correction obligation). (e) CP02 finding: `Coarse.route_projects` sends fine steps internal to a fiber to coarse self-loops, so the resulting `TransGen` can be a "positive" coarse self-route. A projected self-loop must not be read as a positive route between distinct coarse ends. (f) Open (G-2M03): a useful *directional entry-to-exit* lifting premise weaker than full fiber connectedness.
- evidence/status at Gen 9 end: (a)–(c) proved in Lean; (d)–(e) are review findings with probes not in the folder; (f) open.
- why it may matter: reopening trigger X-03 — if a later book introduces interface incidence or contacts, "shared witness" becomes a different object and B1-R16, B1-R21, B2-R05 must be rechecked.
- importance: high

### E-09. Populated chain with a law slot `LawA` (B1-R21, CH-B1-01)
- kind: limitation
- origin: Steward (1March06); Governor (G-1M07)
- sources: coverage/BOOK_I_MATRIX.md:290-302, 381; coverage/CHAINS.md:19
- books: I (law warrant from a later book)
- statement: On a stipulated population (atoms e1–e4; wholes A, B, W, Z; accounts k1–k8), records r1–r3 restrict to {k1,k2,k3,k7}. The bearer of occurrence `o` is attributed to subassembly A (alternatives {e1,e2} ⊆ fiber A) while the constituent stays open. With a scoped law `LawA` the r6 scoped transfer gives "A feeds B" in every surviving account. "The bearer itself reaches e3" is mixed because k7 is an apparent join (`chain_stops_at_join`); adding a joint-witness record r5 repairs it (`chain_repaired`). `law_alone_insufficient` and `k8_in_law_scope` show the law is neither the conclusion nor confined to the surviving family.
- evidence/status at Gen 9 end: proved in Lean (`BookI.Population`); an illustrative conditional chain, not a physical derivation. `LawA` is stipulated.
- why it may matter: it is the only chain where a law's scope demonstrably exceeds the qualified family — the template B2-R25 asked a populated Book II case to match (E-27).
- importance: medium

### E-10. General membership-factoring all-or-none rule (B1-R24, X-02)
- kind: generalization-lead
- origin: Steward (2March01, queue item 28b)
- sources: coverage/BOOK_I_MATRIX.md:324-330; coverage/CROSS_BOOK_MAP.md:25; basis/CURRENT_from_2March09_packet.md:169
- books: I (Records); II is the specialization
- statement: Conjectured general rule: if a qualification `q` factors through an observation `obs : σ → β` (i.e. `q = p ∘ obs`) and `obs` is constant on the family `F`, then `qualify F q` is either `F` or empty. Half is present as `Records.qualify_of_not_discriminates`. Book II proves the membership instance directly (`membership_record_all_or_none`).
- evidence/status at Gen 9 end: deferred; unproved in general form (it is elementary). Trigger: a second book needs factoring through a predicate other than membership.
- importance: low

### E-11. Magnitudes, graded or apportioned responsibility, time-integrated quantities (B1-R25, X-07)
- kind: later-book-intention
- origin: Steward (1March06 handoff obligation 3)
- sources: coverage/BOOK_I_MATRIX.md:332-336; coverage/CROSS_BOOK_MAP.md:77-78
- books: I boundary; III/IV
- statement: Book I attribution is all-or-nothing per account. Shares, magnitudes and time-integrated quantities are outside scope. Reopen when a metric or quantity is admitted (through X-05 or Books III and IV).
- evidence/status at Gen 9 end: outside scope. The RCD-E2 review found a concrete instance: a subject set `{bulk, wall}` cannot distinguish joint partial contribution from each bearer being sufficient, and an additive constraint of the form `k_obs = k_1 + k_2` has no representation (E-56).
- importance: medium

### E-12. `Reach` limits: cut characterization is not an observation warrant; no loop erasure; strong connectivity undefined (B1-R27, B2-R29)
- kind: limitation
- origin: Steward (2March04); Governor (G-2M04)
- sources: coverage/BOOK_I_MATRIX.md:387; coverage/BOOK_II_MATRIX.md:457, 461
- books: I, II
- statement: `Reach` supplies length-zero reach, components, `not_linked_iff_cut` (no route iff a separating closed set exists), known-link soundness and a completeness condition that is sufficient but not necessary, two-sorted projection, and `routeVia_trans` / `routeVia_of_shared` (members-only route transitivity, closing X-01 and superseding X-11). Not done: loop erasure is not connected to `Route`; strong connectivity is undefined (`Conn` is weak connectivity); directed routes do not reverse without a symmetric pattern. In Book II, family exclusion of a route is a cut in *every* account, and there need be no common cut (`Dryer.cut_location_account_dependent`).
- evidence/status at Gen 9 end: proved at theorem scope; the listed gaps deferred with trigger.
- importance: medium

### E-13. Correspondence of accounts transfers statuses, not subjects or witnesses (B1-R28)
- kind: lean-result
- origin: Steward (2March05); Governor (G-2M05)
- sources: coverage/BOOK_I_MATRIX.md:388; coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:46-56
- books: I
- statement: For a relation `Rel : A → B → Prop` between account types with families `F`, `G`: under two-sided coverage (`Covers`, `CoveredBy`) and per-pair agreement `Agree Rel F G φ ψ`, all four statuses of `φ` over `F` equal those of `ψ` over `G` (`status_of_related`). One-way transfers need explicit coverage and inhabitation. A question is "readable" along the relation iff it is constant on cofibers; this is vacuous for the empty relation. CP02 crosswalk: readability at full families is equivalent to `Orders.exists_eReading_iff`, and `image_qualify_*` are the sufficient halves of `orders_eq_iff`.
- evidence/status at Gen 9 end: proved in Lean (`Correspondence`), theorem/discovery scope. The relation's warrant is external (E-36).
- importance: high

### E-14. Partial questions and applicability across a correspondence (B1-R29)
- kind: lean-result (conditional) + open-question
- origin: reviewer I-3 raised the gap; Steward (2March07) proved the conditional; Governor (G-2M07) fixed the standing; Owner correction on "candidate bearers"
- sources: coverage/BOOK_I_MATRIX.md:389, 402, 412; work/2March07/lean_candidate_changed/CascadeGen9/Books/I/Applicability.lean:173-175, 221-249, 276-286, 328-367; basis/source/Orders.lean:401-405
- books: I (II consumer; presence possibly IV/V)
- statement: Definitions: `AppEntailed G app φ := Entailed (G ⊓ app) φ`, `AppExcluded` likewise. `report_of_related`: given `Covers R F G`, `CoveredBy R F G`, `Agree R F G app app'`, and `∀ a e, F a → G e → R a e → app a → (φ a ↔ φ' e)`, the four statuses of applicability and the four applicable-answer statuses (none-applicable, AppEntailed, AppExcluded, AppMixed) all transfer. `partialReadable_iff`: a target applicability and answer exist iff applicability is cofiber-constant and the answer is cofiber-constant where applicable. `not_partialReadable_of_app_split`. `totNo_faithful_iff`: totalizing by "no" is faithful for every question iff applicability holds on all of `G`. `NamedAt`/`AdmissibleFor` separate an unnamed question from an absent subject relative to a *supplied* subject correspondence `Sub`; `unnamed_blocks_transport`. Controls: `totalized_transport_spurious`, `totalization_manufactures_reading`, `separate_commute_joint_fails`, `per_pair_subject_no_common`.
- evidence/status at Gen 9 end: sorry-free Lean; conditionally established at theorem/discovery scope. The agreement premises are *supplied*, not derived from the account relation. No general identity of organizational subjects is claimed. The Owner withdrew the phrase "which organized subject is the question about?" as an interpretation. Open trigger: a populated query naming a candidate absent in some related accounts.
- why it may matter: this is the exact boundary at which Gen9 stopped on cross-account subject identity.
- importance: high

### E-15. Two orders of record qualification versus change of distinctions (B1-R30)
- kind: lean-result
- origin: Steward (1March08); Governor (G-1M08)
- sources: coverage/BOOK_I_MATRIX.md:390, 401, 413; basis/source/Orders.lean:138-316
- books: I
- statement: With `img R F t := ∃ s, F s ∧ R s t`, `orderA R F q := img R (qualify F q)`, `orderB R F q' := qualify (img R F) q'`:
  - `orderA_le_iff`: `orderA ≤ orderB ↔ ForwardSound` (`∀ s t, F s → R s t → q s → q' t`).
  - `orderB_le_iff`: `orderB ≤ orderA ↔ SurvivorCovered` (`∀ t, (∃ s, F s ∧ R s t) → q' t → ∃ s, F s ∧ q s ∧ R s t`).
  - `orders_eq_iff`: equality iff both.
  - `orders_eq_forall_iff`: equality for every `F` iff `PairAgree` (`∀ s t, R s t → (q s ↔ q' t)`).
  - `exists_eReading_iff`: a uniformly commuting target reading of `q` exists iff `∀ s s' t, R s t → R s' t → (q s ↔ q s')`.
  - `exists_dReading_iff`: a uniformly commuting source reading of `q'` exists iff `∀ s t t', R s t → R s t' → (q' t ↔ q' t')`.
  - `fiat_reading_agrees`: `orderA R F q = orderB R F (orderA R F q)` — a reading chosen from the family always commutes and is therefore no warrant.
  - Sub-results: `Readings.image_jointQ_comm` (jointly read records commute given a per-reading counterpart with the same index; per-pair agreement of separate qualifications does not suffice — `redescription_needs_reading_map`); `applicable_image_eq_iff`, `applicable_record_uniform`, `separate_commute_joint_fails` (family-relative exact commutation of a record and of applicability does not compose; uniform pair agreement does).
- evidence/status at Gen 9 end: proved in Lean, theorem/discovery scope.
- importance: high

### E-16. Single-family criterion for a commuting source reading (B1-R30 sub-question)
- kind: open-question
- origin: reviewer I-1/I-2 (CP02 stage 1 and 2)
- sources: coverage/BOOK_I_MATRIX.md:390; coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:111
- books: I
- statement: Fix one family `F`, a relation `R` and a target record `q'`. Characterize exactly when `∃ q, orderA R F q = orderB R F q'`. The matrix says this was "stated and checked" in a reviewer probe `Stage2Probe.exists_dReading_fixed_iff`, with `constancy_not_necessary` showing that the uniform criterion of `exists_dReading_iff` is not necessary at a fixed family. The "relative-uniform form (I-2)" was unchecked.
- evidence/status at Gen 9 end: the probe is not in the folder and was never candidate content. *Recoverer's reconstruction (not a Gen9 source; unverified in Lean):* from `orders_eq_iff`, taking `q s := ∀ t', R s t' → q' t'`, the criterion is `∀ t, (∃ s, F s ∧ R s t) → q' t → ∃ s, F s ∧ R s t ∧ ∀ t', R s t' → q' t'`.
- why it may matter: commutation at one fixed family is what a case application actually needs.
- importance: medium

### E-17. Transported verdicts do not carry their source witness (B1-R31)
- kind: counterexample + lean-result
- origin: Steward (1March08, 2March07); Governor
- sources: coverage/BOOK_I_MATRIX.md:391, 414; basis/source/Orders.lean:342-396, 570-600, 729
- books: I (forward interface to every later book)
- statement: `possible_forward`, `entailed_forward` (one-way implication on related pairs plus an inhabited image), `entailed_backward` (converse implication plus `TotalOn R F`). Witness sets `WitA R F q φ' := {p | F p.1 ∧ q p.1 ∧ R p.1 p.2 ∧ φ' p.2}` and `WitB` likewise; `possibleA_iff_wit`, `witA_sub_witB` under forward soundness; `account_of_witB`: survivor coverage recovers an order-A witness with the same target account but possibly a *different source account*. Countermodels on a four-account fine space and coarse space with partial bearer maps (`subjF`, `subjC`, `memW`): `equal_families_source_differs` (equal order-A and order-B families with different source witnesses), `same_verdict_different_bearer`, `coarse_common_fine_dependent`. Subject level: `common_witness_backward`, `perAccount_witness_backward`, `per_pair_subject_no_common`.
- evidence/status at Gen 9 end: proved in Lean. Negative result for witness transport; transport of verdicts established under stated premises.
- why it may matter: a downstream use must carry the account *pair*, not the target verdict alone. Trigger: first consumption of a transported verdict as a particular-bearer premise.
- importance: high

### E-18. Composition and plurality of correspondences (B1-R32)
- kind: open-question
- origin: reviewer I-4, I-5 (CP02); Governor kept deferred
- sources: coverage/BOOK_I_MATRIX.md:392, 415
- books: I
- statement: No Gen9 branch composes two partial account relations `R ; R'`, nor represents several *candidate* warranted relations between the same account spaces. The tempting inference "a question readable along `R ; R'` is readable along `R`" fails under partiality (reviewer derivation, unchecked in Lean). Required before chaining two successive redescriptions or pooling competing correspondences.
- evidence/status at Gen 9 end: open; no theorem and no checked countermodel.
- why it may matter: successive redescriptions (grain, then register, then time) are exactly what later books need.
- importance: high

### E-19. Records combined under a shared reading: joint versus marginal (B1-R33)
- kind: lean-result + limitation
- origin: Steward (1March09); Governor (G-1M09)
- sources: coverage/BOOK_I_MATRIX.md:400; coverage/CROSS_BOOK_MAP.md:151
- books: I (II consumer `ReadLinks`)
- statement: With `Interp σ ρ := ρ → Qualification σ`, `marginalQ ι₁ ι₂` (some reading of each record holds) and `jointQ C ι₁ ι₂` (readings tied by a coherence relation `C`): `joint_le_marginal`; marginal Entailed/Excluded transfer to the joint family only with explicit joint inhabitation; the loss can be Entailed → Mixed in the other direction (`shared_reading_entailed_vs_mixed`); a marginal family can mask an empty joint family (`marginal_hides_inconsistency`); the restricted marginal equals the joint exactly for rectangular coherence (`lifts_iff_rect`, `joint_eq_of_rect`); an extended-account presentation is verdict-equivalent for base-account questions (`entailed_joint_iff_ext`, `excluded_joint_iff_ext`). Generic route rule `entailed_route_of_joint_known`.
- evidence/status at Gen 9 end: proved in Lean. Not established: any record identity, record type or record ontology; the single-record warrant and provenance are unformalized; the two-record coherence premise is supplied. The "empty reading" stays an explicit modelling choice.
- importance: medium

---

## Part 2 — Book II matrix rows that were open, conditional, partial or debts

### E-20. A reading law settles one relation while organization stays open (B2-R03, B2-R40)
- kind: lean-result (conditional)
- origin: Steward (2March01, 1March09); Governor
- sources: coverage/BOOK_II_MATRIX.md:91-104, 473-474; coverage/CHAINS.md:28
- books: II
- statement: With `OrgFrame σ B` (account-indexed `mem`, `rel`) and a named reading law `Warrants F q a b` whose `q` is an observation distinct from the query: the relation `rel a b` is mixed without the law and entailed with it, while other relations stay mixed and complete surviving organizations differ (`settles_one_leaves_open`, CP09 instance). `ReadLinks.entailed_route_of_read_links`: on an inhabited joint family, a route is entailed when every coherent reading pair routes; separate marginal qualifications give Mixed (`joint_entailed_marginal_mixed`).
- evidence/status at Gen 9 end: proved; conditional on the reading law. In the 1March09 abstract control the account coordinates *are* the readings, so the reading law is definitional. No independent link warrant exists.
- importance: medium

### E-21. Law-mediated closure result and its register dependence (B2-R10, R18, CH-B2-02)
- kind: lean-result (conditional) + counterexample
- origin: Steward (2March02); reviewer rivals; Governor (G-2M03)
- sources: coverage/BOOK_II_MATRIX.md:179-200, 267-272, 441-442, 447; coverage/CHAINS.md:29, 36
- books: II (warrant: Book VI)
- statement: Abstract shape: a record plus a conservation-type `ClosureLaw` entail an existential conclusion ("some return conductor") over four surviving complete accounts, while *which* bearer and *where* stay open and a direct-join relation stays mixed. Without the law the conclusion is mixed. Counterexample to a stronger law: a "whites-only" closure law wrongly excludes a lawful account (`whites_only_law_excludes_rival`) — a closure-type verdict rested on a stipulated complete explanation family. A second defeated formulation lacked a ground bearer. `HostLaw` hypotheticals hold only under "no third unlisted cable" (later widened to cover a load lead and a white jumper).
- evidence/status at Gen 9 end: proved as conditionals in `Cases.BorrowedNeutral`; the mathematics supplies no physical warrant.
- why it may matter: concrete evidence that entailed verdicts, not only exclusions, are register-relative (E-24).
- importance: medium

### E-22. Shared-warrant and conclusion-equivalent law (B2-R11, B2-R25)
- kind: limitation + open-question
- origin: reviewer (ICS01 stage 1, B-3); Steward; Governor
- sources: coverage/BOOK_II_MATRIX.md:202-210, 338-347, 454; work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md:56-60, 104-108
- books: II (I analogue: `indicator_in_class_trivial`)
- statement: `closure_iff_record_to_query`: on the register used, `ClosureLaw` is extensionally "record → query", and the record's reading law and the closure law share one physical warrant. So "mixed without the law" is a formal dependence, not independent evidence. The abstract `law_not_query` shows a law need not be its conclusion, but no populated Book II chain exhibits a law (i) whose scope strictly exceeds the qualified family and (ii) whose warrant is independent of the record. A later attempt (alarm negative) needed a separately warranted converse bridge.
- evidence/status at Gen 9 end: unresolved and consequential at Gen9 end: "no non-circular populated law-mediated inference". Smallest test proposed: a populated application with law scope exceeding the family, as `k8_in_law_scope` does in Book I.
- importance: high

### E-23. Organization when membership is not fixed (B2-R20, X-12)
- kind: open-question
- origin: Steward and reviewer B-1 independently
- sources: coverage/BOOK_II_MATRIX.md:285-296, 449; coverage/CROSS_BOOK_MAP.md:95-96; work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md:84-91
- books: II (may consume I `Register`, `Revision.expansion`)
- statement: Every accepted Book II result through R12 assumes `FixedMembership F M` and one identified whole. Which statements survive when `FixedMembership` is weakened to a family-level membership *qualification* (membership mixed across accounts; whole of uncertain identity; membership revision)? In particular `membership_record_all_or_none` is stated only for fixed membership and does not transfer.
- evidence/status at Gen 9 end: unresolved. Only one later case varies membership (of a single stack). The desk check was proposed, never run.
- importance: high

### E-24. Bearer-type exhaustiveness and cross-account bearer identity (B2-R21)
- kind: open-question
- origin: reviewer B-2; Steward; Governor
- sources: coverage/BOOK_II_MATRIX.md:298-313, 450; work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md:93-102
- books: II, I
- statement: Organization frames use one finite bearer type `B` for all accounts. (i) "Every account" verdicts therefore mean "every account over this bearer register", exactly as Book I `Register.covered_iff_of_exhaustive` / `listed_not_adequate` distinguish register-relative from world-relative coverage. No audit establishes that each Book II exclusion or entailment exposes its exhaustiveness premise. (ii) One shared `B` presupposes bearer identity across accounts. Across a correspondence, identity needs an explicit, possibly partial, bearer map (`SubjAgree`, `bearer_respect`, `memW` with `memW m₃ = none`); the account relation does not supply it. (iii) The reviewer disputed the crosswalk's claim that `Register` "does not apply" to Book II frames; the dispute was recorded and never decided.
- evidence/status at Gen 9 end: unresolved and consequential. Proposed desk audit against `RegisterExhaustive` / `ExtCands` never run.
- why it may matter: the Owner's later "candidate bearer" correction (a type variable or finite name is a formal index, not an identified bearer) is the same issue stated as policy.
- importance: high

### E-25. Next discriminating observation for an open organization query (B2-R24)
- kind: dependency-unestablished
- origin: Steward and reviewer B-10; Governor
- sources: coverage/BOOK_II_MATRIX.md:329-336, 453, 474
- books: II ← I `Evidence`; III for state records
- statement: Book I `Evidence` (`settles_iff_separates`, `exists_minimal`, obstruction) was never applied to organization queries. One conditional instance at link scope: a route holds iff `cap ∨ trap ∨ (crack ∧ cavB)`; a record that merely restates the query is not a discriminator, and route-wide "decisive observations" were withdrawn. A separator named in one case is a *state* record (outside Book II). Records read as links are labelled premises per reading; a shared reading is an additional premise that must be named.
- evidence/status at Gen 9 end: interface unresolved; one conditional instance.
- importance: medium

### E-26. Existential conclusions downstream: ∀∃ does not give ∃∀ (B2-R26)
- kind: counterexample
- origin: reviewer B-4; Steward proofs; Governor
- sources: coverage/BOOK_II_MATRIX.md:349-355, 455; coverage/CROSS_BOOK_MAP.md:100-106, 143
- books: II → later books
- statement: "Every account has some route / bearer / cut" does not give "some particular route / bearer / cut in every account". Lean witnesses: `Incidence.every_not_particular`, `Redescription.reach_without_particular`, `per_pair_maps_no_particular` (per-pair vertex maps give no common particular route), `OrderUse.Dryer.cut_location_account_dependent`, `Orders.Examples.coarse_common_fine_dependent`. Later addition (2March08, unassessed): `rep_every_no_common`.
- evidence/status at Gen 9 end: negative result proved at the stated scopes. The downstream discipline remains: no later book may consume "some X" as a particular X.
- importance: high

### E-27. Organization → attribution or causation (B2-R27)
- kind: open-question
- origin: Steward exploratory branch (2March01), not accepted by Governor; reviewer B-5
- sources: coverage/BOOK_II_MATRIX.md:357-365
- books: II → I `Attribution` / IV
- statement: Does a route plus a collective law (`Attribution.CollectiveLawHoldsAt`) warrant *joint attribution* of an occurrence to the bearers on the route? A route present in every account cannot discriminate rival accounts, so a shared bearer or route is not attributional evidence by itself. Fire-path and causal inference are outside scope.
- evidence/status at Gen 9 end: question identified; no accepted collective-law or joint-attribution result.
- importance: medium

### E-28. Membership plus additional structure → connection (B2-R28, queue item 4)
- kind: open-question (partially answered, unassessed)
- origin: Owner-era queue item 4; reviewer B-6; Steward (2March08)
- sources: coverage/BOOK_II_MATRIX.md:367-372, 490; basis/CURRENT_from_2March09_packet.md:180; work/2March08/coverage/COVERAGE_PROPOSALS_2M08.md:21
- books: II
- statement: `rel_not_determined_of_split` is only the negative half: fixed membership does not determine a relation. Which added premises make membership informative about connection? 2March08 proposed three conditional answers: an admitted composite gives incidence and nesting connection (`adjoin_joins`, `adjoin_nest`); a passable shared second-incidence element gives connection (`secondShared_conn_of_passable`); a gate gives link connection (`gate_conn`). Qualifiers: passability is grammar-wide (`passable_not_pairwise`), a gate is satisfiable by the links themselves (`gated_trivial`), and an admitted composite *is* the connection rather than evidence for it.
- evidence/status at Gen 9 end: the coverage row stayed "Open". The 2March08 results were proposed, never assessed, and a CP03 draft note says Will reportedly rejected the 2March08 findings before adjudication (work/BookI_Full_Checkpoint03/review/DRAFT_FINDINGS_FOR_STAGE2.md:29).
- importance: medium

### E-29. Pairing and matching inside a known whole (B2-R16; queue items 16, 19)
- kind: open-question
- origin: queue items (Owner-era leads, origin within the queue unclear); reviewer B-6
- sources: coverage/BOOK_II_MATRIX.md:253-258; basis/CURRENT_from_2March09_packet.md:181-182
- books: II
- statement: With membership fixed and positions/ends labelled: distinguish an admissible pair, a pair possible in some complete matching, and a pair present in every compatible matching. Can a pair occur in every compatible matching while several complete matchings survive? Can a union of individually possible pairings admit a complete matching that no compatible account supports (an invented combination)? Hall's condition is named as a finite feasibility test when its premises fit; the control is a traced pair among three labelled ends per side. Any recombined relation table must satisfy the Book I rectangularity / MVD conditions (`product_eq_joint_iff`, `natJoin_eq_iff_mvd`).
- evidence/status at Gen 9 end: not examined; only the overlap part of item 16 was touched.
- importance: medium

### E-30. Orientation, position, history and role (B2-R15, R17, R33; items 20, 5, 21)
- kind: later-book-intention
- origin: Owner proposals Intake 2026-11-18-A and -B (items 20, 5); item 21 origin unclear; reviewer B-13
- sources: coverage/BOOK_II_MATRIX.md:246-251, 260-265, 404-409; basis/CURRENT_from_2March09_packet.md:183-185
- books: II / III
- statement: *Orientation* = how a participant is situated relative to a reference (landmark, ordering, direction) inside a known whole; *position* = the slot; *location* is reserved for actual-house claims. Which orientations are warranted across compatible accounts, and what membership / move / replacement history distinguishes two surviving assignments? Control: moving or rotating the whole. Organizational role versus exercised role: what the arrangement equips a participant to do versus what it contributes under a load or operating condition. Order evidence (purge order, burn-back order) is deliberately absent from organization rows.
- evidence/status at Gen 9 end: deferred with trigger; nothing formalized.
- importance: medium

### E-31. State-dependent organization questions (B2-R23, X-08)
- kind: later-book-intention
- origin: Steward; reviewer
- sources: coverage/BOOK_II_MATRIX.md:322-327; coverage/CROSS_BOOK_MAP.md:80-81
- books: II → III
- statement: Questions whose answer depends on a state variable (switch, valve, damper position) are not answerable with fixed organization. Book III's opening surface was required to list B2-R23 and B2-R24 as deferred rows to test.
- evidence/status at Gen 9 end: outside scope; Book III never opened.
- importance: medium

### E-32. Preservation of relations and laws under coarsening or merging (B2-R30)
- kind: open-question
- origin: reviewer B-8; Governor narrowed it 11-19
- sources: coverage/BOOK_II_MATRIX.md:381-387, 458
- books: II (I `Coarse`)
- statement: Only negative controls exist: `coarsen_breaks_composes` (a `Composes` law fails after `Relation.Map` coarsening), `merge_breaks_functional`, `box_level_collapse`. Open: sufficient (ideally exact) conditions under which a named law (`Composes`, `Functional`, `Excludes`, `Converse`) or a relation is preserved by a coarsening or merge. Reach, route and directness were moved to B2-R37. Consequence: deciding whether a finer description is "in the declared vocabulary" presupposes an uncharacterized grain relation between descriptions.
- evidence/status at Gen 9 end: unresolved and consequential for relations and laws.
- importance: high

### E-33. The Book I "unopened" state is not carried into organization verdicts (B2-R31)
- kind: limitation
- origin: reviewer B-9
- sources: coverage/BOOK_II_MATRIX.md:389-395
- books: II ← I `Register` (five states)
- statement: Book I distinguishes listed / unlisted / absent / unopened / inconsistent (`five_states_distinct`). In Book II an unopened location is modelled as a Boolean fact or register entry, so an unopened status can be reported as an ordinary mixed answer. No row or theorem states whether the five-way verdict survives at organization level.
- evidence/status at Gen 9 end: unresolved.
- importance: low

### E-34. Adjacency: the 2March03 candidate is withdrawn; no reading selected (B2-R34)
- kind: failed-formulation
- origin: Steward (2March03); withdrawn after 2March04 finding; Governor (G-2M04, G-2M05)
- sources: coverage/BOOK_II_MATRIX.md:460, 475, 489; work/2March05/lean_candidate/CascadeGen9/Books/II/Routes.lean:127-137
- books: II
- statement: `AdjacencyCandidate n s a b := a ≠ b ∧ R.rel n s a b ∧ NoIntermediate R n s a b`. Failure: `NoIntermediate` lets detours pass through an end, so the predicate is not a usable "no intermediate" reading. Under self-composition a mediated route forces the direct relation and defeats the candidate (`composes_mediated_not_candidate`). The formal bytes were retained; the adjacency *interpretation* was withdrawn. `AdjUnmediated` and `OrderUse.DirectRealized` are named readings only. A consumer needing adjacency must fix signature, grammar and a register-completeness warrant.
- evidence/status at Gen 9 end: no public adjacency. 2March08 (unassessed, reportedly rejected) proposed an obstruction — in an account with an automorphism fixing `A` and swapping `B`, `C`, no label-free reading yields a row, and every reading inside a route grammar's steps implies connection — and a next obligation N1: construct and warrant a second (interface) incidence.
- why it may matter: links X-04 (interface incidence) to adjacency as the first missing construction.
- importance: high

### E-35. Organization across redescriptions: what transfers and what does not (B2-R37)
- kind: lean-result + counterexample
- origin: Steward (2March05, 1March08); reviewer BLOCK repaired; Governor
- sources: coverage/BOOK_II_MATRIX.md:463, 488; work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean:93-98, 147-197; basis/source/OrderUse.lean:118-147
- books: II (step lemmas Book I-statable, E-41)
- statement: `StepSound π s s' := ∀ x y, s x y → π x = π y ∨ s' (π x) (π y)`; `StepMaps π s s' := ∀ x y, s x y → s' (π x) (π y)`; `DirectRealized ρ sf X Y := ∃ x y, ρ x = X ∧ ρ y = Y ∧ sf x y`.
  - Positive: `every_reach_transfers` — under per-pair `StepSound`, endpoint maps, `CoveredBy Rel F G` and inhabited `G`, `EveryRoute F acc x y` gives `Entailed G (ReflTransGen (acc' v) X Y)` (reflexive reach only). `possible_reach_transfers` with `Covers`. `particular_transfers` under one *common* `StepMaps` map. `every_lift_across`: coarse → fine lift with per-partner `Relation.Map` inclusion and `FiberConnected` (sufficient; necessity not shown). `coarse_step_of_directRealized` between distinct ends; coarse step ↔ `DirectRealized` under exact correspondence.
  - Negative: per-pair maps give no particular route; no lift from legs in different accounts (`legs_in_two_accounts`, `Wall.joins_not_coexisting`); directness at *chosen* endpoints transfers in neither direction; coarse → fine directness fails under step respect alone (`Wall.direct_unrealized`); unmediated readings fail under merge/split.
  - Unexamined: possible-form lift; lift under per-pair vertex maps (reviewer R-6).
- evidence/status at Gen 9 end: proved; conditionally established. `Wall.direct_unrealized` stands only under the stipulated `R := ⊤`; `WallCheck.split_not_projRel` shows its motivating pair is not related under the projection-derived relation. Length-zero reach is not a positive route.
- importance: high

### E-36. Warrant of the account relation from a declared projection (B2-R38)
- kind: lean-result (conditional) + limitation
- origin: reviewer §4 (CP02) posed it; Steward (2March07); Governor (G-2M07)
- sources: coverage/BOOK_II_MATRIX.md:464, 476, 486; work/2March07/lean_candidate_changed/CascadeGen9/Books/II/Applicable.lean:127-171 and definitions of `ProjStep`, `ProjRel`
- books: II (generic part Book I-statable)
- statement: `ProjStep π s s' := ∀ P Q, P ≠ Q → (s' P Q ↔ Relation.Map s π π P Q)`; `ProjRel π acc acc' w v := ProjStep π (acc w) (acc' v)`. Theorems: `stepSound_of_projStep`, `stepRespect_of_projStep`, `direct_iff_of_projStep` (for `X ≠ Y`, `s' X Y ↔ DirectRealized π s X Y`), `projStep_offdiag_unique`, `every_reach_of_projRel` (reflexive reach under `CoveredBy`). Not supplied, with countermodels: the projection's warrant, coverage, diagonal self-steps (`Split.selfloop_undetermined`), `StepMaps` (`projRel_not_stepMaps`), a lift (`no_lift`), chosen-endpoint directness (`direct_some_not_chosen`), presence, membership, bearer identity; a stipulated relation can break it (`Merge.stipulated_breaks`). Earlier: only one case derives its relation locally (`PorchColumn.rel_iff_projection`); three stipulate `R := ⊤`; `stepSound_not_warrant`.
- evidence/status at Gen 9 end: sorry-free Lean; conditionally established. The projection remains a declared premise. Trigger: a populated case whose account relation is currently stipulated.
- importance: high

### E-37. Negative and family-level transfer across redescription (B2-R39)
- kind: open-question
- origin: reviewer R-1, R-4, R-5, R-8 (CP02)
- sources: coverage/BOOK_II_MATRIX.md:465; coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:112
- books: II
- statement: (a) Fine cut ⇒ coarse cut is false (read from `Wall.no_route_closed` plus a coarse `wall → room` link). (b) Reviewer probe `closed_pullback`: under `StepRespect ρ sf sc`, the preimage of an `sc`-closed coarse set is `sf`-closed. (c) Open: the family form — coarse exclusion of reach ⇒ fine exclusion, under totality/coverage. (d) Unexamined: family-level directness (every account realizes a coarse step ⇏ one fine pair direct in all accounts); non-functional vertex correspondence; order effects on directness and particular-route verdicts.
- evidence/status at Gen 9 end: deferred; "no exclusion verdict carried across a redescription without a theorem". *Recoverer's note (not Gen9):* (b) is the contrapositive of `reach_projects` (`x∈ρ⁻¹C`, `sf x y` ⇒ `ρx = ρy` or `sc (ρx)(ρy)` ⇒ `ρy ∈ C`); (c) should then follow with `Covers Rel F G` and inhabited `F`, modulo the reflexive case when endpoints merge.
- importance: medium

### E-38. Absent, unnamed and negative across redescription; presence (B2-R41)
- kind: lean-result + later-book-intention
- origin: Steward (2March07); Governor; Owner placement hypothesis for presence
- sources: coverage/BOOK_II_MATRIX.md:487
- books: II; presence possibly IV/V
- statement: On three abstract families (merge, split, disappearing whole), absent, unnamed and negative get different formal treatment under *stipulated* presence predicates and subject correspondence: `Merge.mediator_inapplicable_vs_false`, `mediator_unreadable`, `whole_mediates_no_common_member`; `WholeGone.membership_inapplicable_vs_false`, `overlap_inapplicable_vs_false`, `overlap_unreadable`, `membership_aggregates`.
- evidence/status at Gen 9 end: proved on abstract controls; not physical cases and not a general presence ontology. Owner (Will) raised a possible later Book IV/V home for presence after a candidate-bearer / bearer distinction — a placement hypothesis only.
- importance: medium

### E-39. Several wholes and nesting: `PairDetermines` under inherited membership uncontrolled (B2-R22)
- kind: limitation
- origin: Steward (2March04); Governor
- sources: coverage/BOOK_II_MATRIX.md:315-320, 451
- books: II
- statement: Several wholes and nesting were established at 2March04 theorem scope (`Incidence`, part–whole membership incidence only). The residual stated in the row: `PairDetermines` under *inherited* membership is uncontrolled.
- evidence/status at Gen 9 end: partial.
- importance: low

---

## Part 3 — Cross-book map entries

### E-40. X-04 — Book II boundary and the operative adequacy trigger for interface incidence
- kind: open-question
- origin: Owner wording of the boundary (11-18, quoted in the map); reviewer proposed the operative refinement (a)–(d); Governor: "not fired"
- sources: coverage/CROSS_BOOK_MAP.md:34-64, 134; commissions/InferenceCoverageSystem01/authority/OWNER_DIRECTION.md:96-100; work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md:197-242; work/InferenceCoverageSystem01/review/STAGE2_REVIEW.md:95-104; coverage/BOOK_II_MATRIX.md:212-236
- books: II (and whichever book supplies incidence, location or metric)
- statement: Owner boundary: bearer-level membership and relations currently suffice for the established Book II inquiries; interface incidence is deferred because no accepted case distinguishes organizations that agree at the bearer-relation level; reopen when location, position, interface evidence or another later concept does so, testing finer grain, incidence, relative position and other repairs "without presupposing which is required". Proposed operative trigger (reviewer; awaiting Governor): reopen on any of
  - (a) a non-vacuous witness pair on the record-qualified family — two complete accounts agreeing on every represented membership and relation but differing on an intended query, a qualification's effect or an admissible operation, with a declared finer description distinct from the represented one (`π' ≠ π`), premises evidenced independently of the answer, and not separable by a relation already in the declared vocabulary or by a missing warrant; a pair separable only at an *unrepresented* finer description is itself a reopening signal, not a non-witness;
  - (b) a bearer-level summary about to replace complete accounts loses an intended answer;
  - (c) a later concept (location, orientation, history, role, interface evidence, quantity) becomes a premise and separates accounts Book II identifies;
  - (d) a stipulated threshold is challenged or needed without warrant.
  Formal sentinel: `BearerAdequate`, `GenuineWitness`, `genuineWitness_self` (vacuity when `π' = π`). Failed witness (kept as history, not an adverse finding): CP10-X1 — vacuous by construction (`π' = π`), its alternative contradicted the observation, and its query was a thresholded metric. `box_level_collapse` is not a witness because the represented `hosts` relation separates it.
- evidence/status at Gen 9 end: "No genuine witness" is a negative search over 10 sampled records (plus 5 earlier that earned no incidence), not an adequacy theorem; two pressure points (capped ends; a lens/sensor role) were never tested. X-04 was ruled not fired. No incidence definition was ever installed. The live boundary note's wording defects (stale scope; presupposing a unique "least" structure; "arrangements" presupposing a richer ontology; trigger sources limited to location) went to the Governor as proposals.
- why it may matter: this is the precise specification of the experiment that would justify (or not) an interface-incidence layer.
- importance: high

### E-41. X-16 — upstream placement debt: Book I-statable step lemmas living in Book II
- kind: obligation
- origin: Steward/Governor (G-2M05 proposal, CP02 conflicts 1–2; G-2M07)
- sources: coverage/CROSS_BOOK_MAP.md:142, 160; coverage/BOOK_II_MATRIX.md:492; coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:56, 113
- books: I ← II
- statement: The following use only relations and a vertex map and belong in Book I: one `StepSound` (duplicated as `OrderUse.StepRespect`), reflexive-input projection, `StepMaps` / `pathIn_maps`, `DirectRealized`, `ProjStep`, `stepSound_of_projStep`, `projStep_offdiag_unique` (and, from unassessed 2March08, `reach_projects`, `register_projects`). Associated interface conflicts between the two branches merged in `CP02-X1`: duplicate definitions `img`/`image` and `StepRespect`/`StepSound`; the short name `reach_projects` with two different statements; different readability domains. The waiting step was "the migration of §6 of `BRANCH_MAP.md`", with a name map and statement comparison.
- evidence/status at Gen 9 end: recorded, **not discharged**. No single public interface was ever claimed.
- why it may matter: a direct refactoring to-do for any successor formalization.
- importance: high

### E-42. X-05 / B2-R14 — location, relative position and metric observations
- kind: open-question
- origin: Governor (2March02 item 6: fired); Owner direction that Book II is abstract organization (G-IC01 §4); reviewer (threshold warrant)
- sources: coverage/CROSS_BOOK_MAP.md:66-75, 135; coverage/BOOK_II_MATRIX.md:238-244, 445; coverage/checkpoints/CP-B2-01_candidate.md:143-149
- books: II boundary; later (placement open)
- statement: In 7 of 10 sampled records location or relative position was consequential, and each distinction was either available at a finer existing bearer description or carried by a metric plus an interpretive threshold. Open question (2March02 Steward account §11, acknowledged as a topic only): how does a *warranted metric observation* qualify complete organization accounts? The comparison set is finer grain, incidence, relative position or metric, quantity, and no change. The metric-to-named-fact step uses a stipulated threshold or band law whose warrant and whose measured-quantity identity are unrecorded.
- evidence/status at Gen 9 end: reclassified a "deferred research lead" by Owner direction: geometry is not the Book II development. No Book II claim may consume location, position or a thresholded metric as an organizational fact.
- importance: medium

### E-43. X-09 — law warrants carried as premises into later books
- kind: obligation
- origin: Steward (seed)
- sources: coverage/CROSS_BOOK_MAP.md:83-90
- books: I, II → VI and others
- statement: Carried as unwarranted premises: `LawA` (later-book law slot), `ClosureLaw` (current conservation; Book VI warrant), `HostLaw` (installation practice), a `ReadingLaw`. When the supplying book arrives: check that the warrant's scope covers the antecedent actually supplied, and that no two premises presented as independent share a warrant.
- evidence/status at Gen 9 end: open; no later book reached.
- importance: medium

### E-44. X-10 — readout versus conserving junction (Book IV)
- kind: later-book-intention
- origin: inherited Book IV Investigation 2; queue item 26
- sources: coverage/CROSS_BOOK_MAP.md:92-93; basis/CURRENT_from_2March09_packet.md:203
- books: IV
- statement: Recover the actual connector definition and its consumers; determine where the claimed physical interpretation needs a load/conservation relation absent from the supplied connector; return a defended interpretation or a precise correction (added premise, conserving construction or restriction). To be carried on the Book IV opening surface as a deferred row.
- evidence/status at Gen 9 end: not started in Gen9.
- importance: medium

### E-45. Forward interfaces from Book II and the recheck table
- kind: obligation
- origin: Steward; CP02 additions Governor-fixed
- sources: coverage/CROSS_BOOK_MAP.md:98-116, 143
- books: II → later
- statement: What a later premise receives from Book II: complete-account, conditional, existential results only. Each must travel with its reading law, closure law and *shared* warrant, register premise, and "some, not a particular" qualifier. Routes are any-bearer and non-discriminating, not causal. Membership-only negatives hold for fixed membership only. The sentinel's "no witness" is unsafe as a general premise. Transported verdicts deliver an account-pair result, not a witness. Redescription reach is reflexive. Adjacency is undelivered. "No projection is currently warranted for downstream use."
- evidence/status at Gen 9 end: the standing forward contract at Gen9 end.
- importance: medium

### E-46. X-13, X-14, X-15, X-17, X-18 — recorded cross-book consumptions and their recheck conditions
- kind: dependency-unestablished
- origin: Steward; Governor-fixed; CP03 Governor correction
- sources: coverage/CROSS_BOOK_MAP.md:139-141, 151, 159; basis/evidence/CP03_GOVERNOR_ACCOUNT_historical.md:20
- books: I → II
- statement: `Reach → Incidence` (X-13); `Correspondence → Redescription` (X-14: recheck when either premise set changes); `Orders → OrderUse` (X-15: `possible_forward`, `entailed_forward`, `exists_dReading_iff` consumed); `Readings → ReadLinks` (X-17: recheck if `OrgFrame.Warrants` or `Reach.Sound` changes); `Applicability → Applicable` (X-18: recheck if `Correspondence.status_of_related` or `Orders.AppEntailed` changes). CP03 correction: `Applicable` does **not** call `Applicability.report_of_related`, so that name should be removed from the consumed list.
- evidence/status at Gen 9 end: records only.
- importance: low

---

## Part 4 — Chains, lens findings and proposed smallest tests

### E-47. Stopped chains: where each inference chain's first invalid bridge lies
- kind: limitation
- origin: Steward; reviewer; Governor-fixed for the four CP02 chains
- sources: coverage/CHAINS.md:17-31, 47-52
- books: I, II
- statement (abstract forms only):
  - CH-B1-02: rejoining separately stored attribute images invents a combination (`SillWetting.stored_separately_spurious`); repair = rectangularity or an MVD as a stated premise.
  - CH-B1-03: an evidence obstruction at the first missing observation (`ReturnThreshold.log_cannot_settle`).
  - CH-B2-03: overlap gives a route in every account but direct joining stays mixed; no repair proposed.
  - [case id withheld]: a base question has no coarse reading because the coarse description loses internal links.
  - [case id withheld] and [case id withheld]: "order B" excludes an alternative only by the record reading itself (`q := ¬ …`); the reading of a zero reading as "no link route", and of a routing report as links, are Steward premises.
  - Wall (abstract): coarse reach without a fine route; joins not coexisting.
- evidence/status at Gen 9 end: Lean exists for each stop. The Governor's caution: "Entries and chains do not give physical links from records merely described as links."
- importance: medium

### E-48. Proposed smallest tests left unissued (CP-B2-01 §12; CP02 §12)
- kind: obligation
- origin: Steward proposals; none issued
- sources: coverage/checkpoints/CP-B2-01_candidate.md:143-149; coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:108-114
- books: I, II
- statement: (1) desk audit of every Book II exclusion/entailment against `RegisterExhaustive` / `ExtCands`; (2) which Book II statements survive weakening `FixedMembership`; (3) a populated law application with scope exceeding the qualified family; (4) the metric-and-adequacy question with the X-04 comparison set; (5) grain preservation of organization and the unopened status; (6) applicability/bearer transport (done conditionally by 2March07); (7) derive step soundness and the directness iff from a projection-defined relation (done by 2March07); (8) single-family commuting-reading criterion — "a short Lean check"; (9) coarse exclusion ⇒ fine exclusion under totality — "a short Lean check"; (10) interface migration with name map; (11) a fresh, independently allocated evaluation draw for B1-R28/R30/R31 and B2-R37 before any stable interface.
- evidence/status at Gen 9 end: 6 and 7 done at conditional scope; 1–5 and 8–11 not done.
- importance: medium

### E-49. Totalization effects in the `Orders` examples (lens 1 finding)
- kind: counterexample
- origin: reviewer I-6 (CP02), probe P1; Steward adopted
- sources: coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:49; coverage/BOOK_I_MATRIX.md:389; basis/source/Orders.lean:641, 702, 748
- books: I
- statement: In `Orders.Examples.necessary_A_mixed_B` the order-B "mixed" verdict comes from an account where the query is *inapplicable* (a dummy answer), not from genuine disagreement; `untotal_escapes` uses an applicability fact as an answer; `inapplicable_not_no`. A dummy "absent" value changes verdicts.
- evidence/status at Gen 9 end: examples compile; their interpretation was qualified. Motivated `Applicability`.
- importance: low

---

## Part 5 — Repeal_Checkpoints_Definitions01: what changed in definitions and what was left

### E-50. The Owner's five candidate meanings and the directive that framed the work
- kind: opportunity
- origin: **Owner (Will)**, relayed in the Governor-written commission of 11-19; described there as "rough candidate meanings … questions for formalization, not adopted definitions"
- sources: commissions/Repeal_Checkpoints_Definitions01/COMMISSION.md:19-31; commissions/Repeal_Checkpoints_Definitions01/basis/prepared/COMMISSION.md:13-25
- books: I
- statement: (1) Account: the full set of records and distinctions related to a candidate bearer; a property or one of its constituent wholes can be the candidate bearer. (2) Witness: a description of an attributable **real physical condition**; reality is not a demand that every formal possibility assert the condition; observations and reports are supplied evidence and may be mistaken; keep apart the physical condition, a description, an observation, its warrant, and a candidate-bearer attribution. (3) Record: a pairwise correlation of a candidate bearer and a witness. (4) Question: a qualification for inclusion in a distinguished subset of records. (5) Distinction: a selection operation on the relevant function, selecting for the witness while restricting the candidate bearer. Mathematical question: the weakest coherent structure in which these five work together on candidate bearers, preserving Book I's verdict and attribution capabilities; one candidate set, or two if genuinely distinct alternatives survive. Tests demanded: joint compatibility, overlapping or coincident distinctions, omitted candidates, one condition with several potential or joint bearers, several records on one bearer, witness identity and repeated reports; and whether "an account containing distinctions whose operation in turn requires accounts" is a genuine cycle.
- evidence/status at Gen 9 end: construction attempted as RCD-A then RCD-A1 (E-52 to E-56); not adopted, seated or released; no Steward account in the folder.
- importance: high

### E-51. The operation `K`: an Owner-asserted existing definition of distinction that no source declares
- kind: dependency-unestablished
- origin: **Owner** correction (Intake 2026-11-19-R); Governor and Steward searches
- sources: basis/Gen9_Hypothesis_Intake.md:185 (under commissions/Repeal_Checkpoints_Definitions01/); commissions/Repeal_Checkpoints_Definitions01/COMMISSION.md:29; basis/evidence/CP03_GOVERNOR_ACCOUNT_historical.md:17; work/Repeal_Checkpoints_Definitions01/notes/QUEUE_ITEMS_43_44.md
- books: I
- statement: Will stated that a distinction "already has a definition as operation `K`", and that the open issue is how instances of `K` interact, what participants their application discloses, and what extra structure organization needs — not whether a distinction is a set, operation or relation. Searches of the 2March08-C1 tree (including `Orders`, `OrderUse`), `Distinctions` r1a and the pinned inherited `Cascade.lean` found **no general declaration** of such an operation. It must not be identified with intake entry K, with the record qualification `K_r` (queue item 12), with `Records.Qualification`, or with a local `K : Ax → Prop` in `Relations.lean`. A checked but unreviewed audit bridge exists: `Extends π F F' ↔ Orders.img (Orders.graph π) F' ≤ F` (a family-level projection-graph correspondence, explicitly *not* a `K` theorem). RCD named its selection operator `view` specifically to avoid identification with `K`.
- evidence/status at Gen 9 end: unresolved source gap. The earlier Governor conjecture identifying it with intake entry K was withdrawn.
- why it may matter: the Owner believes a specific prior definition exists (likely pre-Gen9); locating it is a prerequisite to honouring his intent.
- importance: high

### E-52. RCD-A / RCD-A1 core: record frames, joint accounts, and the loss theorems
- kind: lean-result
- origin: Steward (11-19/20)
- sources: work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:80-184; work/Repeal_Checkpoints_Definitions01/lean/COMBINED_BUILD.log (tail: 1670 jobs, exit 0); work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E2.md:3
- books: I
- statement: `structure RecordFrame (B O) where Acct : Type; recs : Acct → Set (B × O)`. `accountOf R a b := {o | (b,o) ∈ R.recs a}` (Owner meaning 1 read inside one joint account). `pooled R F := {r | ∃ a, F a ∧ r ∈ R.recs a}`; `PairCompat R F r r' := ∃ a, F a ∧ r ∈ recs a ∧ r' ∈ recs a`; `funFrame B O` with `Acct := O → B`.
  - `pooled_loses_joint`: on `Bool → Bool`, the diagonal family `{f | f false = f true}` and the crossed family have equal pooled records, yet "same bearer" is Entailed in one and Excluded in the other.
  - `pairwise_loses_joint`: on `Fin 3 → Bool`, the even-parity and odd-parity families have identical pairwise-compatible records, yet parity is Entailed vs Excluded. So pooled-plus-pairwise encodings cannot recover accounts.
  - `rejoin F := fun f => ∀ o, (f o, o) ∈ pooled (funFrame B O) F`; `le_rejoin`; `rejoin_spurious` (the lossless-join gap).
  - `contexts_consistent_jointly_inconsistent`: constraints `f0 = f1`, `f1 = f2`, `f0 ≠ f2` are each satisfiable with every bearer available at every occurrence, but jointly `Inconsistent` — inconsistency distinct from underdetermination.
- evidence/status at Gen 9 end: sorry-free; axioms `propext`, `Classical.choice`, `Quot.sound` only; combined exact-pinned build passed. The separated reviews confirmed capability C1 (joint records) in every evaluated case that exercised it. Not adopted.
- why it may matter: establishes that records must be a *derived marginal* of a primitive family of joint configurations (the prior-art conclusion, E-60).
- importance: high

### E-53. Questions on records; selections with two semantics (view = omission, admits = exclusion)
- kind: lean-result
- origin: Steward
- sources: work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:186-308, 619-691
- books: I
- statement: `Question B O := B × O → Prop`; `someQ R Q a := ∃ r ∈ recs a, Q r`; `allQ R Q a := ∀ r ∈ recs a, Q r`. `someQ_inf_le` and `someQ_inf_not_eq` (the existential lift does not commute with conjunction); `allQ_inf` (the universal lift does). `structure Selection (B O) where wit : O → Prop; cand : B → Prop`; `box δ := {r | δ.cand r.1 ∧ δ.wit r.2}`; `view δ X := X ∩ box δ` (deflationary, monotone, idempotent, `view_view δ ε = view (δ.meet ε)`, `view_comm`, `viewAll_perm`). `admits R δ a := ∀ r ∈ recs a, δ.wit r.2 → δ.cand r.1` (`= allQ` of an implication; `admits_comm`; `cands_admits_subset`). `visible_sole_not_excluded`: in the full family on `Bool → Bool`, viewing occurrence `false` through restriction `{true}` shows a sole visible bearer while the candidate set is `univ` and `admits` is not entailed. Relation to the answer-map distinction `Distinction σ ρ := σ → ρ`: `admits_forgets_view` (equal admission, different views) and `answer_not_admits` (the cell "the account has some record" is not `admits δ` for any `δ`, because admission always holds of the empty account). `factorsThrough_of_refines`, `refines_of_factorsThrough [Nonempty ρ]`, `refines_factorsThrough_gap` (the orders differ on an empty answer type).
- evidence/status at Gen 9 end: sorry-free. The omission/exclusion split was "strongly confirmed" by both separated reviews. Limits found by review: a `Selection` is a rectangle in `B × O`; `viewAll_perm` is about pure views only, not inspection acts; accounts contain no distinctions, so Owner meaning 1's "records **and distinctions**" is not realized.
- importance: high

### E-54. Witness reality: what RCD-A got wrong and how RCD-A1 changed it
- kind: failed-formulation + lean-result
- origin: reviewer (RCD-E1 stage 2, G1–G3) found the defect; Steward repaired
- sources: work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E1.md:186-202, 238-239; work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:342-484
- books: I
- statement: **Failed (RCD-A):** `WitnessSetting` had a structure field `supports_real : ∀ w o b, Supports w o b → Real w o`. With a permissive interpretive law (`Supports := fun _ _ _ => True`, already used elsewhere in the repo) every condition is real in every situation, so no report can be false: the interpretive licence entails physical fact. Also the claim "reality *needs* coverage" was false. Counterexample: one account in situation `true` with empty subjects — `Entailed F Real` holds and `JCovered F ()` fails.
  **Repaired (RCD-A1):** `WitnessSetting extends AttributionSetting` with `Real : World → Occ → Prop` and `grounding : Occ → Grounding` (`observed | reported | documented | stipulated | inferred`), and no built-in link. Explicit premises: `RealOnSupport T := ∀ w o b, T.Supports w o b → T.Real w o`; `ReliableOn T G F := ∀ ω, F ω → ∀ o, T.grounding o ∈ G → T.Real ω.world o`; `JCovered F o := ∀ ω, F ω → (ω.subjects o).Nonempty`. Theorems: `real_entailed_of_jcovered` (law + coverage ⇒ reality entailed); `real_entailed_of_reliable`; `real_entailed_bearer_open` (reality entailed, bearer mixed); `reality_without_coverage`; `report_without_coverage_mixed`; `coverage_without_law_not_real` (`Wlax`: every account names a bearer, the condition is excluded, and `¬ RealOnSupport`).
- evidence/status at Gen 9 end: sorry-free. Residual review objections (RCD-E2): `ReliableOn` encodes its conclusion for a whole status class; `RealOnSupport` is global and in `W0` holds by definition; under the law a false report can only occur in an account where the occurrence is unborne.
- why it may matter: this is the worked record of the Owner's "real condition; reports fallible" requirement meeting a formalization, including the wrong turn.
- importance: high

### E-55. Grain in RCD-A1: relations instead of functions, whole-only support, relational bearers
- kind: lean-result + limitation
- origin: reviewer (E1 G6, repairs 3–4); Steward repair; reviewer (E2) residual
- sources: work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:486-617; work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E1.md:208, 240-241; work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E2.md:186-189, 211-214, 221-223
- books: I (II for part–whole)
- statement: **Failed (RCD-A):** with a grain *function* `π`, `pushJ`/`coarsen` force "a whole bears a condition iff some constituent does", so emergent whole-only conditions and relations between two assemblies are inexpressible, and each part has exactly one whole.
  **RCD-A1:** `coarsenWith S ρ WholeSupports` along a relation `ρ : Cand → K → Prop`, with coarse `Supports w o k := (∃ c, S.Supports w o c ∧ ρ c k) ∨ WholeSupports w o k`; `pushRelJ` with `subjects o := {k | ∃ c ∈ ω.subjects o, ρ c k}`; `accountOf_pushRelJ` (a pushed whole's account is the union of related constituents' accounts); `part_in_two_wholes`; `accountOf_pushJ` kept for the function case; `whole_record_no_constituent`; `whole_only_condition`; `relational_bearer_not_member` (a record borne by an ordered pair is not a member's record).
  **Residual defects (E2 review, all MATERIAL):** coarse settings are `AttributionSetting`s with no `Real`, so a whole-only *real* condition is unrepresentable; `whole_only_condition` is degenerate (fine `Supports := False`); `relational_bearer_not_member` holds by sum-type disjointness, with no roles or member projections; one coarse pair type carries both "a bearer lies within `k`" and "`k` itself bears `o`"; an upward law is built in while downward laws need warrant; whole conditions *derived from parts by a law* are neither pushed nor free whole-only and can only be smuggled in as `WholeSupports`.
- evidence/status at Gen 9 end: Lean correct as printed; the claimed capability C4′ survives only at pushed scope for downward non-inference.
- importance: high

### E-56. What the two separated evaluations left open in RCD-A1 (the first unsupported uses)
- kind: limitation
- origin: reviewer (RCD-E2 stage 2, 11-20)
- sources: work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E2.md:178-242; work/Repeal_Checkpoints_Definitions01/review/STAGE2_REVIEW_RCD-E1.md:204-249; work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean:720-748
- books: I (III for interventions)
- statement: Overall verdict "Yes, with qualifications". Six MATERIAL repairs outstanding, each of which would need a new freeze and fresh draw:
  1. **Extension by new observations is missing.** `same_records_rival_mechanisms` shows two accounts with equal records and different situations are indistinguishable by every `admits δ` and separable by `worldQ P ω := P ω.world`. But the claim that same-bearer rival mechanisms are excluded "*only* by a situation-level qualification" is unproven and false in practice: in all four cases with same-part rivals the separating act was a new observation that adds occurrences. No operation extends a setting by occurrences; a theorem that such an extension can separate equal-record rivals is wanted.
  2. **Qualifications carry no warrant.** `worldQ` and `admits` make exclusion-by-evidence and exclusion-by-assumption formally identical; `Entailed (qualify F (worldQ P)) P` is a tautology.
  3. **Flat `Grounding` fails on originals.** It lacks "established" and "indication", has no truthful value for described-but-ungrounded text, and cannot express layered or mediated provenance; `ReliableOn` scoped by status cannot separate sources. Structured provenance (status, source, mediation, limit on what the occurrence warrants) is needed.
  4. Grain and reality do not compose (E-55).
  5. Containment and whole-bearing are conflated in coarse records (E-55).
  6. Law-derived whole conditions have no home (E-55).
  Further gaps: witness identity and repeated reports (two occurrences describing one condition) are untested although the commission required them; `Real : World → Occ → Prop` is bearer-independent, while what an indication describes can depend on which bearer it is attributed to (needs a link to `Readings.Interp`, absent); `subjects : Occ → Set Cand` cannot tell joint partial bearing from independent sufficiency; extensional commutation (`qualify_comm`, `admits_comm`, `viewAll_perm`) erases *dependence of warrant* (one classification's warrant depending on a prior identification), which is not a Book III intervention; capability C5 (record questions) was not exercised by any evaluation case — real questions were about laws, values and standing of warrant, so `Question := B × O → Prop` names one kind of question among several; candidate bearers may need to include events and sources ("candidate participant" generalization).
- evidence/status at Gen 9 end: RCD-A1 frozen, built, reviewed; no further repair; not adopted. This is the last state of Gen9's Book I definition work in this folder.
- why it may matter: a ready-made requirements list for any foundation of account/witness/record/question/distinction.
- importance: high

### E-57. Impact map: how RCD-A relates to the existing Book I/II interface
- kind: dependency-unestablished
- origin: Steward analyst (unreviewed)
- sources: work/Repeal_Checkpoints_Definitions01/impact/IMPACT_MAP.md:31-38, 75-103, 168-182, 196-221, 237-292, 294-349
- books: I, II
- statement: Method: an elaborated-environment dependency walk (`ConstantInfo.getUsedConstantsAsSet`), not grep. Findings:
  - `Distinctions` (1March10 r1a) and `Accounts` were leaves outside the declared combined deliverable until RCD-A1 added both imports to `Books/I.lean`.
  - 559 of 3,683 Gen9 declarations depend on the 50 mapped targets; most through `Records.Qualification` (323 transitive) and `Records.qualify` (179).
  - Whole-case modules touch the interface only through `Qualification`/`qualify` (7 cases) and `Correspondence.{Covers, CoveredBy, Agree}` (one case). **No Book II or case module uses `Attribution`, `Coarse`, `Readings.IsRect`/`Lifts` or `Distinctions`.** Book II's `OrgFrame`, `RelFrame`, `OrgAccount` are independent structures.
  - Eleven scratch bridges, compiled, axioms ⊆ {`propext`, `Quot.sound`}: `Attribution.Cands F o = Accounts.cands (JointFrame S) (liftF F) o`; `AttributedOn F o b ↔ Entailed (liftF F) (fun ω => {c | (c,o) ∈ recs ω} = {b})`; `sameBearer_iff_accountOf`; `push_toJoint`; `Readings.jointQ C ι₁ ι₂ = someQ (readingFrame ι₁ ι₂) (fun p => C p.1 p.2)`; `marginalQ = someQ (readingFrame …) ⊤`; `jointCands_iff_pairCompat`; `liftF_pushF`; `covered_iff_jcovered` (over `WitnessSetting` only in RCD-A); `pooled (edgeFrame acc) F = {p | Summaries.Pooled F acc p.1 p.2}` by `rfl`; `qualification_eq_someQ_self`.
  - Consequences: `Accounts.pooled` **re-introduces** `Summaries.Pooled` (compression opportunity). Every account qualification is *vacuously* a record question via the self frame, so the type `Question` does not by itself enforce Owner meaning 4. `Readings` reaches RCD only by putting *readings* in the bearer slot. `LawHolds` and `WitnessSetting.Real` are unconnected — nothing requires `Real` when a law consumes an attribution, so Owner meaning 2 is "stated but not yet carried anywhere". Individual attribution's uniqueness is structural (`Possibility.subject : Option`); with joint possibilities it becomes a premise.
  - Vocabulary collisions: "record", "witness" (`WitA`/`WitB`, `witnessed`, `EachWitness`/`CommonWitness` are logical/existential, not physical), "account" (whole situation versus one bearer's records), "distinction" (answer map versus selection), "question" (account predicate versus record predicate).
  - Recommended migration (A): keep existing machinery, seat the leaves, move the bridges into Book I, generalize `JCovered`, doc-only renames. Replacement (B) would touch 323 declarations including 33 in Book II and 74 in cases.
- evidence/status at Gen 9 end: scratch bridges checked on a single file, not in a combined build; dispositions unreviewed. RCD-A1 did generalize `JCovered` to any `AttributionSetting`.
- importance: high

### E-58. Presence versus attribution, and jointly borne conditions (CP03 rows B1-R36, B1-R37)
- kind: open-question
- origin: Steward (CP-B1-03 candidate); Governor fixed in a historical account; the Governor-written repeal commission (under the Owner directive) then dropped B1-R36 as an operative prerequisite
- sources: basis/evidence/CP03_GOVERNOR_ACCOUNT_historical.md:18, 28; commissions/Repeal_Checkpoints_Definitions01/COMMISSION.md:11; basis/source/book_i/Distinctions.lean:553-556
- books: I
- statement: Coverage of a listed candidate bearer is not presence of a real physical condition. `EachWitness F P := Entailed F (fun s => ∃ b, P s b)` at the subject projection equals inhabitation plus `Covered`; the value `none` conflates absence, an unlisted bearer and unattributed presence. No physical presence conclusion may be drawn from that definition (B1-R36). B1-R37: jointly borne conditions — r6's `JointPossibility` does not by itself give a witness, question and distinction interface. The repeal commission (Governor's text, presented as the Owner's physical clarification) adds: do **not** infer that all admitted accounts must assert a physical condition as real; physical observations are supplied, fallible, and distinct from formal consequences.
- evidence/status at Gen 9 end: B1-R36 unresolved; RCD-A1's separate `Real` field with `RealOnSupport` / `ReliableOn` is the partial answer (E-54). B1-R37 deferred; RCD's `JointFrame` is the partial answer.
- importance: high

### E-59. The no-information law for introducing a distinction, and the R35–R30 integration left undone
- kind: lean-result + obligation
- origin: Steward (1March10 r1a); Governor (CP03): "integrate R35's question with R30"
- sources: basis/source/book_i/Distinctions.lean:143-146, 327-365; basis/evidence/CP03_GOVERNOR_ACCOUNT_historical.md:17; work/Repeal_Checkpoints_Definitions01/impact/IMPACT_MAP.md:153-155
- books: I
- statement: `Extends π F F' := ∀ t, F' t → F (π t)`; `CoversOld π F F' := ∀ s, F s → ∃ t, F' t ∧ π t = s`. `pullback_statuses_iff_covers`: given `Extends π F F'`, every pulled-back question `φ ∘ π` keeps all four statuses iff `CoversOld π F F'`. Necessity uses the full question vocabulary, including account-identifying questions, and fails for a restricted vocabulary (`restricted_vocab_no_coverage`). The weaker `introduction_only_adds_information` is the form of the Owner's regularity hypothesis. Open obligation: unify this projection-extension account with the relational two-orders account of `Orders` (`Extends π F F' ↔ img (graph π) F' ≤ F` is the only, unreviewed, link). `Distinctions` was built on a base lacking `Orders`. No bridge exists from `Distinctions` to the bearer layer (`Attribution`/`Agreement`) or to records.
- evidence/status at Gen 9 end: proved in Lean at exact conditional scope; the 1March10 claim of a completed general distinction account was withdrawn; integration not done.
- importance: high

### E-60. Prior-art synthesis for the Book I foundation
- kind: generalization-lead
- origin: Steward prior-art worker (11-19); several claims marked UNVERIFIED there
- sources: work/Repeal_Checkpoints_Definitions01/notes/PRIOR_ART.md:5-7, 13-24, 26-34, 36-72
- books: I
- statement: The two-record separating example is, in the literature: local sections versus marginals (Abramsky–Brandenburger); c-tables versus Codd / or-set tables (Imieliński–Lipski); a lossy decomposition whose join of projections adds spurious tuples. Every incidence-only structure (Barwise–Seligman classification, FCA formal context, Chu space, per-record Belnap FOUR, default higraph edges) cannot separate it. Recommendation: records are a derived marginal `Rec(F) = {(b,w) | ∃ s ∈ F, s w = b}` of a primitive family `F ⊆ Conf = {s : W → B | ∀ w, s w ∈ cand w}` ("classification + joint component", the Barwise–Seligman channel core). Distinctions ordered by kernel inclusion (`Setoid.ker`, `Function.FactorsThrough`); "select witness, restrict bearer" has the shape of an infomorphism / Chu transform. Laws proposed (L1–L8): `Rec` monotone and union-preserving; not meet-preserving; `F ⊆ Pool(Rec F)` with equality iff `F` is a product of its fibers; `Rec` not injective; `Rec (F ∩ Q) ⊆ Rec F`, with the marginal at `w₀` commuting with selection when `Q` is local at `w₀`; certain ⇒ possible only for nonempty `F`; refinement order laws; glued ⇒ compatible but compatible ⇏ glued. Second separating example (possibilistic strong contextuality): three occurrences, two bearers, supports "same" on two pairwise contexts and "different" on the third — compatible singleton marginals, no global section. Do not adopt: an incidence relation as primitive; separability/extensionality as an axiom on bearers (it would identify bearers evidence cannot distinguish); Dempster's rule or an exhaustive single-true-element frame.
- evidence/status at Gen 9 end: L3, L4 and the two examples are realized in RCD-A1 (`rejoin_spurious`, `pooled_loses_joint`, `contexts_consistent_jointly_inconsistent`); L1, L2, L5–L8 unproved; the contextual (per-context family) layer unbuilt.
- importance: high

### E-61. What the repeal itself changed and kept (method, with mathematical consequence)
- kind: limitation
- origin: **Owner** directive 11-19; Governor commission; Steward placement
- sources: commissions/Repeal_Checkpoints_Definitions01/OWNER_DIRECTIVE.md:3; commissions/Repeal_Checkpoints_Definitions01/COMMISSION.md:5-13; coverage/BOOK_I_MATRIX.md:1; governing/Gen9_Mathematical_Formulation_Routine.md:9-29
- books: all
- statement: Repealed: per-book counts, the three-assessment gate, event triggers, checkpoints, matrix/map/chain update duties and release conditions tied to them. Every coverage file became historical and "confers no scientific standing". Kept: direct definition inspection (`#check`/`#print` of every consequential declaration at exact source), proof-dependency checks, fallible physical evidence, downstream-use checks, and the inference source-and-dependency check (state the exact inference; reuse pinned Mathlib/Cascade/earlier books; place a result at the earliest book that can state it; check it at its populated use).
- evidence/status at Gen 9 end: after 11-19 none of the open rows in Parts 1–3 has any obligatory force; they are leads.
- importance: low

---

## Part 6 — Later-book intentions and Owner hypotheses carried in the basis packet

These appear in `commissions/Repeal_Checkpoints_Definitions01/basis/CURRENT_from_2March09_packet.md` (the common research queue snapshot) and `basis/Gen9_Hypothesis_Intake.md` rev 15. They probably also appear in the live `CURRENT.md` covered by another investigator; I record the mathematical core once.

### E-62. Intended book sequence as the coverage system saw it
- kind: later-book-intention
- origin: Owner directive (11-18) for the general picture; queue headings
- sources: commissions/InferenceCoverageSystem01/authority/OWNER_DIRECTION.md:15; coverage/INDEX.md:17; basis/CURRENT_from_2March09_packet.md:152, 174, 191, 201, 205, 210, 265-269
- books: I–VI
- statement: Book I: accounts, records, queries, verdicts, attribution, revision, evidence, registers, grain, summaries, joins, inference chains. Book II: "membership, organization, and orientation". Book III and later: "participants, histories, and evidence of role" (state, time, history). Book IV: physical interaction. Book VI: laws and confinement. Book V is never described in my portion. Placement open: visibility, legibility, deterioration in knowledge of condition. Endpoint: at the end of the full series, rewrite the pinned Cascade as "Cascade 4.0.0" with a running correspondence to inherited declarations.
- evidence/status at Gen 9 end: only Books I and II were opened.
- importance: medium

### E-63. Owner hypotheses on record / distinction / account as higraph analogues (items 30, 31, 32)
- kind: conjecture
- origin: **Owner**, 11-19 (verbatim quotes in the queue); Advisor test designs labelled separately
- sources: basis/CURRENT_from_2March09_packet.md:171-172, 186
- books: I, II
- statement: Alternatives, none selected: (1) start from a record/distinction pair and its candidate-bearer pairings; an account is the *full* set of those pairings ("full" undetermined: jointly compatible assignments or only individually possible pairings); (2) an account is the analogue of a candidate bearer at another level, with records/distinctions as the analogue of set/edge; (3) other variations — "these things aren't well defined". Owner item 31: Book II questions may discriminate these and force a rollback to shore up Book I primitives (routes, membership, accounts, distinctions). Owner item 32, four formulations to test separately: one account admitting more than one distinction along the same route; one distinction with more than one account on the same route; one route with more than one distinction in the same account; one route with more than one account on the same distinction. Advisor's missing-corner control (not an Owner commitment): a route with `D₁` in `A₁` and `A₂`, and with `D₂` in `A₁`, does not thereby have a warranted `D₂`/`A₂` instance.
- evidence/status at Gen 9 end: untested at joint scope. RCD addressed alternative (1) by reading "full" as joint (E-52).
- importance: high

### E-64. Owner hypotheses on adjacency/connection, composites, and presence in some accounts (items 33, 34, 35)
- kind: conjecture
- origin: **Owner**, 11-19; Advisor corrections labelled
- sources: basis/CURRENT_from_2March09_packet.md:187-189
- books: II (III only for ordered change)
- statement: (34) Adjacency and connection "can't be fundamentally different if they can freely switch, they need to be versions of the same thing with a specific organizational feature or pattern that can convert from true to false". Advisor correction: in the fixed-account grammar co-membership (sharing a whole), primitive linkage (a supplied step) and connectedness (derived reachability) are not synonyms. (35) Two wholes "adjacent or connected as a single whole without negating their independent organization as wholes": separate a link, a route, a common containing whole, a newly admitted composite, and a change of distinctions. (33) "A set of routes or organized units that can be present in one [account] and not in another": separate existence of a bearer, membership, a step, a particular route witness and endpoint reachability.
- evidence/status at Gen 9 end: untested in assessed work; 2March08's rival formulations (register, second incidence with passability, shared member, gate) were unassessed and reportedly rejected by Will.
- importance: medium

### E-65. Owner hypotheses for Book III: degrees of freedom, candidate states, order (items 36–40; intake O–Q)
- kind: later-book-intention
- origin: **Owner**, 11-19, including explicit self-corrections; Advisor questions labelled
- sources: basis/CURRENT_from_2March09_packet.md:195-199; basis/Gen9_Hypothesis_Intake.md:147-175
- books: III (dependencies on I and II)
- statement:
  - (36) "each whole has a degree of freedom more than routes and organization" — can two descriptions agree on membership and routes yet differ on a consequential condition of a whole?
  - (37) Concern that state/time/history bring "propositional or even exponential growth"; which correlations must a query-relative summary keep?
  - (38) An account as a higraph of records and distinctions, with states arising from record–distinction interaction as routes arise from set–edge interaction, possibly giving a state-lifting analogous to route lifting; "candidate bearers and candidate states … just as we don't always know the bearer when we make an observation, we also don't know the state". Open: independent candidate sets or a joint bearer–state relation (a record may support (A, wet) and (B, dry) without the crossed pairs).
  - (39) Owner challenge to 38: "the question about state is a question about the organization at different times"; state may be built from sets rather than edges, or need a restriction making change linear; is cyclicity (A→B→A, A→B→C→A) significant?
  - (40) Three questions for a state-candidacy structure — members (degrees of freedom such as activation), entry conditions (groupings admitted by candidate bearers), ordering (one-dimensional, one-way) — with the Owner's own verdict "That's closer but still wrong"; and his placement refinement that these belong in Book III because a degree of freedom is "a new variable fact, which is not dependent on anything in book one or book two".
  - (O) Redescription as "an ordering of observations that can allow different distinctions to appear": at `t₀` two wholes adjacent under a distinction, at `t₁` connected under it.
  - (P) Noncircularity constraint: "future physical response cannot be the entry point into state because response is a kind of state"; begin with sets of candidate bearers "and some other new set that will become something like state".
  - (Q) Harel statecharts as prior art, to be consulted only after the candidate layer is independently earned.
- evidence/status at Gen 9 end: all untested hypotheses; no state definition selected.
- importance: high

### E-66. Candidate participants and distinctions over overlapping candidate fields (intake R, S; items 43, 44)
- kind: open-question
- origin: **Owner** (11-19) for the participant generalization, the room-air correction and the regularity observation; Advisor constructions labelled as rival test designs
- sources: basis/Gen9_Hypothesis_Intake.md:177-197; work/Repeal_Checkpoints_Definitions01/notes/QUEUE_ITEMS_43_44.md
- books: I (II consumer)
- statement: (R) How do two or more distinctions disclose organizations over overlapping, possibly different candidate fields? Keep separate: one-organization membership, cross-distinction joint compatibility, participant disclosure versus omission, direct adjacency, grammar admission, route closure. Owner's point: a possibly *missing candidate participant* (an intervening medium) can give a route through it without giving adjacency of the two ends; generalize candidate bearers to candidate participants; never infer an identified bearer from a candidate role; marginal memberships from incompatible accounts cannot be pooled. (S) What can a candidate witness, and which indices (account, distinction, grain, question) are needed at first use? Separate "∀ account ∃ witness" from one common witness; answer transport from witness transport; a corresponding candidate from an identical bearer. Owner regularity observation: introducing a classification does not by itself disqualify candidates under their other distinctions or rearrange them; find the weakest exact survival/interaction law distinguishing adding a distinction, adding information, revising an account, changing grain and correcting a record; "do not install unconditional monotonicity or commutation".
- evidence/status at Gen 9 end: open leads. Construction evidence from RCD: `view_comm`, `admits_comm`, `visible_sole_not_excluded`, `real_entailed_bearer_open`, `report_without_coverage_mixed`; and `pullback_statuses_iff_covers` (E-59) as the exact no-information law.
- importance: high

### E-67. Laws, confinement, visibility and knowledge deterioration (items 22–25, 15, 6)
- kind: later-book-intention
- origin: queue leads (origin within the queue unclear; item 24's "actual location" is an Owner proposal, Intake 2026-11-18-C)
- sources: basis/CURRENT_from_2March09_packet.md:193-194, 207-237
- books: III, VI, placement open
- statement: (15) Candidate participants identified by a relation, passage, state or interval. (6) Membership + stress → evidence of role. (22) Laws qualify histories of candidate participation: which histories a law allows versus which the record leaves possible, keeping law-based and evidence-based exclusion apart. (23) Confinement in time, space and direction. (24) Visibility and legibility: start where a whole-level inference needs a warranted fine route — two fine accounts with the same coarse picture, only one having a fine route between the actual contacts. (25) Deterioration of knowledge: use Shannon entropy of a current condition given a dated record over a family of candidate histories. Finite control: starting intact, with an independent 1/2 chance per unobserved event of an irreversible breach, breach probability is 1/2 after one event (entropy 1 bit) and 3/4 after two (≈ 0.81 bits) — the modelled chance of deterioration rises while uncertainty falls, separating physical deterioration from deterioration of knowledge. Value of a proposed observation = whether its outcomes distinguish histories the record leaves together.
- evidence/status at Gen 9 end: leads only.
- importance: medium

### E-68. Generalization Procedure: reusable test inventory (no mathematical findings)
- kind: opportunity
- origin: shared method document (Owner supplied the domain mechanisms in parentheses, per the document)
- sources: sources/shared/GENERALIZATION_PROCEDURE.md:72-96
- books: all
- statement: Thirteen home domains with easy/medium/hard prompts, and a "recurring operating-predicate test": define predicates such as on/off, functional/failed, connected/disconnected, open/blocked, flowing/zero-flow on a subject, service and instant or interval; test them separately and jointly, in both directions through part–whole organization and along connected paths, including "an open path with zero flow and conditions that never overlap".
- evidence/status at Gen 9 end: method only; the file records no theorem or counterexample.
- importance: low

---

## Lean artifacts worth refactoring

All paths relative to `/home/claude/gen9`. Every file listed states "no axiom, `sorry` or placeholder" in its header or was reported so by an inspection; I did not rebuild anything.

| Path | What it holds |
|---|---|
| `work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean` | Latest Book I candidate for account/witness/record/question/selection: `RecordFrame`, `pooled_loses_joint`, `pairwise_loses_joint`, `rejoin_spurious`, `view`/`admits`, `WitnessSetting` with `RealOnSupport`/`ReliableOn`, `coarsenWith`/`pushRelJ`, `same_records_rival_mechanisms`. Combined build passed (1670 jobs). |
| `work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A_01a24001.lean` and `Accounts_A_to_A1.diff` | The superseded RCD-A with the `supports_real` field — keep as the failed formulation. |
| `work/Repeal_Checkpoints_Definitions01/impact/ImpactBridge.lean` | Eleven scratch bridges from RCD-A to `Attribution`, `Coarse`, `Readings`, `Summaries` (single-file check only). |
| `work/Repeal_Checkpoints_Definitions01/impact/DepGraph.lean` | Environment-walk dependency extractor; reusable tooling for an impact map. |
| `commissions/Repeal_Checkpoints_Definitions01/basis/source/Orders.lean` | Two orders of qualification versus correspondence: `orders_eq_iff`, `orders_eq_forall_iff`, `exists_eReading_iff`, `exists_dReading_iff`, witness sets, `roundtrip_eq_iff`, separating models. |
| `commissions/Repeal_Checkpoints_Definitions01/basis/source/OrderUse.lean` | Book II use of `Orders`: `StepRespect`, `DirectRealized`, Wall/Dryer/Softener families. |
| `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_i/Distinctions.lean` | 1March10 r1a: answer-map distinctions, `Extends`/`CoversOld`, `pullback_statuses_iff_covers`, `EachWitness`/`CommonWitness`. |
| `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_i/{Records,Readings,Attribution}.lean` | Carried snapshots of the qualification, joint-reading and attribution layers that RCD bridges to. |
| `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_ii/{Organization,Relations,Incidence}.lean` | Carried snapshots of `OrgFrame`, `RelFrame` and named laws, `OrgAccount`. Snapshots from different candidates, not one build tree. |
| `work/2March07/lean_candidate_changed/CascadeGen9/Books/I/Applicability.lean` | Partial questions and applicability transport (`report_of_related`, `partialReadable_iff`, totalization criteria). |
| `work/2March07/lean_candidate_changed/CascadeGen9/Books/II/Applicable.lean` | `ProjStep`/`ProjRel` and the derived step lemmas; merge/split/whole-gone controls. Generic part is Book I-statable (X-16 debt). |
| `work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean` | `StepSound`, `StepMaps`, reach/particular-route transfer and conditional lift across redescriptions. Duplicates `OrderUse.StepRespect`. |
| `work/2March05/lean_candidate/CascadeGen9/Books/I/{Correspondence,Reach,Lifting}.lean` | `status_of_related`, cut characterization and `routeVia_trans`, `lift_of_fiberConnected`. |
