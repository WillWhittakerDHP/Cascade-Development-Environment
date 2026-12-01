---
id: G9R-E-08
title: Composition and plurality of correspondences (B1-R32): laws compose in an uncited N module; readability along a composite settled here; plurality still open
kind: open-question
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["coverage/BOOK_I_MATRIX.md:392,415", "coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:46-56"]
recovery_records: [E-18, E-13, B-29]
n_evidence: [Organization.Grain.comp, Organization.Grain.homog_comp, Organization.Grain.covers_comp, Organization.Grain.comp_needs_mid_cover, Organization.Grain.Homog, Organization.Grain.ExT, Organization.Grain.Inh, Organization.Correspondence.transR_comp_exact_iff, Organization.Correspondence.transR_comp_eq_of_cback, Organization.Correspondence.Seam.seam_not_cback, Cascade.Supply.conservative_comp]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Correspondences.lean — readable_iff_homog, readable_of_readable_comp, readable_comp_fails_without_mid_cover, readable_comp_of_readings, readable_first_not_comp"]
depends_on: [G9R-E-07]
importance: high
---
## Historical observation (Gen 9)
Reviewer I-4, I-5 (CP02), kept deferred by the Governor: no Gen 9 branch composes two partial account relations `R ; R'`, nor represents several *candidate* warranted relations between the same account spaces. The reviewer derived on paper, unchecked in Lean, that "a question readable along `R ; R'` is readable along `R`" fails under partiality. (Readable along `R` := constant on cofibres, `∀ s s' t, R s t → R s' t → (q s ↔ q s')`, the criterion of `Orders.exists_eReading_iff`.) Needed before chaining redescriptions (grain, then register, then time) or pooling competing correspondences. No theorem, no checked countermodel.

## Present assessment against Version N (2026-12-01)
Three different things are called composition; N has two of them.
1. **Composing two correspondences** — in N, but only in `Organization.Grain`, a module of 29 declarations that **no chapter of either book cites** (`BOOK/INDEX.md`): `comp R₁ R₂`; the transport laws `ExT`, `Inh`, `Homog` (= Gen 9 `PairAgree`) and `Covers` are each closed under it (`exT_comp`, `inh_comp`, `homog_comp`, `covers_comp`); and `comp_needs_mid_cover` is a checked countermodel in which every law holds step by step, the middle grain is not covered, and a coarse universal claim fails to transport — the partiality failure the Gen 9 reviewer predicted, for inclusions rather than readability.
2. **Transporting a composite of fine relations along one correspondence** — Book II §6.4: `transR_comp_exact_iff`, `transR_comp_eq_of_cback`; the seam shows the back condition is sufficient, not necessary (`Seam.seam_not_cback`; CascadeLab `T-CL03-INV-SEAM`). This is not B1-R32.
3. **Composing acts along maps** — `Cascade.Supply.conservative_comp` (Book I §4.5).
For the readability question itself I proved over N's `comp`/`Homog` (kernel-checked, no axioms beyond propext/Quot.sound):
- `readable_iff_homog`: readable along `R` iff some target reading is homogeneous with it.
- `readable_of_readable_comp`: readable along `comp R₁ R₂` ⟹ readable along `R₁`, **provided `R₂` is defined on the image of `R₁`** (`∀ a d, R₁ a d → ∃ b, R₂ d b`).
- `readable_comp_fails_without_mid_cover`: with `R₂` empty the implication fails (the reviewer's remark, now checked).
- `readable_comp_of_readings`: successive homogeneous readings compose; `readable_first_not_comp`: readability along `R₁` alone does not give readability along the composite (the second leg can merge middles the question separates).
Not in N and not done here: Gen 9's **status** transfer (`status_of_related`: two-sided coverage plus per-pair agreement) along a composite — obtainable by `homog_comp` plus two coverage compositions, but two-sided coverage of *families* is not `Grain.Covers` (which is total on the carrier); and **plurality** — several candidate correspondences between the same spaces.

## Residual question and next discriminator
(a) Family-relative composition: for families `F, G, H` with `Covers/CoveredBy R F G` and `R' G H`, is the composite covering in both directions *between F and H*? Yes for the composite restricted through `G`; false if the middle witnesses leave `G` — state and prove with the middle family explicit. (b) Plurality: given candidate correspondences `(Rᵢ)`, an answer is warranted across the plurality iff it transfers along every `Rᵢ`; this is N's readings machinery with the correspondence as the open parameter (`Cascade.Answer.Readings.Space.invariant_iff`): Lean target — instantiate a reading space whose meanings are correspondences and read off "possible = forced". (c) For Owner adjudication: `Organization.Grain` is generic relational mathematics sitting uncited in the organization layer (see eval_E).
