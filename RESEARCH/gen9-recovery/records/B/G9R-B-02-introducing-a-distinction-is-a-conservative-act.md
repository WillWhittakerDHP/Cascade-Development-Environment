---
id: G9R-B-02
title: Introducing a distinction = N's restricting/conservative acts; the no-information law holds for yes/no questions without the Extends premise
kind: recovered-result
status: resolved-by-recovery
classification: established-in-N
books: [I]
origin: Owner
origin_date: 2026-11-19
gen9_sources: ["work/1March10/freeze/FREEZE_1M10.md:25-47", "work/1March10/lean/Distinctions_r1.lean:313-425,440-520", "work/1March10/review/STAGE2_1M10.md:29-80", "work/BookI_Full_Checkpoint03/supplement_EC/CP03EC_Bridge.lean"]
recovery_records: [B-06, B-28]
n_evidence: [Cascade.Supply.Restricting, Cascade.Supply.Conservative, Cascade.Supply.restricting_iff, Cascade.Supply.conservative_iff, Cascade.Supply.restricting_comp, Cascade.Supply.conservative_comp, Cascade.Family.expand, Cascade.Family.expand_field, Cascade.Family.expand_cover_iff, Cascade.Family.expand_all_questions_iff, Cascade.Family.expand_fixed_not_necessary, Cascade.Supply.expand_conservative_iff, Cascade.Supply.old_fields_after_new_evidence, Cascade.Supply.trace_admit_new, Cascade.Supply.admit_new_not_commuting, Cascade.Supply.fixed_question_not_restricting, Cascade.Family.restrict_determined, Cascade.Listed.partial_name_conservative, Cascade.Listed.empty_expansion_not_conservative]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/EvidenceSupports.lean"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
Attributed to the Owner by the Steward's freeze as "regularity hypothesis H-I" (the Owner's own file was not in the recovered portion): adding a distinction that only adds information within a fixed joint account family leaves every previously settled verdict of an unrelated qualification settled the same way. Steward's Lean (`Distinctions_r1`), for `π : σ' → σ`: `Extends π F F' := ∀ t, F' t → F (π t)`; `CoversOld π F F' := ∀ s, F s → ∃ t, F' t ∧ π t = s`.
* `introduction_only_adds_information`: `Extends` and `∃ t, F' t` give Entailed→Entailed, Excluded→Excluded, and possible-after ⇒ possible-before, for every `φ : σ → Prop`.
* `pullback_statuses_iff_covers`: under `Extends`, (∀ φ : σ → Prop, the four statuses of φ on F equal those of φ∘π on F') ↔ `CoversOld`. Product form `extend F C := {(s,r) | F s ∧ C s r}`, `extend_statuses_iff`.
* `witnessed_statuses_iff`: fixing answer `r` keeps every status iff `∀ s, F s → C s r`. `sequential_statuses`: the steps compose.
* Controls: `restricted_vocab_no_coverage`, `coupled_second_settles_first`, `repartition_neither`.
A reviewer forced the relabelling: the iff characterizes adding *no* information; H-I itself needs only `Extends` and inhabitation. CP03 audits: `Extends ∧ CoversOld ↔ img (graph π) F' = F`; the laws were never transported to general relations.

## Present assessment against Version N (2026-12-01)
Statement-level comparison (definitions opened on both sides):
* `Extends π F F'` is literally `Cascade.Supply.Restricting Γ Γ' π` (`π '' Γ' ⊆ Γ`); `Extends ∧ CoversOld` is literally `Cascade.Supply.Conservative` (`π '' Γ' = Γ`). `extend F C` is `Cascade.Family.expand Γ I` with `I m = {r | C m r}`; `coversOld_extend_iff` is `Cascade.Supply.expand_conservative_iff`; `extend_statuses_iff` is `Cascade.Family.expand_all_questions_iff`; `sequential_statuses` is `restricting_comp` / `conservative_comp`.
* H-I is `Cascade.Supply.restricting_iff` (every old field shrinks) plus nonemptiness: a determined answer stays determined or the family is empty. N states the determined-persists step for `restrict` (`Cascade.Family.restrict_determined`); for a general trace it follows in one line from `restricting_iff`.
* `witnessed_statuses_iff` is `Cascade.Supply.old_fields_after_new_evidence` (new-vocabulary evidence acts as admission of its shadow) specialized to the evidence "the new coordinate equals r".
* Controls: `restricted_vocab_no_coverage` ↔ `Cascade.Family.expand_fixed_not_necessary`, `Cascade.Supply.fixed_question_not_restricting`; `coupled_second_settles_first` ↔ `Cascade.Supply.admit_new_not_commuting` in spirit (not the same example).
Which is stronger. N's `conservative_iff` has no `Extends` hypothesis and covers every answer type, and N adds the trichotomy and the shadow; its necessity half, however, is proved with the identity question, i.e. it uses an answer type as large as the situation type. Gen 9's necessity half uses only yes/no questions, but assumes `Extends`. Neither implies the other as stated. I checked the common strengthening in Lean over N (`Gen9Recovery.EvalB.conservative_iff_polar`, kernel-checked, standard axioms):
`Conservative Γ Γ' π ↔ ∀ q : M → Prop, Field Γ' (q ∘ π) = Field Γ q`
— yes/no questions suffice and `Extends` is not needed. So the Gen 9 result is established in N, and N's theorem can be sharpened by the Gen 9 observation.
Relational generalization (the open Gen 9 lead): no new theorem is needed. A relation `R ⊆ M' × M` is the function trace `Prod.snd` on the family `{(m', m) | m' ∈ Γ' ∧ R m' m}`; N's three classes and their characterizations then apply verbatim, with "coverage" = every old situation has an `R`-partner in `Γ'`. This is an observation of mine, not checked in Lean.

## Residual question and next discriminator
(1) Whether Book I §4.5 should state the yes/no form (it bears on the remark "the identity question sees everything": a two-valued language already does). Lean target exists: `conservative_iff_polar`; the analogous `restricting_iff` for yes/no questions should hold by the same singleton-question argument (not checked). (2) Gen 9's `repartition_neither` (replacing a distinction by an incomparable one is neither restricting nor conservative): N covers it only by `act_trichotomy` plus examples; a statement "re-partition = conservative expansion followed by forgetting the old coordinate, which is conservative iff …" is not in N and is cheap. (3) The Owner's question behind H-I — "what kind of witness supports that claim?" — is answered in N only as "coverage is a premise to prove" (Book I §4.4); no general source of coverage witnesses beyond partial names (`Cascade.Listed.partial_name_conservative`).
