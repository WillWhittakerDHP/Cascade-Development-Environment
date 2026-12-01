import Cascade.Family

/-!
# Cascade.Supply — acts on families as maps with traces, and what each preserves

The field contracts of `restrict`, `split`, `materialize`, `revise`, `expand`, `field_view` and
pairing are those of `Cascade.Family`.  This module adds one construction — the **trace** of an
act, a map `π : M' → M` from new situations to the old situations they describe — and the facts
that need it.  Supply, test naming, truth, evidence and admissibility are kept apart: recording a
report is not admitting it (§5); absence of a fact is not a negative fact (§6); a missing meaning
is not the union of its possible meanings (§7).  The three classes of acts form a partition, and
their characterizations quantify over every question (§8).

1. **Traces.**  The trace law `Cascade.Answer.Field.comp`: `Field Γ' (q ∘ π) = Field (π '' Γ') q`.  Classes: restricting
   (`⊆`), conservative (`=`), reopening (`⊄`), characterized over every question
   (`restricting_iff`, `conservative_iff`, `reopening_iff`); they compose
   (`restricting_comp`, `conservative_comp`) but not monotonically
   (`reopen_then_restrict_conservative`).  They partition the acts (`act_trichotomy`).
2. **Admission and exposure.**  `admit_expose_comm`; the **shadow** of new-vocabulary evidence
   (`trace_admit_new`, `old_fields_after_new_evidence`); `admit_new_not_commuting`;
   `shadow_not_exposure`.
3. **Withdrawal needs provenance.**  `no_withdraw_on_families`; premise records `famOf`,
   `famOf_perm`, `withdraw_field_sup`.
4. **Candidates are not filters.**  `introduce_field`, `introduce_reopens`, `introduce_from_empty`.
5. **Record versus admission.**  `Frame`, `record_fam`, `admit_field_sub`,
   `same_record_two_readings`, `disputed_recorded`, `disputed_admitted`; a report read both ways
   (`Frame.accepted`, `Frame.rejected`, `record_field_cases`); a report matters when either reading changes
   the field, exactly when the readings' fields differ (`Frame.Matters`, `report_matters_iff`,
   `accepting_matters_iff`, `report_immaterial`, `record_determined_of_readings`).
6. **Declaration, fact, absence, completeness.**  `absence_not_negative`, `known_members_open`,
   `completeness_closes`, `fact_vs_completeness`.
7. **Missing meaning.**  `missing_not_union`, `meaning_change_not_restriction`.
-/

namespace Cascade.Supply
open Cascade.Answer Cascade.Family

variable {M M' M'' A : Type}

/-! ## 1. Traces and the three classes -/

/-- The act is **restricting** relative to the old family `Γ`. -/
def Restricting (Γ : Set M) (Γ' : Set M') (π : M' → M) : Prop := π '' Γ' ⊆ Γ
/-- The act is **conservative** relative to the old family `Γ`. -/
def Conservative (Γ : Set M) (Γ' : Set M') (π : M' → M) : Prop := π '' Γ' = Γ
/-- The act **reopens**: some new situation describes an old situation outside `Γ`. -/
def Reopening (Γ : Set M) (Γ' : Set M') (π : M' → M) : Prop := ¬ π '' Γ' ⊆ Γ

/-- **Restricting = every old field shrinks**: the trace law and comparison by every question
(`Field.comp`, `Field.subset_iff_forall`). -/
theorem restricting_iff {Γ : Set M} {Γ' : Set M'} {π : M' → M} :
    Restricting Γ Γ' π ↔ ∀ (B : Type) (q : M → B), Field Γ' (q ∘ π) ⊆ Field Γ q := by
  simp only [Field.comp]; exact Field.subset_iff_forall.symm

/-- **Conservative = every old field kept** (`Field.comp`, `Field.eq_iff_forall`). -/
theorem conservative_iff {Γ : Set M} {Γ' : Set M'} {π : M' → M} :
    Conservative Γ Γ' π ↔ ∀ (B : Type) (q : M → B), Field Γ' (q ∘ π) = Field Γ q := by
  simp only [Field.comp]; exact Field.eq_iff_forall.symm

/-- A reopening act gives some old question an answer it did not have. -/
theorem reopening_iff {Γ : Set M} {Γ' : Set M'} {π : M' → M} :
    Reopening Γ Γ' π ↔ ∃ (B : Type) (q : M → B) (a : B), a ∈ Field Γ' (q ∘ π) ∧ a ∉ Field Γ q := by
  constructor
  · intro h
    obtain ⟨m, hm, hmΓ⟩ := Set.not_subset.1 h
    refine ⟨M, id, m, ?_, ?_⟩
    · rw [Field.comp]; exact ⟨m, hm, rfl⟩
    · rintro ⟨m', hm', rfl⟩; exact hmΓ hm'
  · rintro ⟨B, q, a, ha, hna⟩ hsub
    exact hna ((restricting_iff.1 hsub) B q ha)

theorem restricting_comp {Γ : Set M} {Γ' : Set M'} {Γ'' : Set M''} {π : M' → M} {ρ : M'' → M'}
    (h1 : Restricting Γ Γ' π) (h2 : Restricting Γ' Γ'' ρ) : Restricting Γ Γ'' (π ∘ ρ) := by
  unfold Restricting at *; rw [Set.image_comp]; exact (Set.image_mono h2).trans h1

theorem conservative_comp {Γ : Set M} {Γ' : Set M'} {Γ'' : Set M''} {π : M' → M} {ρ : M'' → M'}
    (h1 : Conservative Γ Γ' π) (h2 : Conservative Γ' Γ'' ρ) : Conservative Γ Γ'' (π ∘ ρ) := by
  unfold Conservative at *; rw [Set.image_comp, h2, h1]

/-- **No monotone algebra beyond the closures**: a reopening act followed by a restricting one
can be conservative overall. -/
theorem reopen_then_restrict_conservative :
    ∃ (Γ Γ' Γ'' : Set Bool), Reopening Γ Γ' id ∧ Restricting Γ' Γ'' id ∧ Conservative Γ Γ'' id := by
  refine ⟨{true}, Set.univ, {true}, ?_, ?_, ?_⟩
  · intro h; have := h ⟨false, trivial, rfl⟩; simp at this
  · intro x _; trivial
  · simp [Conservative]

/-- The operations of `Cascade.Family` in this classification: acceptance restricts,
coverage-complete exposure is conservative (`expand_cover_iff`), revision may reopen
(`revise_not_monotone`). -/
theorem restrict_restricting (Γ : Set M) (e : M → Prop) : Restricting Γ (restrict Γ e) id := by
  rintro _ ⟨m, hm, rfl⟩; exact hm.1

theorem expand_conservative_iff {X : Type} {Γ : Set M} {I : M → Set X} :
    Conservative Γ (expand Γ I) Prod.fst ↔ ∀ m ∈ Γ, (I m).Nonempty := by
  rw [expand_cover_iff]; unfold Conservative; simp [Cascade.Answer.Field]

/-! ## 2. Admission and conservative exposure -/

section Exposure
variable {X : Type}

/-- **Old-vocabulary evidence commutes with exposure.** -/
theorem admit_expose_comm (Γ : Set M) (I : M → Set X) (e : M → Prop) :
    restrict (expand Γ I) (e ∘ Prod.fst) = expand (restrict Γ e) I := by
  ext ⟨m, x⟩; simp only [restrict, expand, Set.mem_ofPred_eq, Function.comp]; tauto

/-- The **shadow** on old situations of evidence about the exposed coordinate. -/
def shadow (I : M → Set X) (e' : M × X → Prop) (m : M) : Prop := ∃ x ∈ I m, e' (m, x)

/-- **The trace of new-vocabulary evidence is the admission of its shadow.** -/
theorem trace_admit_new (Γ : Set M) (I : M → Set X) (e' : M × X → Prop) :
    Prod.fst '' restrict (expand Γ I) e' = restrict Γ (shadow I e') := by
  ext m
  simp only [restrict, expand, shadow, Set.mem_image, Set.mem_ofPred_eq, Prod.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨x, ⟨hm, hx⟩, he⟩; exact ⟨hm, x, hx, he⟩
  · rintro ⟨hm, x, hx, he⟩; exact ⟨x, ⟨hm, hx⟩, he⟩

/-- Every old question sees new-vocabulary evidence exactly as the admission of its shadow. -/
theorem old_fields_after_new_evidence (Γ : Set M) (I : M → Set X) (e' : M × X → Prop) (q : M → A) :
    Field (restrict (expand Γ I) e') (q ∘ Prod.fst) = Field (restrict Γ (shadow I e')) q := by
  rw [Field.comp, trace_admit_new]

/-- **New-vocabulary evidence cannot be moved before the exposure**: no old-vocabulary evidence
gives the same new family. -/
theorem admit_new_not_commuting :
    ∃ (Γ : Set Unit) (I : Unit → Set Bool) (e' : Unit × Bool → Prop),
      ¬ ∃ e : Unit → Prop, restrict (expand Γ I) e' = expand (restrict Γ e) I := by
  refine ⟨Set.univ, fun _ => Set.univ, fun p => p.2 = true, ?_⟩
  rintro ⟨e, he⟩
  have h1 : ((), true) ∈ restrict (expand (Set.univ : Set Unit) (fun _ => Set.univ))
      (fun p : Unit × Bool => p.2 = true) := ⟨⟨trivial, trivial⟩, rfl⟩
  have h2 : ((), false) ∉ restrict (expand (Set.univ : Set Unit) (fun _ => Set.univ))
      (fun p : Unit × Bool => p.2 = true) := fun h => by simp at h; exact absurd h.2 (by decide)
  rw [he] at h1 h2
  exact h2 ⟨⟨trivial, h1.1.2⟩, trivial⟩

/-- After new-vocabulary evidence, the family is not the exposure of the shadowed family: some
shadowed situation keeps an exposure the evidence excluded. -/
theorem shadow_not_exposure :
    ∃ (Γ : Set Unit) (I : Unit → Set Bool) (e' : Unit × Bool → Prop),
      restrict (expand Γ I) e' ≠ expand (restrict Γ (shadow I e')) I := by
  refine ⟨Set.univ, fun _ => Set.univ, fun p => p.2 = true, fun h => ?_⟩
  have : ((), false) ∈ expand (restrict (Set.univ : Set Unit) (shadow (fun _ => Set.univ)
      (fun p : Unit × Bool => p.2 = true))) (fun _ => Set.univ) :=
    ⟨⟨trivial, true, trivial, rfl⟩, trivial⟩
  rw [← h] at this; simp [restrict, expand] at this

end Exposure

/-! ## 3. Withdrawal needs provenance -/

/-- **No function on families undoes admission.** -/
theorem no_withdraw_on_families :
    ¬ ∃ W : Set Bool → (Bool → Prop) → Set Bool, ∀ (Γ : Set Bool) (e : Bool → Prop),
      W (restrict Γ e) e = Γ := by
  rintro ⟨W, hW⟩
  obtain ⟨Γ₁, Γ₂, e, hne, heq⟩ := restrict_not_injective
  exact hne ((hW Γ₁ e).symm.trans (heq ▸ hW Γ₂ e))

/-- A **premise record**: the family a base and a list of admitted premises determine. -/
def famOf (base : Set M) (ps : List (M → Prop)) : Set M := {m | m ∈ base ∧ ∀ p ∈ ps, p m}

theorem famOf_cons (base : Set M) (p : M → Prop) (ps : List (M → Prop)) :
    famOf base (p :: ps) = restrict (famOf base ps) p := by
  ext m; simp [famOf, restrict]; tauto

/-- Admission order is irrelevant on a premise record. -/
theorem famOf_perm (base : Set M) {ps ps' : List (M → Prop)} (h : ps.Perm ps') :
    famOf base ps = famOf base ps' := by
  ext m; simp only [famOf, Set.mem_ofPred_eq]
  exact and_congr Iff.rfl ⟨fun H p hp => H p (h.mem_iff.2 hp), fun H p hp => H p (h.mem_iff.1 hp)⟩

/-- **Withdrawal on a premise record** can only enlarge every field. -/
theorem withdraw_field_sup [DecidableEq (M → Prop)] (base : Set M) (ps : List (M → Prop))
    (p : M → Prop) (q : M → A) : Field (famOf base ps) q ⊆ Field (famOf base (ps.erase p)) q :=
  Field.mono (Γ := famOf base ps) (Γ' := famOf base (ps.erase p))
    (fun _ hm => ⟨hm.1, fun r hr => hm.2 r ((List.erase_sublist).subset hr)⟩) q

/-! ## 4. Candidates are not filters -/

theorem introduce_field (Γ N : Set M) (q : M → A) : Field (Γ ∪ N) q = Field Γ q ∪ Field N q :=
  Field.union Γ N q

theorem restrict_empty (e : M → Prop) : restrict (∅ : Set M) e = ∅ := by
  ext m; simp [restrict]

/-- Introducing a candidate can **reopen** a determined answer. -/
theorem introduce_reopens :
    ∃ Γ N : Set Bool, Field.Determined Γ id true ∧ Field.Underdetermined (Γ ∪ N) id :=
  ⟨{true}, {false}, ⟨⟨true, rfl⟩, fun m hm => hm⟩, true, Or.inl rfl, false, Or.inr rfl, by decide⟩

/-- Introducing a candidate can recover from no admissible situation; restriction never can. -/
theorem introduce_from_empty :
    ∃ Γ N : Set Bool, Γ = ∅ ∧ (Γ ∪ N).Nonempty ∧ ∀ e, restrict Γ e = ∅ :=
  ⟨∅, {true}, rfl, ⟨true, Or.inr rfl⟩, fun e => restrict_empty e⟩

/-! ## 5. Recording a report versus admitting it -/

/-- A frame: the admitted family and the log of recorded reports. -/
structure Frame (M R : Type) where
  fam : Set M
  log : List R

/-- **Record** a report: the log grows, the family does not change. -/
def Frame.record {R : Type} (F : Frame M R) (r : R) : Frame M R := ⟨F.fam, F.log ++ [r]⟩

/-- **Admit** a report under a reading `c` of its content. -/
def Frame.admit {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) : Frame M R :=
  ⟨restrict F.fam (c r), F.log ++ [r]⟩

theorem record_fam {R : Type} (F : Frame M R) (r : R) : (F.record r).fam = F.fam := rfl

theorem admit_field_sub {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) (q : M → A) :
    Field (F.admit c r).fam q ⊆ Field F.fam q := restrict_field_sub _ _ q

theorem record_admit_same_log {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) :
    (F.admit c r).log = (F.record r).log := rfl

/-- The same recorded utterance under two readings gives two different families. -/
theorem same_record_two_readings :
    ∃ (F : Frame Bool Unit) (c₁ c₂ : Unit → Bool → Prop),
      (F.admit c₁ ()).log = (F.admit c₂ ()).log ∧ (F.admit c₁ ()).fam ≠ (F.admit c₂ ()).fam := by
  refine ⟨⟨Set.univ, []⟩, fun _ b => b = true, fun _ b => b = false, rfl, fun h => ?_⟩
  have : true ∈ (Frame.admit ⟨Set.univ, []⟩ (fun _ b => b = true) ()).fam := ⟨trivial, rfl⟩
  rw [h] at this; exact absurd this.2 (by decide)

/-- A disputed pair (`leak`, `no leak`) is harmless when only recorded. -/
theorem disputed_recorded (F : Frame Bool Bool) (q : Bool → A) :
    Field ((F.record true).record false).fam q = Field F.fam q := rfl

/-- …and admitting both strictly leaves **no admissible situation** (never a certain answer). -/
theorem disputed_admitted (F : Frame Bool Bool) :
    ((F.admit (fun r m => m = r) true).admit (fun r m => m = r) false).fam = ∅ := by
  ext m; simp only [Frame.admit, restrict, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, h1⟩, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)

/-- **A report read both ways**: the family if it is accepted under the reading `c`, and the family if
it is rejected.  Neither is the recorded frame; recording keeps both possibilities. -/
def Frame.accepted {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) : Set M := restrict F.fam (c r)

def Frame.rejected {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) : Set M :=
  restrict F.fam (fun m => ¬ c r m)

/-- **Recording is the join of accepting and rejecting**: the recorded field is the union of the two
readings' fields (`split_field`); a report carries its two readings, not a weight. -/
theorem record_field_cases {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) (q : M → A) :
    Field (F.record r).fam q = Field (F.accepted c r) q ∪ Field (F.rejected c r) q :=
  split_field F.fam (c r) q

/-- **A report matters to a question** when accepting it or rejecting it changes the recorded field. -/
def Frame.Matters {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) (q : M → A) : Prop :=
  Field (F.accepted c r) q ≠ Field (F.record r).fam q ∨ Field (F.rejected c r) q ≠ Field (F.record r).fam q

/-- **A report matters exactly when its two readings give different fields.** -/
theorem report_matters_iff {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) (q : M → A) :
    F.Matters c r q ↔ Field (F.accepted c r) q ≠ Field (F.rejected c r) q := by
  unfold Frame.Matters
  rw [record_field_cases F c r q]
  constructor
  · rintro (h | h) hEq
    · exact h (by rw [← hEq, Set.union_self])
    · exact h (by rw [hEq, Set.union_self])
  · intro hne
    by_contra hc
    have h1 : Field (F.accepted c r) q = _ := not_not.1 fun h => hc (Or.inl h)
    have h2 : Field (F.rejected c r) q = _ := not_not.1 fun h => hc (Or.inr h)
    exact hne (h1.trans h2.symm)

/-- **Accepting a report changes the field** exactly when its rejection leaves an answer its acceptance
excludes. -/
theorem accepting_matters_iff {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) (q : M → A) :
    Field (F.accepted c r) q ≠ Field (F.record r).fam q ↔
      ∃ a ∈ Field (F.rejected c r) q, a ∉ Field (F.accepted c r) q := by
  rw [record_field_cases F c r q]
  constructor
  · intro h
    by_contra hc
    exact h (le_antisymm Set.subset_union_left
      (Set.union_subset le_rfl fun a ha => by_contra fun hna => hc ⟨a, ha, hna⟩))
  · rintro ⟨a, ha, hna⟩ h; exact hna (h ▸ Or.inr ha)

/-- **A report both of whose readings determine one answer is immaterial to the question.** -/
theorem report_immaterial {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) {q : M → A} {a : A}
    (hA : Field.Determined (F.accepted c r) q a) (hR : Field.Determined (F.rejected c r) q a) :
    ¬ F.Matters c r q := by
  rw [report_matters_iff, Field.determined_iff.1 hA, Field.determined_iff.1 hR]
  exact fun h => h rfl

/-- One-sided readings: if every accepted and every rejected member answers `a`, the recorded frame
determines `a` once it is nonempty — although acceptance alone may then empty it, so the report may still
matter. -/
theorem record_determined_of_readings {R : Type} (F : Frame M R) (c : R → M → Prop) (r : R) {q : M → A}
    {a : A} (hne : F.fam.Nonempty) (hA : ∀ m ∈ F.accepted c r, q m = a)
    (hR : ∀ m ∈ F.rejected c r, q m = a) :
    Field.Determined (F.record r).fam q a := by
  refine ⟨hne, fun m hm => ?_⟩
  by_cases h : c r m
  · exact hA m ⟨hm, h⟩
  · exact hR m ⟨hm, h⟩

/-! ## 6. Declaration, fact, absence and completeness (S2) -/

section Relations
variable {X : Type}

/-- The membership question about a pair. -/
def memQ (a : X × X) (R : Set (X × X)) : Prop := a ∈ R

/-- Only declared: every relation is possible. -/
def declaredFam : Set (Set (X × X)) := Set.univ
/-- A list of known members (no completeness). -/
def knownFam (L : List (X × X)) : Set (Set (X × X)) := {R | ∀ a ∈ L, a ∈ R}
/-- A completeness claim: the members are exactly the list. -/
def completeFam (L : List (X × X)) : Set (Set (X × X)) := {R | ∀ a, a ∈ R ↔ a ∈ L}

theorem prop_ne {p q : Prop} (hp : p) (hq : ¬ q) : p ≠ q := fun h => hq (h ▸ hp)

/-- **Absence of a fact is not a negative fact.** -/
theorem absence_not_negative (a : X × X) : Field.Underdetermined declaredFam (memQ a) :=
  ⟨{a}, trivial, ∅, trivial, prop_ne (Set.mem_singleton a) (by simp [memQ])⟩

/-- **A list of known members leaves an unlisted pair open** … -/
theorem known_members_open (L : List (X × X)) {a : X × X} (ha : a ∉ L) :
    Field.Underdetermined (knownFam L) (memQ a) :=
  ⟨{b | b ∈ L ∨ b = a}, fun _ hb => Or.inl hb, {b | b ∈ L}, fun _ hb => hb,
    prop_ne (Or.inr rfl) (by simpa [memQ] using ha)⟩

/-- … **while a completeness claim determines it** (absent ⇒ false only under completeness). -/
theorem completeness_closes (L : List (X × X)) {a : X × X} (ha : a ∉ L) :
    Field.Determined (completeFam L) (memQ a) False :=
  ⟨⟨{b | b ∈ L}, fun _ => Iff.rfl⟩, fun R hR => eq_false fun h => ha ((hR a).1 h)⟩

/-- The positive fact and the completeness claim can contradict: then no admissible situation. -/
theorem fact_vs_completeness (L : List (X × X)) {a : X × X} (ha : a ∉ L) :
    restrict (completeFam L) (memQ a) = ∅ := by
  ext R; simp only [restrict, completeFam, memQ, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hR h; exact ha ((hR a).1 h)

end Relations

/-! ## 7. Missing meaning (S1) -/

/-- **Reading a missing meaning as the union of its possible meanings manufactures an
underdetermined field**, although every supplied meaning determines the answer.  Here the family
is one situation and the slot has two possible meanings. -/
theorem missing_not_union :
    let Γ : Set Unit := Set.univ
    let read : Bool → Unit → Bool := fun σ _ => σ
    (∀ σ, ∃ a, Field.Determined Γ (read σ) a) ∧
      Field.Underdetermined (Set.univ : Set (Bool × Unit)) (fun p => read p.1 p.2) := by
  refine ⟨fun σ => ⟨σ, ⟨⟨(), trivial⟩, fun _ _ => rfl⟩⟩, ?_⟩
  exact ⟨(true, ()), Set.mem_univ _, (false, ()), Set.mem_univ _, by simp⟩

/-- **A meaning supply is not a filter of a fixed field**: the old request's field can move
outside the field it had under the previous meaning. -/
theorem meaning_change_not_restriction :
    ∃ (Γ : Set Unit) (q₁ q₂ : Unit → Bool), ¬ Field Γ q₂ ⊆ Field Γ q₁ :=
  ⟨Set.univ, fun _ => true, fun _ => false, fun h => by
    obtain ⟨_, _, hm⟩ := h ⟨(), trivial, rfl⟩; simp at hm⟩


/-! ## 8. The three classes form a partition, and the converses quantify over all questions -/

/-- **The classes partition the acts**: every act is exactly one of conservative, properly
restricting, or reopening. -/
theorem act_trichotomy (Γ : Set M) (Γ' : Set M') (π : M' → M) :
    (Conservative Γ Γ' π ∧ ¬ (Restricting Γ Γ' π ∧ ¬ Conservative Γ Γ' π) ∧ ¬ Reopening Γ Γ' π) ∨
    (¬ Conservative Γ Γ' π ∧ (Restricting Γ Γ' π ∧ ¬ Conservative Γ Γ' π) ∧ ¬ Reopening Γ Γ' π) ∨
    (¬ Conservative Γ Γ' π ∧ ¬ (Restricting Γ Γ' π ∧ ¬ Conservative Γ Γ' π) ∧ Reopening Γ Γ' π) := by
  unfold Conservative Restricting Reopening
  by_cases h1 : π '' Γ' ⊆ Γ
  · by_cases h2 : π '' Γ' = Γ
    · exact Or.inl ⟨h2, fun h => h.2 h2, fun h => h h1⟩
    · exact Or.inr (Or.inl ⟨h2, ⟨h1, h2⟩, fun h => h h1⟩)
  · exact Or.inr (Or.inr ⟨fun h => h1 (h ▸ le_rfl), fun h => h1 h.1, h1⟩)

/-- **The converse directions need every question.**  For one fixed question, field inclusion does
not make an act restricting: a constant question cannot see a reopening.  (The converses of
`restricting_iff`, `conservative_iff` use the identity question; they are not claims about a
restricted public question language.) -/
theorem fixed_question_not_restricting :
    ∃ (Γ Γ' : Set Bool), Field Γ' ((fun _ => ()) ∘ id) ⊆ Field Γ (fun _ => ()) ∧
      Reopening Γ Γ' id := by
  refine ⟨{true}, {true, false}, ?_, ?_⟩
  · rintro _ ⟨m, -, rfl⟩; exact ⟨true, rfl, rfl⟩
  · intro h; have := h ⟨false, Or.inr rfl, rfl⟩; simp at this

end Cascade.Supply
