import CascadeMemory.Answer.Setting.Sum

/-!
# Catalogues and the scope report through a sum of settings

`sumCatalogue` numbers the premises of a question of summand `i` as the catalogue of summand `i` does.  `askScoped` in
the sum agrees with `askScoped` in the summand: the reply is the summand's reply through `upOut`; the scope and the
single removals say the same, answers tagged by the index and refusals related up to their trial logs (`RefLift`).
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.SettingSum

open Cascade.Answer

variable {ι : Type} [DecidableEq ι] {S : ι → Setting} [Repr ι] {name : String} {is : List ι}
  {complete : ∀ i, i ∈ is} {nodup : is.Nodup}

/-- **The catalogue of the sum**: the summand's premises. -/
def sumCatalogue (C : ∀ i, Catalogue (S i)) : Catalogue (sum S name is complete nodup) where
  size := fun Q => (C Q.1).size Q.2
  keep := fun Q K => (⟨Q.1, (C Q.1).keep Q.2 K⟩ : Σ j, (S j).Q)
  keep_all := by
    rintro ⟨i, q⟩
    show (⟨i, (C i).keep q (fun _ => true)⟩ : Σ j, (S j).Q) = ⟨i, q⟩
    rw [(C i).keep_all]
  keep_congr := by
    rintro ⟨i, q⟩ K K' h
    show (⟨i, (C i).keep q K⟩ : Σ j, (S j).Q) = ⟨i, (C i).keep q K'⟩
    rw [(C i).keep_congr q K K' h]

instance sumDecA [∀ i, DecidableEq (S i).A] : DecidableEq (sum S name is complete nodup).A :=
  inferInstanceAs (DecidableEq (Σ i, (S i).A))

/-- Refusals related up to their trial logs. -/
inductive RefLift {κ κ' : Type} : Refusal κ → Refusal κ' → Prop
  | invalid (d : Decline) : RefLift (.invalid d) (.invalid d)
  | allDeclined (t : List (κ × Decline)) (t' : List (κ' × Decline)) : RefLift (.allDeclined t) (.allDeclined t')

variable (S) in
/-- A scope of the sum and a scope of summand `i` that say the same, answers tagged by `i`, refusals
related up to their trial logs. -/
inductive ScopeLift (i : ι) : Scope (Σ j, (S j).Id) (Σ j, (S j).A) → Scope (S i).Id (S i).A → Prop
  | onlyWarranted : ScopeLift i .onlyWarranted .onlyWarranted
  | warranted : ScopeLift i .warranted .warranted
  | restsOnAdded (b : (S i).A) : ScopeLift i (.restsOnAdded ⟨i, b⟩) (.restsOnAdded b)
  | dependsOnUnclassified (b : (S i).A) :
      ScopeLift i (.dependsOnUnclassified ⟨i, b⟩) (.dependsOnUnclassified b)
  | notAnalysed (r : Refusal (Σ j, (S j).Id)) (r' : Refusal (S i).Id) :
      RefLift r r' → ScopeLift i (.notAnalysed r) (.notAnalysed r')
  | noAnswer : ScopeLift i .noAnswer .noAnswer

variable (S) in
/-- A single removal of the sum and of summand `i` that say the same. -/
inductive AblLift (i : ι) : Ablation (Σ j, (S j).Id) (Σ j, (S j).A) → Ablation (S i).Id (S i).A → Prop
  | needed (b : (S i).A) : AblLift i (.needed ⟨i, b⟩) (.needed b)
  | dispensable : AblLift i .dispensable .dispensable
  | notRun (r : Refusal (Σ j, (S j).Id)) (r' : Refusal (S i).Id) :
      RefLift r r' → AblLift i (.notRun r) (.notRun r')

variable [∀ i, DecidableEq (S i).A]

theorem sum_scopeOf (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) (a : (S i).A) :
    ScopeLift S i
      (Setting.scopeOf (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags ⟨i, a⟩)
      (Setting.scopeOf (C i) (P i) q tags a) := by
  unfold Setting.scopeOf
  dsimp only [sumCatalogue]
  rw [sum_askWith, sum_askWith]
  by_cases hall : (List.range ((C i).size q)).all (warrantedSet tags) = true
  · simp only [hall, ↓reduceIte]; exact .onlyWarranted
  simp only [hall, Bool.false_eq_true, ↓reduceIte]
  cases hw : (S i).askWith (P i) ((C i).keep q (warrantedSet tags)) with
  | refused rf =>
    cases rf with
    | invalid d => exact .notAnalysed _ _ (.invalid d)
    | allDeclined t => exact .notAnalysed _ _ (.allDeclined _ t)
  | answered b r0 =>
    simp only [upOut]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      split
      · exact .warranted
      · rename_i hne; exact absurd rfl hne
    simp only [hba, ↓reduceIte]
    split
    · rename_i he; exact absurd (eq_of_heq (Sigma.mk.inj he).2) hba
    by_cases hany : (List.range ((C i).size q)).any (fun k => statusAt tags k == .unknown) = true
    · simp only [hany, ↓reduceIte]
      cases hu : (S i).askWith (P i) ((C i).keep q (unaddedSet tags)) with
      | refused rf =>
        cases rf with
        | invalid d => exact .notAnalysed _ _ (.invalid d)
        | allDeclined t => exact .notAnalysed _ _ (.allDeclined _ t)
      | answered c r1 =>
        simp only [upOut]
        by_cases hca : c = a
        · subst hca
          simp only [↓reduceIte]
          split
          · exact .dependsOnUnclassified b
          · rename_i hne; exact absurd rfl hne
        · simp only [hca, ↓reduceIte]
          split
          · rename_i he; exact absurd (eq_of_heq (Sigma.mk.inj he).2) hca
          · exact .restsOnAdded c
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]; exact .restsOnAdded b

theorem sum_ablate (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (a : (S i).A) (k : Nat) :
    AblLift S i (Setting.ablate (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ ⟨i, a⟩ k)
      (Setting.ablate (C i) (P i) q a k) := by
  unfold Setting.ablate
  dsimp only [sumCatalogue]
  rw [sum_askWith]
  cases h : (S i).askWith (P i) ((C i).keep q (allBut k)) with
  | refused rf =>
    cases rf with
    | invalid d => exact .notRun _ _ (.invalid d)
    | allDeclined t => exact .notRun _ _ (.allDeclined _ t)
  | answered b r0 =>
    simp only [upOut]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      split
      · exact .dispensable
      · rename_i hne; exact absurd rfl hne
    · simp only [hba, ↓reduceIte]
      split
      · rename_i he; exact absurd (eq_of_heq (Sigma.mk.inj he).2) hba
      · exact .needed b

theorem sum_askScoped_reply (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) :
    (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).reply =
      upOut S is P i q (Setting.askScoped (C i) (P i) q tags).reply := by
  have e1 := Setting.askScoped_reply (S := sum S name is complete nodup) (C := sumCatalogue C) (p := P)
    (q := ⟨i, q⟩) (tags := tags)
  have e2 := Setting.askScoped_reply (C := C i) (p := P i) (q := q) (tags := tags)
  rw [e2]; exact e1.trans (sum_askWith P i q)

theorem sum_askScoped_scope (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) :
    ScopeLift S i (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).scope
      (Setting.askScoped (C i) (P i) q tags).scope := by
  cases h : (S i).askWith (P i) q with
  | answered a r0 =>
    rw [Setting.askScoped_scope_of_answered h,
      Setting.askScoped_scope_of_answered ((sum_askWith_answered_iff (name := name) (complete := complete)
        (nodup := nodup)).2 h)]
    exact sum_scopeOf C P i q tags a
  | refused rf =>
    have h2 : (sum S name is complete nodup).askWith P ⟨i, q⟩ = upOut S is P i q (.refused rf) := by
      rw [sum_askWith, h]
    have h3 : ∃ r', (sum S name is complete nodup).askWith P ⟨i, q⟩ = .refused r' := by
      rw [h2]; cases rf <;> exact ⟨_, rfl⟩
    rw [(Setting.scope_noAnswer_iff (C := C i) (p := P i) (q := q) (tags := tags)).2 ⟨rf, h⟩,
      (Setting.scope_noAnswer_iff (S := sum S name is complete nodup) (C := sumCatalogue C) (p := P)
        (q := ⟨i, q⟩) (tags := tags)).2 h3]
    exact .noAnswer

theorem sum_askScoped_ablations (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) :
    List.Forall₂ (fun x y => x.1 = y.1 ∧ AblLift S i x.2 y.2)
      (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).ablations
      (Setting.askScoped (C i) (P i) q tags).ablations := by
  cases h : (S i).askWith (P i) q with
  | answered a r0 =>
    rw [Setting.askScoped_ablations_of_answered h,
      Setting.askScoped_ablations_of_answered ((sum_askWith_answered_iff (name := name) (complete := complete)
        (nodup := nodup)).2 h)]
    unfold Setting.ablations
    exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun k _ => ⟨rfl, sum_ablate C P i q a k⟩))
  | refused rf =>
    have hs : (Setting.askScoped (C i) (P i) q tags).ablations = [] := by
      unfold Setting.askScoped; rw [h]
    have h2 : (sum S name is complete nodup).askWith P ⟨i, q⟩ = upOut S is P i q (.refused rf) := by
      rw [sum_askWith, h]
    have hS : (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).ablations
        = [] := by
      unfold Setting.askScoped; rw [h2]; cases rf <;> rfl
    rw [hs, hS]; exact .nil

end Cascade.Answer.SettingSum
