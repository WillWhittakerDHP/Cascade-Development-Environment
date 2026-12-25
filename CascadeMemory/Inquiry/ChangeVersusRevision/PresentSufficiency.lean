import CascadeMemory.Histories.Records.Retention

/-!
# When the present determines the effect of grounds about the past

For a prior `A₀` and a family `Ψ` of grounds about the earlier time, the present determines the effect of every `ψ ∈ Ψ`
over lawful history attributions with past in `A₀` iff every `ψ ∈ Ψ` is constant on each `A₀ ∩ pred τ w'`
(`present_sufficient_on_grounds_iff`); such a ground acts as a fixed ground about the present
(`present_ground_fixed`).  This is `Histories.Records.reading_congr_iff` for the later state itself as the reading.

* The case `A₀ = univ` is `present_sufficient_grounds_iff`.
* When `Ψ` holds all grounds the condition is backward determinism of the law on `A₀` (`all_grounds_constant_iff`,
  `present_sufficient_on_iff`, `present_sufficient_iff`).
* The book-and-magazine law `onlyBook` is not backward-deterministic (`Table.onlyBook_not_backward`).  The present
  determines the effect of "the magazine was on the table" and not that of "the book was on the table"
  (`Examples.MagazineTable.present_sufficient_magazine`).  On the prior `A`, "exactly one is on the table", the law is
  backward-deterministic, and the present determines the effect of every ground about the past
  (`Table.present_sufficient_on_A`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

open Histories.Records

variable {W : Type}

theorem present_sufficient_on_grounds_iff' (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' → (w ∈ ψ ↔ v ∈ ψ)) := by
  have key (ψ : Set W) := reading_congr_iff τ A₀ (id : W → W) ψ
  simp only [admissible_iff_lawful_before, adm_eq_inter_before, R_id_eq_present, P_id_eq_inter_pred] at key
  exact ⟨fun h ψ hψ w' w hw v hv a b =>
      (key ψ).1 (fun H H' x y z => h H H' x y z ψ hψ) w' w ⟨hw, a⟩ v ⟨hv, b⟩,
    fun h H H' x y z ψ hψ => (key ψ).2 (fun w' w hw v hv => h ψ hψ w' w hw.1 v hv.1 hw.2 hv.2) H H' x y z⟩

theorem present_sufficient_on_grounds_iff (τ : W → W → Prop) (A₀ : Set W) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', A₀ ∩ pred τ w' ⊆ ψ ∨ A₀ ∩ pred τ w' ∩ ψ = ∅) := by
  rw [present_sufficient_on_grounds_iff']
  refine forall₂_congr fun ψ _ => forall_congr' fun w' => ?_
  rw [constant_on_iff]
  constructor
  · intro h w hw v hv; exact h w hw.1 v hv.1 hw.2 hv.2
  · intro h w hw v hv htw htv; exact h w ⟨hw, htw⟩ v ⟨hv, htv⟩

theorem present_sufficient_grounds_iff (τ : W → W → Prop) (Ψ : Set (Set W)) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ ∈ Ψ, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ ψ ∈ Ψ, ∀ w', pred τ w' ⊆ ψ ∨ pred τ w' ∩ ψ = ∅) := by
  have hb : before (Set.univ : Set W) = Set.univ := by ext h; simp [before]
  have e := present_sufficient_on_grounds_iff τ Set.univ Ψ
  simp only [hb, Set.inter_univ, Set.univ_inter] at e
  exact e

theorem all_grounds_constant_iff (τ : W → W → Prop) (A₀ : Set W) :
    (∀ ψ ∈ (Set.univ : Set (Set W)), ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' →
        (w ∈ ψ ↔ v ∈ ψ)) ↔
      (∀ w ∈ A₀, ∀ v ∈ A₀, ∀ w', τ w w' → τ v w' → w = v) := by
  constructor
  · intro h w hw v hv w' htw htv
    exact ((h {w} trivial w' w hw v hv htw htv).mp rfl).symm
  · intro h ψ _ w' w hw v hv htw htv
    rw [h w hw v hv w' htw htv]

theorem present_sufficient_on_iff (τ : W → W → Prop) (A₀ : Set W) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ ∩ before A₀ → H' ⊆ lawful τ ∩ before A₀ →
        present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w ∈ A₀, ∀ v ∈ A₀, ∀ w', τ w w' → τ v w' → w = v) := by
  simpa using (present_sufficient_on_grounds_iff' τ A₀ Set.univ).trans (all_grounds_constant_iff τ A₀)

theorem present_sufficient_iff (τ : W → W → Prop) :
    (∀ H H' : Set (W × W), H ⊆ lawful τ → H' ⊆ lawful τ → present H = present H' →
        ∀ ψ : Set W, present (H ∩ before ψ) = present (H' ∩ before ψ)) ↔
      (∀ w v w', τ w w' → τ v w' → w = v) := by
  have hb : before (Set.univ : Set W) = Set.univ := rfl
  simpa [hb] using present_sufficient_on_iff τ Set.univ

theorem present_ground_fixed (τ : W → W → Prop) (A₀ ψ : Set W)
    (hc : ∀ w', ∀ w ∈ A₀, ∀ v ∈ A₀, τ w w' → τ v w' → (w ∈ ψ ↔ v ∈ ψ))
    (H : Set (W × W)) (hH : H ⊆ lawful τ ∩ before A₀) :
    present (H ∩ before ψ) = present H ∩ {w' | ∀ w ∈ A₀, τ w w' → w ∈ ψ} := by
  have h := R_adm_eq_inter τ A₀ (id : W → W) ψ
    (by simpa [P_id_eq_inter_pred, pred, and_imp] using fun y a ha h b hb h' => hc y a ha b hb h h') H
    ((admissible_iff_lawful_before τ A₀ H).2 hH)
  simpa [P_id_eq_inter_pred, pred, Set.subset_def, adm_eq_inter_before, R_id_eq_present, and_imp] using h

/-! ## The book and the magazine -/

theorem Table.onlyBook_not_backward :
    ¬ ∀ w v w' : Examples.BookTable.C,
      Examples.BookTable.onlyBook w w' → Examples.BookTable.onlyBook v w' → w = v := by
  intro h
  have := h (true, false) (false, false) (true, false) rfl rfl
  simp at this

theorem Table.onlyBook_backward_on_A :
    ∀ w ∈ Examples.BookTable.A, ∀ v ∈ Examples.BookTable.A, ∀ w' : Examples.BookTable.C,
      Examples.BookTable.onlyBook w w' → Examples.BookTable.onlyBook v w' → w = v := by
  rintro ⟨b, m⟩ hw ⟨b', m'⟩ hv ⟨x, y⟩ h1 h2
  simp only [Examples.BookTable.A, Examples.BookTable.onlyBook, Set.mem_ofPred_eq] at hw hv h1 h2
  subst h1; subst h2
  cases b <;> cases b' <;> cases y <;>
    first | rfl | exact absurd rfl hw | exact absurd rfl hv

theorem Table.present_sufficient_on_A :
    ∀ H H' : Set (Examples.BookTable.C × Examples.BookTable.C),
      H ⊆ lawful Examples.BookTable.onlyBook ∩ before Examples.BookTable.A →
      H' ⊆ lawful Examples.BookTable.onlyBook ∩ before Examples.BookTable.A → present H = present H' →
      ∀ ψ : Set Examples.BookTable.C, present (H ∩ before ψ) = present (H' ∩ before ψ) :=
  (present_sufficient_on_iff _ _).mpr Table.onlyBook_backward_on_A

namespace Examples.MagazineTable

/-- The magazine is on the table. -/
def magOn : Set BookTable.C := {w | w.2 = true}

theorem present_sufficient_magazine :
    (∀ H H' : Set (BookTable.C × BookTable.C),
        H ⊆ lawful BookTable.onlyBook → H' ⊆ lawful BookTable.onlyBook → present H = present H' →
        ∀ ψ ∈ ({magOn} : Set (Set BookTable.C)), present (H ∩ before ψ) = present (H' ∩ before ψ)) ∧
      ¬ (∀ H H' : Set (BookTable.C × BookTable.C), H ⊆ lawful BookTable.onlyBook → H' ⊆ lawful BookTable.onlyBook →
        present H = present H' →
        ∀ ψ ∈ ({BookTable.bookOn} : Set (Set BookTable.C)), present (H ∩ before ψ) = present (H' ∩ before ψ)) := by
  constructor
  · rw [present_sufficient_grounds_iff]
    intro ψ hψ w'
    rw [Set.mem_singleton_iff] at hψ; subst hψ
    rw [constant_on_iff]
    intro w hw v hv
    simp only [pred, BookTable.onlyBook, Set.mem_ofPred_eq] at hw hv
    simp only [magOn, Set.mem_ofPred_eq, ← hw, ← hv]
  · rw [present_sufficient_grounds_iff]
    intro h
    have := (constant_on_iff _ _).mp (h BookTable.bookOn rfl (true, false)) (true, false) rfl
      (false, false) rfl
    simp [BookTable.bookOn] at this

end Examples.MagazineTable

end Cascade.Inquiry.ChangeVersusRevision
