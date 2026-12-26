import CascadeMemory.Family.UpperSets.MinimalMembers
import CascadeMemory.Support.Comparisons.Menus
import CascadeMemory.Histories.Records.WithdrawnGrounds
import Mathlib.Data.ENat.Basic

set_option autoImplicit false

namespace MinimalReading

open Cascade.Family.UpperSets.MinimalMembers Cascade.Support.Comparisons Cascade.Histories.Records
open scoped Classical

/-! ## The common argument: each member on `M` lies above a minimal one -/

theorem iff_minimal_of_exists_minimal {α : Type*} [Preorder α] {M U V : Set α} (hM : IsLowerSet M)
    (eU : ∀ x ∈ M, x ∈ U → ∃ m ≤ x, Minimal (· ∈ U) m) (eV : ∀ x ∈ M, x ∈ V → ∃ m ≤ x, Minimal (· ∈ V) m)
    (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (∀ x ∈ M, (x ∈ U ↔ x ∈ V)) ↔ ∀ x ∈ M, (Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) := by
  have one {U V : Set α} (h : ∀ x ∈ M, (x ∈ U ↔ x ∈ V)) {x} (hx : x ∈ M) (hm : Minimal (· ∈ U) x) :
      Minimal (· ∈ V) x :=
    ⟨(h x hx).1 hm.1, fun y hy hle => hm.2 ((h y (hM hle hx)).2 hy) hle⟩
  refine ⟨fun h x hx => ⟨one h hx, one (fun x hx => (h x hx).symm) hx⟩, fun h x hx => ⟨fun hxU => ?_, fun hxV => ?_⟩⟩
  · obtain ⟨m, hle, hm⟩ := eU x hx hxU
    exact hV hle ((h m (hM hle hx)).1 hm).1
  · obtain ⟨m, hle, hm⟩ := eV x hx hxV
    exact hU hle ((h m (hM hle hx)).2 hm).1

theorem exists_minimal_of_wellFoundedOn {α : Type*} [Preorder α] {M U : Set α} (hM : IsLowerSet M)
    (hw : M.WellFoundedOn (· < ·)) : ∀ x ∈ M, x ∈ U → ∃ m ≤ x, Minimal (· ∈ U) m := fun x hx => by
  refine hw.induction (P := fun x => x ∈ U → ∃ m ≤ x, Minimal (· ∈ U) m) hx fun x hx ih hxU => ?_
  by_cases hm : Minimal (· ∈ U) x
  · exact ⟨x, le_rfl, hm⟩
  · obtain ⟨y, hlt, hy⟩ := exists_lt_of_not_minimal hxU hm
    obtain ⟨m, hmy, hm⟩ := ih y (hM hlt.le hx) hlt hy
    exact ⟨m, hmy.trans hlt.le, hm⟩

theorem wellFounded_from_common {α : Type*} [Preorder α] {M U V : Set α} (hM : IsLowerSet M)
    (hw : M.WellFoundedOn (· < ·)) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (∀ x ∈ M, (x ∈ U ↔ x ∈ V)) ↔ ∀ x ∈ M, (Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) :=
  iff_minimal_of_exists_minimal hM (exists_minimal_of_wellFoundedOn hM hw) (exists_minimal_of_wellFoundedOn hM hw) hU hV

theorem upperClosure_from_common {α : Type*} [PartialOrder α] {F G : Set α}
    (hF : ∀ a ∈ F, ∃ b ≤ a, Minimal (· ∈ F) b) (hG : ∀ a ∈ G, ∃ b ≤ a, Minimal (· ∈ G) b) :
    upperClosure F = upperClosure G ↔ ∀ m, Minimal (· ∈ F) m ↔ Minimal (· ∈ G) m := by
  have e {F : Set α} (hF : ∀ a ∈ F, ∃ b ≤ a, Minimal (· ∈ F) b) :
      ∀ x ∈ Set.univ, x ∈ (upperClosure F : Set α) → ∃ m ≤ x, Minimal (· ∈ (upperClosure F : Set α)) m := by
    rintro x - ⟨a, ha, hax⟩
    obtain ⟨b, hba, hb⟩ := hF a ha
    exact ⟨b, hba.trans hax, (minimal_upperClosure_iff F b).2 hb⟩
  have h := iff_minimal_of_exists_minimal isLowerSet_univ (e hF) (e hG) (upperClosure F).upper (upperClosure G).upper
  have h' : upperClosure F = upperClosure G ↔ ∀ x ∈ Set.univ,
      (x ∈ (upperClosure F : Set α) ↔ x ∈ (upperClosure G : Set α)) := by
    simp only [Set.mem_univ, true_imp_iff]
    exact SetLike.ext_iff
  refine h'.trans (h.trans ?_)
  simp only [Set.mem_univ, true_imp_iff]
  exact forall_congr' fun m => iff_congr (minimal_upperClosure_iff F m) (minimal_upperClosure_iff G m)

/-! ## The finite condition gives the well-founded one -/

theorem wellFoundedOn_of_finite_Iic {α : Type*} [Preorder α] {M : Set α} (hf : ∀ K ∈ M, (Set.Iic K).Finite) :
    M.WellFoundedOn (· < ·) :=
  Subrelation.wf (r := fun a b : M => (Set.Iic a.1).ncard < (Set.Iic b.1).ncard)
    (fun {_ b} h => Set.ncard_lt_ncard (Set.Iic_ssubset_Iic.2 h) (hf b b.2))
    (measure fun a : M => (Set.Iic a.1).ncard).wf

theorem agree_from_wellFounded {X : Type} [PartialOrder X] {M U V : Set X} (hM : IsLowerSet M)
    (hf : ∀ K ∈ M, (Set.Iic K).Finite) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    Agree M U V ↔ ∀ K ∈ M, (Minimal (· ∈ U) K ↔ Minimal (· ∈ V) K) :=
  forall_mem_iff_iff_minimal hM (wellFoundedOn_of_finite_Iic hf) hU hV

/-- The finite form in every universe and for preorders. -/
theorem iff_minimal_of_finite_Iic {α : Type*} [Preorder α] {M U V : Set α} (hM : IsLowerSet M)
    (hf : ∀ K ∈ M, (Set.Iic K).Finite) (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (∀ x ∈ M, (x ∈ U ↔ x ∈ V)) ↔ ∀ x ∈ M, (Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) :=
  forall_mem_iff_iff_minimal hM (wellFoundedOn_of_finite_Iic hf) hU hV

/-! ## Withdrawn grounds -/

theorem surv_from_wellFounded {Hist Y : Type*} {v : Hist → Y} {H H' : Set Hist} {A : Finset (Set Hist)} {n : ℕ} :
    (∀ S : Finset (Set Hist), S.card ≤ n → surv v H (A \ S) = surv v H' (A \ S)) ↔
      ∀ y, ∀ S : Finset (Set Hist), S.card ≤ n →
        (Minimal (fun S => y ∈ surv v H (A \ S)) S ↔ Minimal (fun S => y ∈ surv v H' (A \ S)) S) := by
  have up (H : Set Hist) (y : Y) : IsUpperSet {S : Finset (Set Hist) | y ∈ surv v H (A \ S)} := fun S T h hS => by
    obtain ⟨x, hx, hy, hs⟩ := mem_surv_sdiff_iff.1 hS
    exact mem_surv_sdiff_iff.2 ⟨x, hx, hy, hs.trans h⟩
  have key (y : Y) := forall_mem_iff_iff_minimal (M := {S : Finset (Set Hist) | S.card ≤ n})
    (fun _ _ hle h => (Finset.card_le_card hle).trans h) (wellFounded_lt.wellFoundedOn) (up H y) (up H' y)
  exact ⟨fun h y => (key y).1 fun S hS => Set.ext_iff.1 (h S hS) y,
    fun h S hS => Set.ext fun y => (key y).2 (h y) S hS⟩

/-- From the finite form: only for histories in `Type`. -/
theorem surv_from_agree {Hist : Type} {Y : Type*} {v : Hist → Y} {H H' : Set Hist} {A : Finset (Set Hist)} {n : ℕ} :
    (∀ S : Finset (Set Hist), S.card ≤ n → surv v H (A \ S) = surv v H' (A \ S)) ↔
      ∀ y, ∀ S : Finset (Set Hist), S.card ≤ n →
        (Minimal (fun S => y ∈ surv v H (A \ S)) S ↔ Minimal (fun S => y ∈ surv v H' (A \ S)) S) := by
  have up (H : Set Hist) (y : Y) : IsUpperSet {S : Finset (Set Hist) | y ∈ surv v H (A \ S)} := fun S T h hS => by
    obtain ⟨x, hx, hy, hs⟩ := mem_surv_sdiff_iff.1 hS
    exact mem_surv_sdiff_iff.2 ⟨x, hx, hy, hs.trans h⟩
  have key (y : Y) := agree_iff_minimal_of_isLowerSet (M := {S : Finset (Set Hist) | S.card ≤ n})
    (fun _ _ hle h => (Finset.card_le_card hle).trans h) (fun S _ => Set.finite_Iic S) (up H y) (up H' y)
  exact ⟨fun h y => (key y).1 fun S hS => Set.ext_iff.1 (h S hS) y,
    fun h S hS => Set.ext fun y => (key y).2 (h y) S hS⟩

/-- The only user of the finite form, from the well-founded one. -/
theorem delMenu_from_wellFounded {C : Type} [Fintype C] [DecidableEq C] {h : ℕ} {U V : Set (Finset C)}
    (hU : IsUpperSet U) (hV : IsUpperSet V) :
    Agree (delMenu h) U V ↔
      ∀ Y : Finset C, Y.card ≤ h → (Minimal (Destructive U) Y ↔ Minimal (Destructive V) Y) :=
  agree_delMenu_iff.trans <| forall_mem_iff_iff_minimal (M := {Y : Finset C | Y.card ≤ h})
    (U := {Y : Finset C | Destructive U Y}) (V := {Y : Finset C | Destructive V Y})
    (fun _ _ hle hY => (Finset.card_le_card hle).trans hY) wellFounded_lt.wellFoundedOn
    (fun _ _ => destructive_mono hU) (fun _ _ => destructive_mono hV)

/-! ## Separations -/

/-- A partial order in `Type`, well founded, with infinitely many elements below one: the finite form does not apply. -/
theorem wellFounded_not_finite : (Set.univ : Set ℕ∞).WellFoundedOn (· < ·) ∧
    ¬ ∀ K ∈ (Set.univ : Set ℕ∞), (Set.Iic K).Finite := by
  refine ⟨wellFounded_lt.wellFoundedOn, fun h => ?_⟩
  have h := h ⊤ trivial
  rw [Set.Iic_top] at h
  exact Set.infinite_univ h

/-- The common form applies where the order is not well founded. -/
theorem exists_minimal_not_wellFounded : ¬ (Set.univ : Set ℤ).WellFoundedOn (· < ·) ∧
    ∀ k : ℤ, ∀ x ∈ (Set.univ : Set ℤ), x ∈ Set.Ici k → ∃ m ≤ x, Minimal (· ∈ Set.Ici k) m := by
  refine ⟨fun h => ?_, fun k x _ hx => ⟨k, hx, Set.self_mem_Ici, fun y hy _ => hy⟩⟩
  obtain ⟨m, _, hm⟩ := exists_minimal_of_wellFoundedOn (U := Set.univ) isLowerSet_univ h 0 trivial trivial
  have := hm.2 (Set.mem_univ (m - 1)) (by omega)
  omega

/-- Without minimal members the criterion fails for upper sets of a partial order. -/
theorem needs_minimal_members : ∃ U V : Set ℤ, IsUpperSet U ∧ IsUpperSet V ∧
    (∀ x, Minimal (· ∈ U) x ↔ Minimal (· ∈ V) x) ∧ ¬ ∀ x, (x ∈ U ↔ x ∈ V) := by
  refine ⟨Set.univ, ∅, isUpperSet_univ, isUpperSet_empty, fun x => iff_of_false (fun h => ?_) fun h => h.1, fun h =>
    (h 0).1 trivial⟩
  have := h.2 (Set.mem_univ (x - 1)) (by omega)
  omega

end MinimalReading
