import Cascade.Assembly

/-!
# Shared witnesses drawn from given classes of local sets

Every compatibility is represented by shared witnesses indexed by the inside parts (`setRep_inside`).  If the inside
parts carrying each witness must form a set in `𝓐` and the outside parts a set in `𝓑`, a compatibility is represented
iff each compatible pair lies in a rectangle of such sets whose pairs are all compatible (`setRep_classes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.WitnessClasses

variable {X Y : Type}

theorem setRep_inside (K : X → Y → Prop) (x : X) (y : Y) : K x y ↔ (({x} : Set X) ∩ {x' | K x' y}).Nonempty := by
  simp

theorem setRep_classes_iff (K : X → Y → Prop) (𝓐 : Set (Set X)) (𝓑 : Set (Set Y)) :
    (∃ (I : Type) (ι : X → Set I) (κ : Y → Set I), (∀ w, {x | w ∈ ι x} ∈ 𝓐 ∧ {y | w ∈ κ y} ∈ 𝓑) ∧
        ∀ x y, K x y ↔ (ι x ∩ κ y).Nonempty) ↔
      ∀ x y, K x y → ∃ A ∈ 𝓐, ∃ B ∈ 𝓑, x ∈ A ∧ y ∈ B ∧ ∀ a ∈ A, ∀ b ∈ B, K a b := by
  constructor
  · rintro ⟨I, ι, κ, hw, h⟩ x y hK
    obtain ⟨w, hx, hy⟩ := (h x y).1 hK
    exact ⟨_, (hw w).1, _, (hw w).2, hx, hy, fun a ha b hb => (h a b).2 ⟨w, ha, hb⟩⟩
  · intro h
    refine ⟨{r : Set X × Set Y // r.1 ∈ 𝓐 ∧ r.2 ∈ 𝓑 ∧ ∀ a ∈ r.1, ∀ b ∈ r.2, K a b},
      fun x => {r | x ∈ r.1.1}, fun y => {r | y ∈ r.1.2}, fun r => ⟨r.2.1, r.2.2.1⟩, fun x y => ⟨fun hK => ?_, ?_⟩⟩
    · obtain ⟨A, hA, B, hB, hx, hy, hAB⟩ := h x y hK
      exact ⟨⟨(A, B), hA, hB, hAB⟩, hx, hy⟩
    · rintro ⟨r, hx, hy⟩
      exact r.2.2.2 x hx y hy

end Cascade.Assembly.Surgery.WitnessClasses
