import CascadeMemory.Histories.Time.EditAndSupply
import CascadeMemory.Histories.Time.SimultaneousSteps

/-!
# An edit and a change of supply that change places in a history

Two consecutive steps of one date may change places in a history if the second operation and then the first lead from
the value before the two steps to the value after them (`Hist.exists_swap_steps`).  Here this is applied to an edit and
a change of supply.

An edit that comes just before a change of supply at the same date can be moved after it if the edit is allowed and the
constitution before it has a formed value, both at the new level (`Hist.exists_supply_edit`).  A change of supply that
comes just before an edit can be moved after it if the edit is allowed and the edited constitution has a formed value,
both at the old level (`Hist.exists_edit_supply`).  In `Examples.SwapAtOneValue` the two can change places from one
value and not from another, so `Exchange` fails.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Relation

section
open EditAndSupply
variable {T U V B R O : Type*} [PartialOrder T] {D : SegmentLaw T (U × V)} {Ev : O → U × V → U × V → Prop} {a c : T}
  {x y : U × V} {Ψ : U → Prop} {Φ : V → Prop} {β : V → B} {ρ : V → R} {sup : U → R} {W : B → R → B → Prop}
  {Op : U → U → Prop} {k l : List (Step T O (U × V))} {s₁ s₂ : Step T O (U × V)}

theorem Hist.exists_supply_edit (h : Hist D Ev a c x y) (hl : h.stepList = k ++ s₁ :: s₂ :: l)
    (ht : s₂.time = s₁.time) (h₁ : Ev s₁.op = edit Ψ Φ β ρ sup W) (h₂ : Ev s₂.op = supply Ψ Φ β ρ sup Op)
    (hW : W (β s₁.pre.2) (sup s₁.pre.1) (β s₂.post.2) →
      W (β s₁.pre.2) (sup s₂.post.1) (β s₂.post.2) ∧ Completes Φ β ρ (β s₁.pre.2) (sup s₂.post.1)) :
    ∃ (m : U × V) (h' : Hist D Ev a c x y),
      h'.stepList = k ++ ⟨s₁.time, s₂.op, s₁.pre, m⟩ :: ⟨s₁.time, s₁.op, m, s₂.post⟩ :: l ∧
      ∀ u v, u ≠ s₁.time → (h'.Visits u v ↔ h.Visits u v) := by
  have H := h.comp_of_steps hl ht
  rw [h₁, h₂] at H
  obtain ⟨m, h3, h4⟩ := supply_edit_iff.2 ((edit_supply_iff.1 H).imp_right fun h => hW h.1)
  exact ⟨m, h.exists_swap_steps hl ht (h₂ ▸ h3) (h₁ ▸ h4)⟩

theorem Hist.exists_edit_supply (h : Hist D Ev a c x y) (hl : h.stepList = k ++ s₁ :: s₂ :: l)
    (ht : s₂.time = s₁.time) (h₁ : Ev s₁.op = supply Ψ Φ β ρ sup Op) (h₂ : Ev s₂.op = edit Ψ Φ β ρ sup W)
    (hW : W (β s₁.pre.2) (sup s₂.post.1) (β s₂.post.2) →
      W (β s₁.pre.2) (sup s₁.pre.1) (β s₂.post.2) ∧ Completes Φ β ρ (β s₂.post.2) (sup s₁.pre.1)) :
    ∃ (m : U × V) (h' : Hist D Ev a c x y),
      h'.stepList = k ++ ⟨s₁.time, s₂.op, s₁.pre, m⟩ :: ⟨s₁.time, s₁.op, m, s₂.post⟩ :: l ∧
      ∀ u v, u ≠ s₁.time → (h'.Visits u v ↔ h.Visits u v) := by
  have H := h.comp_of_steps hl ht
  rw [h₁, h₂] at H
  obtain ⟨m, h3, h4⟩ := edit_supply_iff.2 ((supply_edit_iff.1 H).imp_right fun h => hW h.1)
  exact ⟨m, h.exists_swap_steps hl ht (h₂ ▸ h3) (h₁ ▸ h4)⟩

end

namespace Examples.SwapAtOneValue

open EditAndSupply

/-- The operation `false` is the edit, which widens the range of the receiver; `true` is the change of supply, which
raises the level by one.  The level `2` is possible only in the wide range. -/
def step (o : Bool) : Fin 3 × (Bool × Fin 3) → Fin 3 × (Bool × Fin 3) → Prop :=
  if o then supply (fun _ => True) (fun v => v.2 = 2 → v.1 = true) Prod.fst Prod.snd id
    fun u u' => u.val + 1 = u'.val
  else edit (fun _ => True) (fun v => v.2 = 2 → v.1 = true) Prod.fst Prod.snd id
    fun _ _ b' => b' = true

theorem swap_from_zero_not_one :
    (∀ z, Comp (step false) (step true) (0, false, 0) z → Comp (step true) (step false) (0, false, 0) z) ∧
      Comp (step false) (step true) (0, false, 0) (1, true, 1) ∧
      Comp (step false) (step true) (1, false, 1) (2, true, 2) ∧
      ¬ Comp (step true) (step false) (1, false, 1) (2, true, 2) ∧ ¬ Exchange step false true := by
  have low : ∀ z, Comp (step false) (step true) (0, false, 0) z → Comp (step true) (step false) (0, false, 0) z := by
    simp only [step, if_true, Bool.false_eq_true, if_false, edit_supply_iff, supply_edit_iff]
    unfold Joint Completes
    dsimp only [id]
    decide
  have high : Comp (step false) (step true) (0, false, 0) (1, true, 1) ∧
      Comp (step false) (step true) (1, false, 1) (2, true, 2) ∧
      ¬ Comp (step true) (step false) (1, false, 1) (2, true, 2) := by
    simp only [step, if_true, Bool.false_eq_true, if_false, edit_supply_iff, supply_edit_iff]
    unfold Joint Completes
    dsimp only [id]
    decide
  exact ⟨low, high.1, high.2.1, high.2.2, fun H => high.2.2 (H _ _ high.2.1)⟩

end Examples.SwapAtOneValue

end Cascade.Histories.Time
