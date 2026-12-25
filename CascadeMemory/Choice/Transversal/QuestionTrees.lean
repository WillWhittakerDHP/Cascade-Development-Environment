import CascadeMemory.Choice.Transversal.Allowance

/-!
# Bounded allowance as a choice of question tree

When a response is available, a family is settleable within an allowance iff some question tree within the same access
and allowance splits every nonempty part without a common acceptable response on the route that part follows
(`settleable_iff_exists_splitOnRoute`).  Over a finite family the minimal such parts are enough
(`fillable_iff_splitOnRoute_obstructions`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal.Allowance

open Settling _root_.Inquiry.Resolution Inquiry.Issues.MentionSome
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

theorem within_shape_iff {A : Set ι} : ∀ (σ : Tree ι O Y) (n : ℕ), (shape σ).Within A n ↔ σ.Within A n
  | .done _, _ => Iff.rfl
  | .ask _ _, 0 => Iff.rfl
  | .ask _ k, n + 1 => and_congr_right fun _ => forall_congr' fun o => within_shape_iff (k o) n

theorem settleable_iff_exists_splitOnRoute [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) : Settleable R t A n Γ ↔ ∃ τ : Tree ι O Unit, τ.Within A n ∧
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t τ S := by
  simp_rw [← fillable_iff_splitOnRoute]
  exact ⟨fun ⟨σ, hw, hs⟩ => ⟨shape σ, (within_shape_iff σ n).2 hw, σ, rfl, hs⟩,
    fun ⟨_, hw, σ, h, hs⟩ => ⟨σ, (within_shape_iff σ n).1 (h ▸ hw), hs⟩⟩

theorem splitOnRoute_mono (t : ι → X → O) {S T : Set X} (h : S ⊆ T) :
    ∀ τ : Tree ι O Unit, splitOnRoute t τ S → splitOnRoute t τ T
  | .done _, hs => hs
  | .ask _ k, hs => hs.imp (Breaks.mono h) fun hs o ho =>
      splitOnRoute_mono t h (k o) (hs o fun x hx => ho x (h hx))

theorem fillable_iff_splitOnRoute_obstructions [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (τ : Tree ι O Unit) {Γ : Set X} (hΓ : Γ.Finite) :
    (∃ σ : Tree ι O Y, shape σ = τ ∧ settles R t σ Γ) ↔
      ∀ S ⊆ Γ, IsObstruction (mentionSome R) S → splitOnRoute t τ S := by
  rw [fillable_iff_splitOnRoute]
  constructor
  · refine fun h S hS ho => h S hS (Set.nonempty_iff_ne_empty.2 ?_) ho.1
    rintro rfl
    exact ho.1 ⟨Classical.arbitrary Y, fun _ hx => hx.elim⟩
  · intro h S hS _ hno
    obtain ⟨T, hT, ho⟩ := exists_obstruction_of_not_mem (hΓ.subset hS) hno
    exact splitOnRoute_mono t hT τ (h T (hT.trans hS) ho)

end Cascade.Choice.Transversal.Allowance
