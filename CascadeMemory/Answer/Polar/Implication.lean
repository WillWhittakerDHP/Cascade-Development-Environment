import CascadeMemory.Answer.Polar.Statuses

/-!
# Statuses of two questions of which one implies the other

If `φ` implies `ψ` on the family, an entailed `φ` makes `ψ` entailed, an excluded `ψ` makes `φ` excluded, and a mixed
`ψ` leaves `φ` mixed or excluded (`statuses_of_imp`).  Sameness at two grains is an instance: `s₁ m = s₂ m` implies
`π m (s₁ m) = π m (s₂ m)`, also when the grain map `π` varies with the alternative `m`.  The converses fail already for
a fixed `π` (`coarse_entailed_fine_not`): coarse sameness can be entailed while fine sameness is excluded or open.
Coarse sameness is in general no function of fine sameness (`coarse_not_function_of_fine`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Polar.Statuses

theorem statuses_of_imp {M : Type} {Γ : Set M} {φ ψ : M → Prop} (h : ∀ m ∈ Γ, φ m → ψ m) :
    (Entailed Γ φ → Entailed Γ ψ) ∧ (Excluded Γ ψ → Excluded Γ φ) ∧ (Mixed Γ ψ → Mixed Γ φ ∨ Excluded Γ φ) := by
  refine ⟨fun e => ⟨e.1, fun m hm => h m hm (e.2 m hm)⟩, fun e => ⟨e.1, fun m hm hφ => e.2 m hm (h m hm hφ)⟩, ?_⟩
  rintro ⟨-, m, hm, hψ⟩
  by_cases hφ : ∃ m, m ∈ Γ ∧ φ m
  · exact .inl ⟨hφ, m, hm, fun e => hψ (h m hm e)⟩
  · exact .inr ⟨⟨m, hm⟩, fun m hm e => hφ ⟨m, hm, e⟩⟩

theorem coarse_entailed_fine_not : ∃ (π : Bool → Unit) (s₁ s₂ : Bool → Bool),
    (Excluded {true} (fun m => s₁ m = s₂ m) ∧ Entailed {true} fun m => π (s₁ m) = π (s₂ m)) ∧
      Mixed Set.univ (fun m => s₁ m = s₂ m) ∧ Entailed Set.univ fun m => π (s₁ m) = π (s₂ m) :=
  ⟨fun _ => (), id, fun _ => false, by simp [Excluded, Entailed, Mixed]⟩

theorem coarse_not_function_of_fine : ∃ (π : Fin 3 → Bool) (s₁ s₂ : Bool → Fin 3),
    ¬ ∃ κ : Prop → Prop, (fun m => π (s₁ m) = π (s₂ m)) = κ ∘ fun m => s₁ m = s₂ m := by
  refine ⟨fun i => decide (i = 2), fun _ => 0, fun m => if m then 1 else 2, ?_⟩
  rintro ⟨κ, h⟩
  have a := congrFun h true
  have b := congrFun h false
  have e : ((0 : Fin 3) = 1) = ((0 : Fin 3) = 2) := by simp
  simp only [Function.comp, if_true, Bool.false_eq_true, if_false] at a b
  rw [e, ← b] at a
  revert a; decide

end Cascade.Answer.Polar.Statuses
