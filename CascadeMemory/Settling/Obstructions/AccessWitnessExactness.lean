import CascadeMemory.Settling.Obstructions.AccessWitnessBound
import CascadeMemory.Withdrawal.MinimalLosses

open Cascade.Inquiry.Issues.ObstructionBreaking (KWitnessed)


/-!
# The witness bound under further access, and the blocker duality

* `witness_bound_without_kWitnessed`: `KWitnessed k` is sufficient and not necessary for the bound of
  `witness_bound_iff` (AllBut on `Fin 3`, identity test accessible).
* `KWitnessedOn.anti_access`: a `k` that serves for some accessible tests serves for more.
* `minimal_aObstruction_needs_response`: `minimal_aObstruction_iff` fails without `Nonempty Y`.
* `obstruction_not_certificate_under_access`: a minimal non-member of `mentionSome R` need not be an
  impossibility certificate once tests are accessible (AllBut on `Fin 3` is settleable in 1 reading).
* `minimals_blocker_minimals`: over a finite carrier the complements of `Max Uᶜ` are exactly the minimal
  transversals of the obstructions `Min U` (Edmonds–Fulkerson).  Over `ℕ` a transversal of `Min U` need not be one of
  `U` (`blocker_minimals_infinite`, `U` = infinite sets); `Withdrawal.blocker_minimals_eq_iff` gives the exact
  condition on any carrier.
-/

namespace Cascade.Settling.Obstructions.AccessWitness

open _root_.Inquiry.Resolution Settling Inquiry.Issues.ObstructionBreaking Inquiry.Issues.MentionSome
  Family.UpperSets.Boundary
  AccessWitness

variable {X Y ι O : Type}

theorem KWitnessedOn.anti_access {k : ℕ} {I : Set (Set X)} {t : ι → X → O} {A A' : Set ι}
    (h : KWitnessedOn k I (Inseparable t A')) (hA : A' ⊆ A) : KWitnessedOn k I (Inseparable t A) :=
  fun Γ hΓ hs => h Γ (Inseparable.anti_access hΓ hA) hs

theorem witness_bound_without_kWitnessed :
    let t : Unit → Fin 3 → Fin 3 := fun _ x => x
    (∀ Δ, IsAObstruction (AllBut (W := Fin 3)) t Set.univ Δ →
        ∃ T ⊆ Δ, IsAObstruction (AllBut (W := Fin 3)) t Set.univ T ∧ T.encard ≤ 1) ∧
      ¬ KWitnessed 1 (mentionSome (AllBut (W := Fin 3))) := by
  intro t
  refine ⟨(witness_bound_iff (.inl inferInstance) _ t _).2 ?_, fun h => ?_⟩
  · intro Γ hΓ _
    rw [mem_mentionSome_allBut_iff]
    intro hu
    have := hΓ () trivial 0 (hu ▸ Set.mem_univ _) 1 (hu ▸ Set.mem_univ _)
    exact absurd this (by decide)
  · have := (allBut_kWitnessed_iff 3 1).1 h
    omega

theorem minimal_aObstruction_needs_response :
    let R : Unit → Empty → Prop := fun _ _ => True
    let t : Empty → Unit → Unit := fun _ _ => ()
    Minimal (IsAObstruction R t Set.univ) ({()} : Set Unit) ∧
      ¬ IsObstruction (mentionSome R) ({()} : Set Unit) := by
  intro R t
  refine ⟨⟨⟨⟨(), rfl⟩, fun i => i.elim, fun ⟨b, _⟩ => b.elim⟩, fun T hT hTs => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hT.1
    intro u hu
    cases u; cases x; exact hx
  · have h2 := h.2 ∅ (Set.ssubset_iff_subset_ne.2 ⟨Set.empty_subset _, fun e =>
      (Set.singleton_ne_empty ()) e.symm⟩)
    obtain ⟨b, _⟩ := h2
    exact b.elim

theorem obstruction_not_certificate_under_access :
    let t : Unit → Fin 3 → Fin 3 := fun _ x => x
    IsObstruction (mentionSome (AllBut (W := Fin 3))) Set.univ ∧
      Settleable (AllBut (W := Fin 3)) t Set.univ 1 Set.univ := by
  intro t
  refine ⟨(allBut_obstruction_iff _).2 rfl, ⟨.ask () (fun o => .done (o + 1)),
    ⟨trivial, fun _ => trivial⟩, fun o x hx => ?_⟩⟩
  obtain ⟨-, hxo⟩ := hx
  simp only [t] at hxo
  subst hxo
  show x + 1 ≠ x
  revert x; decide

/-! ## Transversals of the obstructions -/

section Blocker

variable {β : Type}

theorem minimals_blocker_minimals [Finite β] {U : Set (Set β)} (hU : IsUpperSet U) :
    minimals (blocker (minimals U)) = compl '' maximalsCompl U := by
  rw [Withdrawal.blocker_minimals_eq_iff.2 (Withdrawal.minComplete_of_finite _ (Set.toFinite _)),
    compl_image_maximalsCompl_eq_minimals_blocker hU]

theorem blocker_minimals_infinite :
    minimals {S : Set ℕ | S.Infinite} = ∅ ∧
      (∅ : Set ℕ) ∈ blocker (minimals {S : Set ℕ | S.Infinite}) ∧
      (∅ : Set ℕ) ∉ blocker {S : Set ℕ | S.Infinite} := by
  have h0 : minimals {S : Set ℕ | S.Infinite} = ∅ := by
    ext S
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hS, hmin⟩
    obtain ⟨x, hx⟩ := hS.nonempty
    have hS' : (S \ {x}).Infinite := hS.sdiff (Set.finite_singleton x)
    have := hmin hS' Set.sdiff_subset hx
    exact this.2 rfl
  refine ⟨h0, ?_, ?_⟩
  · rw [h0]; intro S hS; exact hS.elim
  · intro h
    obtain ⟨x, -, hx⟩ := h Set.univ Set.infinite_univ
    exact hx

end Blocker

end Cascade.Settling.Obstructions.AccessWitness
