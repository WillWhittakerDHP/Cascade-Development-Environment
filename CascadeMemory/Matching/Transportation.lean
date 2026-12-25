import CascadeMemory.Matching.Capacities

/-!
# Demands and capacities

`transport_iff_hall`: demands `w` can be met by integral shipments along `N` within the capacities `cap` iff every
finite set of sources demands no more than the capacity of its neighbours. With all demands `1` this is
`Cascade.Matching.Capacities.capacity_iff_hall`. If each source must send its whole demand to one target, the
condition is still necessary (`hall_of_unsplit`) and no longer sufficient (`Examples.hall_without_unsplit`).
-/

set_option autoImplicit false

namespace Cascade.Matching.Transportation

variable {A B : Type*} [DecidableEq B]

theorem transport_iff_hall (N : A → Finset B) (w : A → ℕ) (cap : B → ℕ) :
    (∃ x : A → B → ℕ, (∀ a, ∑ b ∈ N a, x a b = w a) ∧ ∀ (s : Finset A) (b : B),
      ∑ a ∈ s with b ∈ N a, x a b ≤ cap b) ↔
      ∀ s : Finset A, ∑ a ∈ s, w a ≤ ∑ b ∈ s.biUnion N, cap b := by
  classical
  constructor
  · rintro ⟨x, hx, hc⟩ s
    calc ∑ a ∈ s, w a = ∑ a ∈ s, ∑ b ∈ s.biUnion N, if b ∈ N a then x a b else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← hx a, ← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h => ⟨⟨a, ha, h⟩, h⟩, fun h => h.2⟩
      _ = ∑ b ∈ s.biUnion N, ∑ a ∈ s with b ∈ N a, x a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => (Finset.sum_filter _ _).symm
      _ ≤ _ := Finset.sum_le_sum fun b _ => hc s b
  · intro h
    -- every unit of demand is assigned separately
    obtain ⟨f, hf, hc⟩ := (Capacities.capacity_iff_hall (fun p : Σ a, Fin (w a) => N p.1) cap).2 fun s => by
      calc s.card ≤ ((s.image Sigma.fst).sigma fun a => (Finset.univ : Finset (Fin (w a)))).card :=
            Finset.card_le_card fun p hp => by simpa using ⟨p.2, hp⟩
        _ = ∑ a ∈ s.image Sigma.fst, w a := by simp [Finset.card_sigma]
        _ ≤ _ := h _
        _ = _ := by rw [Finset.image_biUnion]
    refine ⟨fun a b => (Finset.univ.filter fun i : Fin (w a) => f ⟨a, i⟩ = b).card, fun a => ?_, fun s b => ?_⟩
    · rw [← Finset.card_eq_sum_card_fiberwise fun i _ => hf ⟨a, i⟩]
      simp
    · refine le_trans ?_ (hc ((s.filter (b ∈ N ·)).sigma fun a => (Finset.univ : Finset (Fin (w a)))) b)
      rw [← Finset.card_sigma]
      exact Finset.card_le_card fun p hp => by simpa using hp

theorem hall_of_unsplit (N : A → Finset B) (w : A → ℕ) (cap : B → ℕ) (f : A → B) (hf : ∀ a, f a ∈ N a)
    (hc : ∀ (s : Finset A) (b : B), ∑ a ∈ s with f a = b, w a ≤ cap b) (s : Finset A) :
    ∑ a ∈ s, w a ≤ ∑ b ∈ s.biUnion N, cap b := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) fun a ha => Finset.mem_biUnion.2 ⟨a, ha, hf a⟩]
  exact Finset.sum_le_sum fun b _ => hc s b

namespace Examples

theorem hall_without_unsplit :
    (∀ s : Finset Unit, ∑ _a ∈ s, 2 ≤ ∑ _b ∈ s.biUnion fun _ => (Finset.univ : Finset Bool), 1) ∧
      ¬ ∃ f : Unit → Bool, ∀ (s : Finset Unit) (b : Bool), ∑ _a ∈ s with f _a = b, 2 ≤ 1 := by
  refine ⟨by decide, fun ⟨f, h⟩ => ?_⟩
  simpa using h Finset.univ (f ())

end Examples

end Cascade.Matching.Transportation
