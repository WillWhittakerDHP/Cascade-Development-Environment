import Mathlib

/-!
# Component laws on a common flow

One flow `i` passes every segment `k` of a series path, and the law `L k` relates it to the drops it permits.  If the
laws of a nonempty block of segments are strictly increasing functions of the flow, the block's total fixes the flow,
and with it every drop on the path that a law fixes at that flow (`drops_eq_of_block_total`).  Two pairs of laws can
permit each segment the same drops when the flow is not given, and reach different totals (`relation_in_flow_needed`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

theorem drops_eq_of_block_total {σ I G : Type*} [LinearOrder I] [AddCommMonoid G] [PartialOrder G]
    [IsOrderedCancelAddMonoid G] {L : σ → I → Set G} {f : σ → I → G} {s : Finset σ} (hs : s.Nonempty)
    (hf : ∀ k ∈ s, StrictMono (f k)) (hL : ∀ k ∈ s, ∀ i, L k i ⊆ {f k i}) {i j : I} {d e : σ → G}
    (hd : ∀ k, d k ∈ L k i) (he : ∀ k, e k ∈ L k j) (h : ∑ k ∈ s, d k = ∑ k ∈ s, e k) :
    i = j ∧ ∀ k, (L k i).Subsingleton → d k = e k := by
  rw [Finset.sum_congr rfl fun k hk => hL k hk i (hd k), Finset.sum_congr rfl fun k hk => hL k hk j (he k)] at h
  obtain rfl : i = j := StrictMono.injective
    (fun _ _ hab => Finset.sum_lt_sum_of_nonempty hs fun k hk => hf k hk hab) h
  exact ⟨rfl, fun k hk => hk (hd k) (he k)⟩

theorem relation_in_flow_needed :
    let L : Fin 2 → Fin 2 → ℕ → Prop := fun _ i d => d = i
    let L' : Fin 2 → Fin 2 → ℕ → Prop := fun k i d => d = if k = 0 then i else 1 - i
    (∀ k d, (∃ i, L k i d) ↔ ∃ i, L' k i d) ∧
      (∃ d : Fin 2 → ℕ, (∃ i, ∀ k, L k i (d k)) ∧ ∑ k, d k = 0) ∧
      ¬ ∃ d : Fin 2 → ℕ, (∃ i, ∀ k, L' k i (d k)) ∧ ∑ k, d k = 0 := by
  refine ⟨fun k d => ?_, ⟨0, ⟨0, fun _ => rfl⟩, by simp⟩, ?_⟩
  · fin_cases k <;> simp [Fin.exists_fin_two, or_comm]
  · rintro ⟨d, ⟨i, hi⟩, h⟩
    have h0 := hi 0
    have h1 := hi 1
    fin_cases i <;> simp_all

end Cascade.Assembly.Ports
