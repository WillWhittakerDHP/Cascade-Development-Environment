import CascadeMemory.Observation.Retention.PastTargets

/-!
# Recovering the past when the step is injective only on the admitted initial states

If the `k`-fold step is injective on the admitted initial family, the filtered set at time `k` recovers the compatible
initial states (`past_eq_inter_preimage_of_injOn`).  The step itself need not be injective.  The map that erases the
second coordinate of a pair keeps the first recoverable from every later state and loses the second
(`Examples.ErasingMap.first_recoverable`, `Examples.ErasingMap.second_lost`), and it loses nothing on the states where
the second is already erased (`Examples.ErasingMap.state_recoverable`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.PastRecovery

open Filtering Retention

theorem past_eq_inter_preimage_of_injOn {M O : Type} (Obs : M → O → Prop) (f : M → M) {P : Set M} {k : ℕ}
    (hf : Set.InjOn f^[k] P) (y : ℕ → O) :
    pastCompat (fun m m' => m' = f m) Obs P y k =
      P ∩ f^[k] ⁻¹' filt (fun m m' => m' = f m) Obs P y k := by
  have ends : ∀ {m x}, x ∈ filt (fun m m' => m' = f m) Obs {m} y k → x = f^[k] m := by
    intro m x hx
    rw [← consistent_eq_filt] at hx
    obtain ⟨h, h0, hR, -, rfl⟩ := hx
    have : ∀ i ≤ k, h i = f^[i] m := fun i hi => by
      induction i with
      | zero => exact h0
      | succ i ih => rw [hR i (by omega), ih (by omega), Function.iterate_succ_apply']
    exact this k le_rfl
  ext m
  rw [mem_pastCompat_iff]
  refine and_congr_right fun hm => ⟨fun ⟨x, hx⟩ => ?_, fun h => ?_⟩
  · exact (mem_filt_iff ..).2 ⟨m, hm, ends hx ▸ hx⟩
  · obtain ⟨n, hn, hx⟩ := (mem_filt_iff ..).1 h
    obtain rfl := hf hm hn (ends hx)
    exact ⟨_, hx⟩

namespace Examples.ErasingMap

/-- Dynamics that erase the second coordinate. -/
def f : Bool × Bool → Bool × Bool := fun p => (p.1, false)

theorem iterate_f (k : ℕ) (p : Bool × Bool) : f^[k + 1] p = (p.1, false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem first_recoverable (k : ℕ) : Resolves Set.univ (f^[k + 1]) Prod.fst := by
  intro p _ p' _ h
  rw [iterate_f, iterate_f] at h
  have h1 := congrArg Prod.fst h
  exact h1

theorem second_lost (k : ℕ) : ¬ Resolves Set.univ (f^[k + 1]) Prod.snd := by
  intro h
  have := h (false, false) trivial (false, true) trivial (by rw [iterate_f, iterate_f])
  exact Bool.noConfusion this

theorem f_not_injective : ¬ Function.Injective f := by
  intro h
  have := h (show f (false, false) = f (false, true) from rfl)
  simp at this

theorem state_recoverable (k : ℕ) : Resolves {p | p.2 = false} (f^[k]) id := by
  have : ∀ p : Bool × Bool, p.2 = false → f^[k] p = p := fun p hp =>
    Function.iterate_fixed (Prod.ext rfl hp.symm) k
  exact fun p hp p' hp' h => by rwa [this p hp, this p' hp'] at h

end Examples.ErasingMap

end Cascade.Observation.Recovery.PastRecovery
