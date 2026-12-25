import Mathlib
import CascadeMemory.Observation.Recovery.LinearRecovery

/-!
# Recovering a dated linear target from a full reading history

Discrete autonomous linear dynamics `x ↦ A x` on a `K`-module `V`, reading `C : V →ₗ W`,
linear target `F : V →ₗ Y`. The full reading history of an initial state `x` is
`k ↦ C (A^k x)` for all `k : ℕ`. The target *at date `t`* is `F (A^t x)`.

* The *unseen subspace* `Cascade.Observation.Recovery.neverSeen A C` holds the states that every
  reading `C Aᵏ` sends to zero.  It is `A`-invariant (`neverSeen_invariant`).
* `DatedResolved A C F t` : any two initial states with the same full history have the same
  target value at date `t`.  It holds iff `F Aᵗ` vanishes on the unseen subspace (`datedResolved_iff`), and then at
  every later date (`DatedResolved.mono`).
* The target is resolved from some date on iff `F Aᵐ` vanishes on the unseen subspace for some `m`
  (`eventually_datedResolved_iff`); for `F = id`, iff `A` is nilpotent there.
* The values consistent with a history at date `t` are a translate of the image of the unseen subspace under `F Aᵗ`
  (`consistentValues_eq`).

On the unseen subspace the error dynamics `A - L C` of any observer gain `L` agrees with `A` at every
date (`Cascade.Observation.Recovery.Exactness.gain_invisible_on_neverSeen`).
-/

namespace Cascade.Inquiry.Resolution.LinearTargets

open Filter Topology
open Cascade.Observation.Recovery (neverSeen mem_neverSeen neverSeen_invariant)

section General

variable {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Y] [Module K Y]

/-- The target at date `t` is resolved by the full history; `t = 0` is recovery of the original target. -/
def DatedResolved (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) : Prop :=
  ∀ x x' : V, (∀ k : ℕ, C ((A ^ k) x) = C ((A ^ k) x')) → F ((A ^ t) x) = F ((A ^ t) x')

theorem pow_mem_unseen {A : V →ₗ[K] V} {C : V →ₗ[K] W} {u : V} (hu : u ∈ neverSeen A C) (n : ℕ) :
    (A ^ n) u ∈ neverSeen A C := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact neverSeen_invariant A C _ ih

theorem datedResolved_iff (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) :
    DatedResolved A C F t ↔ ∀ u ∈ neverSeen A C, F ((A ^ t) u) = 0 := by
  constructor
  · intro h u hu
    have := h u 0 (fun k => by rw [mem_neverSeen.1 hu k, map_zero, map_zero])
    simpa using this
  · intro h x x' hxx
    have hu : x - x' ∈ neverSeen A C := by
      rw [mem_neverSeen]
      intro k
      rw [map_sub, map_sub, hxx k, sub_self]
    have := h _ hu
    rwa [map_sub, map_sub, sub_eq_zero] at this

theorem DatedResolved.mono {A : V →ₗ[K] V} {C : V →ₗ[K] W} {F : V →ₗ[K] Y} {m t : ℕ}
    (h : DatedResolved A C F m) (hmt : m ≤ t) : DatedResolved A C F t := by
  rw [datedResolved_iff] at h ⊢
  intro u hu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmt
  rw [pow_add, Module.End.mul_apply]
  exact h _ (pow_mem_unseen hu d)

theorem eventually_datedResolved_iff (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) :
    (∃ m, ∀ t ≥ m, DatedResolved A C F t) ↔
      ∃ m, ∀ u ∈ neverSeen A C, F ((A ^ m) u) = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (datedResolved_iff A C F m).1 (hm m le_rfl)⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, fun t ht => ((datedResolved_iff A C F m).2 hm).mono ht⟩

/-- The set of target values at date `t` consistent with the full history of `x`. -/
def consistentValues (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) (x : V) : Set Y :=
  {y | ∃ x', (∀ k : ℕ, C ((A ^ k) x') = C ((A ^ k) x)) ∧ F ((A ^ t) x') = y}

theorem consistentValues_eq (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) (x : V) :
    consistentValues A C F t x =
      (fun w => F ((A ^ t) x) + w) '' ((neverSeen A C).map (F ∘ₗ (A ^ t)) : Set Y) := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨F ((A ^ t) (x' - x)), ⟨x' - x, ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_neverSeen]
      intro k
      rw [map_sub, map_sub, hx' k, sub_self]
    · simp
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨x + u, fun k => ?_, ?_⟩
    · rw [map_add, map_add, mem_neverSeen.1 hu k, add_zero]
    · simp

end General

end Cascade.Inquiry.Resolution.LinearTargets
