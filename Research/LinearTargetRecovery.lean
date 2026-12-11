import Mathlib

/-!
# Recovering a dated linear target from a full reading history

Discrete autonomous linear dynamics `x ↦ A x` on a `K`-module `V`, reading `C : V →ₗ W`,
linear target `F : V →ₗ Y`. The full reading history of an initial state `x` is
`k ↦ C (A^k x)` for all `k : ℕ`. The target *at date `t`* is `F (A^t x)`.

* `unseen A C` : the states every reading `C Aᵏ` sends to zero (`⨅ k, ker (C ∘ Aᵏ)`).
* `DatedResolved A C F t` : any two initial states with the same full history have the same
  target value at date `t`.

Nothing here depends on Cascade or on experimental files; it uses Mathlib only.
-/

namespace LinearTargetRecovery

open Filter Topology

section General

variable {K V W Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Y] [Module K Y]

/-- The unseen subspace: states that no reading `C Aᵏ` ever sees. -/
def unseen (A : V →ₗ[K] V) (C : V →ₗ[K] W) : Submodule K V :=
  ⨅ k : ℕ, LinearMap.ker (C ∘ₗ (A ^ k))

/-- The target at date `t` is resolved by the full history. -/
def DatedResolved (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) : Prop :=
  ∀ x x' : V, (∀ k : ℕ, C ((A ^ k) x) = C ((A ^ k) x')) → F ((A ^ t) x) = F ((A ^ t) x')

theorem mem_unseen_iff {A : V →ₗ[K] V} {C : V →ₗ[K] W} {u : V} :
    u ∈ unseen A C ↔ ∀ k : ℕ, C ((A ^ k) u) = 0 := by
  simp [unseen, Submodule.mem_iInf, LinearMap.mem_ker]

/-- **Item 1.** The unseen subspace is `A`-invariant. -/
theorem map_mem_unseen {A : V →ₗ[K] V} {C : V →ₗ[K] W} {u : V} (hu : u ∈ unseen A C) :
    A u ∈ unseen A C := by
  rw [mem_unseen_iff] at hu ⊢
  intro k
  have := hu (k + 1)
  rwa [pow_succ, Module.End.mul_apply] at this

theorem pow_mem_unseen {A : V →ₗ[K] V} {C : V →ₗ[K] W} {u : V} (hu : u ∈ unseen A C) (n : ℕ) :
    (A ^ n) u ∈ unseen A C := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact map_mem_unseen ih

/-- **Item 2.** Dated recovery criterion: the target at date `t` is resolved by the full history
iff `F ∘ Aᵗ` vanishes on the unseen subspace. (`t = 0` is recovery of the original target.) -/
theorem datedResolved_iff (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) :
    DatedResolved A C F t ↔ ∀ u ∈ unseen A C, F ((A ^ t) u) = 0 := by
  constructor
  · intro h u hu
    have := h u 0 (fun k => by rw [mem_unseen_iff.1 hu k, map_zero, map_zero])
    simpa using this
  · intro h x x' hxx
    have hu : x - x' ∈ unseen A C := by
      rw [mem_unseen_iff]
      intro k
      rw [map_sub, map_sub, hxx k, sub_self]
    have := h _ hu
    rwa [map_sub, map_sub, sub_eq_zero] at this

/-- **Item 3a.** Monotonicity: resolution at date `m` gives resolution at every later date. -/
theorem DatedResolved.mono {A : V →ₗ[K] V} {C : V →ₗ[K] W} {F : V →ₗ[K] Y} {m t : ℕ}
    (h : DatedResolved A C F m) (hmt : m ≤ t) : DatedResolved A C F t := by
  rw [datedResolved_iff] at h ⊢
  intro u hu
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmt
  rw [pow_add, Module.End.mul_apply]
  exact h _ (pow_mem_unseen hu d)

/-- **Item 3b.** Eventual tracking: the target is resolved at every date from some date on iff
`F ∘ Aᵐ` vanishes on the unseen subspace for some `m`. -/
theorem eventually_datedResolved_iff (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) :
    (∃ m, ∀ t ≥ m, DatedResolved A C F t) ↔
      ∃ m, ∀ u ∈ unseen A C, F ((A ^ m) u) = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (datedResolved_iff A C F m).1 (hm m le_rfl)⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, fun t ht => ((datedResolved_iff A C F m).2 hm).mono ht⟩

/-- **Item 4.** Observer invariance: on the unseen subspace, the error dynamics `A - L C` of any
observer gain `L` agrees with the free dynamics `A` at every date. -/
theorem observerError_eq_on_unseen (A : V →ₗ[K] V) (C : V →ₗ[K] W) (L : W →ₗ[K] V)
    {u : V} (hu : u ∈ unseen A C) (t : ℕ) :
    ((A - L ∘ₗ C) ^ t) u = (A ^ t) u := by
  induction t generalizing u with
  | zero => simp
  | succ t ih =>
    have hCu : C u = 0 := by simpa using mem_unseen_iff.1 hu 0
    rw [pow_succ, Module.End.mul_apply, pow_succ, Module.End.mul_apply]
    have : (A - L ∘ₗ C) u = A u := by
      simp [hCu]
    rw [this, ih (map_mem_unseen hu)]

/-- The set of target values at date `t` consistent with the full history of `x`. -/
def consistentValues (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) (x : V) : Set Y :=
  {y | ∃ x', (∀ k : ℕ, C ((A ^ k) x') = C ((A ^ k) x)) ∧ F ((A ^ t) x') = y}

/-- **Item 6a.** The consistent target values form the translate of the image of the unseen
subspace under `F ∘ Aᵗ` through the true value. (Pure linear algebra; any field.) -/
theorem consistentValues_eq (A : V →ₗ[K] V) (C : V →ₗ[K] W) (F : V →ₗ[K] Y) (t : ℕ) (x : V) :
    consistentValues A C F t x =
      (fun w => F ((A ^ t) x) + w) '' ((unseen A C).map (F ∘ₗ (A ^ t)) : Set Y) := by
  ext y
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨F ((A ^ t) (x' - x)), ⟨x' - x, ?_, rfl⟩, ?_⟩
    · rw [SetLike.mem_coe, mem_unseen_iff]
      intro k
      rw [map_sub, map_sub, hx' k, sub_self]
    · simp
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨x + u, fun k => ?_, ?_⟩
    · rw [map_add, map_add, mem_unseen_iff.1 hu k, add_zero]
    · simp

end General

end LinearTargetRecovery
