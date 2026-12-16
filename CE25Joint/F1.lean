import Cascade.Sufficiency
import Cascade.Observation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Linear observability as a checkable resolution criterion (B3-A06, Phase A, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**Source.**  Montanari, Duan, Aguirre & Motter (2022), PNAS 119 e2113750119, Eq. 3
(`rank [O; F] = rank O`, i.e. `row F ⊆ row O`) as the criterion for *functional observability*:
the target `z = F x(0)` is uniquely determined by the output history.  Montanari, Duan & Motter
(2025), Automatica 174 112122 (author manuscript arXiv:2402.03245v2), Theorem 1 and Example 2:
the generalized PBH test (statement 4) is equivalent to the rank criterion only under a
Jordan-block condition, and fails for a nilpotent Jordan block.

**What is compared.**  N-r2 states exact recovery as factorization on a family
(`Cascade.Sufficiency.SuffOn`, `Cascade.Observation.Resolves`, `resolves_iff_factor`).  For a
*linear* observation of an *unrestricted* vector space this becomes a kernel inclusion
(`resolves_univ_iff_ker_le`), and the recovery map can then be chosen linear
(`exists_linear_recovery_iff`).  That is the content of Eq. 3 that transfers.

**What does not transfer without supply.**
* On a restricted admitted family the kernel test is sound but not complete: exact recovery can
  hold while no linear or affine recovery exists (`restricted_resolves`,
  `restricted_no_affine_recovery`, `restricted_kernel_fails`).
* A snapshot and a history are different observations (`snapshot_fails`, `history_resolves`), and
  a target can be recoverable while the full state is not (`state_never_resolved`).
* Longer histories are monotone and stop helping once the unobservable set stops shrinking
  (`unob_stable`).  The bound `n = dim V` (Cayley–Hamilton) is *not* proved here.
* The generalized PBH test can pass while the target is not recoverable from any history length
  (`jordan_pbh_holds`, `jordan_not_recoverable`): the PBH test is not a substitute criterion
  for `Resolves` outside its stated class.

The row-space formulation of the rank conditions (`rank [M; F] = rank M ↔ row F ⊆ row M`) is
standard linear algebra and is used here in the row-space form; the rank form is not stated in
Lean.
-/

namespace B3A06.Linear

open Cascade.Sufficiency Cascade.Observation

/-! ## 1. The kernel criterion is exact resolution on the unrestricted space -/

section General

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- **Bridge.**  A linear observation resolves a linear target on the whole space iff its kernel
is contained in the target's kernel. -/
theorem resolves_univ_iff_ker_le (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    Resolves Set.univ O F ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  constructor
  · intro h x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := h x trivial 0 trivial (by rw [hx, map_zero])
    rwa [map_zero] at this
  · intro h x _ x' _ hxx
    have hk : x - x' ∈ LinearMap.ker O := by
      rw [LinearMap.mem_ker, map_sub, hxx, sub_self]
    have := h hk
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
    exact this

/-- The same criterion as N-r2 sufficiency: some function of the observation computes the target
on the whole space iff the kernel inclusion holds (`resolves_iff_factor`, reused). -/
theorem suffOn_univ_iff_ker_le (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ R : W → Z, SuffOn Set.univ F O R) ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  rw [← resolves_univ_iff_ker_le]
  exact (resolves_iff_factor (Γ := Set.univ) (obs := (O : V → W)) (q := (F : V → Z))).symm

/-- **Construction.**  Over a field the recovery map can be chosen linear: factor through the
quotient by the kernel, identify it with the range, extend from the range to `W`. -/
theorem exists_linear_recovery_iff (O : V →ₗ[K] W) (F : V →ₗ[K] Z) :
    (∃ R : W →ₗ[K] Z, R.comp O = F) ↔ LinearMap.ker O ≤ LinearMap.ker F := by
  constructor
  · rintro ⟨R, rfl⟩ x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.comp_apply, hx, map_zero]
  · intro h
    let f : LinearMap.range O →ₗ[K] Z :=
      ((LinearMap.ker O).liftQ F h).comp O.quotKerEquivRange.symm.toLinearMap
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine ⟨g, LinearMap.ext fun x => ?_⟩
    have hx : O.quotKerEquivRange.symm ⟨O x, LinearMap.mem_range_self O x⟩ =
        (LinearMap.ker O).mkQ x := LinearMap.quotKerEquivRange_symm_apply_image O x _
    have := LinearMap.congr_fun hg ⟨O x, LinearMap.mem_range_self O x⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [LinearMap.comp_apply, this]
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, hx, Submodule.mkQ_apply,
      Submodule.liftQ_apply]

/-- The kernel criterion is hereditary: it gives exact recovery on **every** admitted family. -/
theorem resolves_of_ker_le (O : V →ₗ[K] W) (F : V →ₗ[K] Z)
    (h : LinearMap.ker O ≤ LinearMap.ker F) (Γ : Set V) : Resolves Γ O F :=
  fun x _ x' _ hxx => (resolves_univ_iff_ker_le O F).2 h x trivial x' trivial hxx

end General

/-! ## 2. Restricted admitted families: sound but not complete

`O(x, y) = x + 2y`, target `F(x, y) = y`, admitted family `{(0,0), (1,0), (0,1)}`.  The
observation separates the three admitted situations, so the target is exactly recoverable on the
family; yet `(2, -1)` lies in `ker O` and not in `ker F`, and no affine map of the reading
computes the target on the family. -/

section Restricted

/-- The observation `x + 2y`. -/
def Or : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ

/-- The target `y`. -/
def Fr : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.snd ℚ ℚ ℚ

/-- The admitted family. -/
def Γr : Set (ℚ × ℚ) := {(0, 0), (1, 0), (0, 1)}

theorem Or_apply (p : ℚ × ℚ) : Or p = p.1 + 2 * p.2 := by
  simp [Or]

theorem restricted_resolves : Resolves Γr Or Fr := by
  intro m hm m' hm' h
  simp only [Γr, Set.mem_insert_iff, Set.mem_singleton_iff] at hm hm'
  rw [Or_apply, Or_apply] at h
  rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;> norm_num at h <;> rfl

theorem restricted_kernel_fails : ¬ LinearMap.ker Or ≤ LinearMap.ker Fr := by
  intro h
  have hk : ((2 : ℚ), (-1 : ℚ)) ∈ LinearMap.ker Or := by
    rw [LinearMap.mem_ker, Or_apply]; norm_num
  have := h hk
  rw [LinearMap.mem_ker] at this
  simp [Fr] at this

/-- No affine function of the reading recovers the target on the admitted family. -/
theorem restricted_no_affine_recovery :
    ¬ ∃ a c : ℚ, ∀ m ∈ Γr, Fr m = a + c * Or m := by
  rintro ⟨a, c, h⟩
  have h0 := h (0, 0) (by simp [Γr])
  have h1 := h (1, 0) (by simp [Γr])
  have h2 := h (0, 1) (by simp [Γr])
  rw [Or_apply] at h0 h1 h2
  simp [Fr] at h0 h1 h2
  rw [← h0] at h1 h2
  simp at h1
  rw [← h1] at h2
  norm_num at h2

/-- A (non-affine) recovery exists, as N-r2's `resolves_iff_factor` guarantees. -/
theorem restricted_some_recovery : ∃ g : ℚ → ℚ, ∀ m ∈ Γr, Fr m = g (Or m) :=
  (resolves_iff_factor (Γ := Γr) (obs := (Or : ℚ × ℚ → ℚ)) (q := (Fr : ℚ × ℚ → ℚ))).1
    restricted_resolves

end Restricted

/-! ## 3. Snapshot and history

Discrete time `x_{k+1} = A x_k`, reading `y_k = C x_k`.  The history of length `N` is the
observation `x ↦ (C (A^k x))_{k < N}`; its unresolved set is `Unob N`. -/

section History

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- The output history of length `N` from initial state `x`. -/
def hist (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x : V) : Fin N → W :=
  fun k => C ((A ^ (k : ℕ)) x)

/-- Initial states whose history of length `N` is zero. -/
def Unob (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x : V) : Prop :=
  ∀ k < N, C ((A ^ k) x) = 0

theorem hist_sub (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x x' : V) :
    hist A C N x - hist A C N x' = hist A C N (x - x') := by
  funext k; simp [hist, map_sub]

/-- **History criterion.**  The history of length `N` resolves a linear target on the whole space
iff the target vanishes on the states with zero history. -/
theorem hist_resolves_iff (A : Module.End K V) (C : V →ₗ[K] W) (F : V →ₗ[K] Z) (N : ℕ) :
    Resolves Set.univ (hist A C N) F ↔ ∀ x, Unob A C N x → F x = 0 := by
  constructor
  · intro h x hx
    have := h x trivial 0 trivial (by funext k; simp [hist, hx k k.2])
    rwa [map_zero] at this
  · intro h x _ x' _ hxx
    have hz : Unob A C N (x - x') := by
      intro k hk
      have := congrFun (hist_sub A C N x x') ⟨k, hk⟩
      rw [hxx, sub_self] at this
      exact this.symm
    have := h _ hz
    rwa [map_sub, sub_eq_zero] at this

theorem unob_succ_iff (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ) (x : V) :
    Unob A C (N + 1) x ↔ C x = 0 ∧ Unob A C N (A x) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.succ_pos N), fun k hk => ?_⟩
    have := h (k + 1) (Nat.succ_lt_succ hk)
    rwa [pow_succ, Module.End.mul_apply] at this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      rw [pow_succ, Module.End.mul_apply]
      exact h k (Nat.lt_of_succ_lt_succ hk)

/-- Longer histories resolve at least as much. -/
theorem unob_mono (A : Module.End K V) (C : V →ₗ[K] W) {N N' : ℕ} (h : N ≤ N') (x : V)
    (hx : Unob A C N' x) : Unob A C N x := fun k hk => hx k (lt_of_lt_of_le hk h)

/-- **Stabilization.**  Once one more reading removes nothing, no longer history removes anything:
the record of length `N` is then as informative as every longer record. -/
theorem unob_stable (A : Module.End K V) (C : V →ₗ[K] W) (N : ℕ)
    (hst : ∀ x, Unob A C N x → Unob A C (N + 1) x) :
    ∀ M x, Unob A C N x → Unob A C (N + M) x := by
  intro M
  induction M with
  | zero => intro x hx; simpa using hx
  | succ M ih =>
    intro x hx
    have h1 := (unob_succ_iff A C N x).1 (hst x hx)
    rw [← Nat.add_assoc, unob_succ_iff]
    exact ⟨h1.1, ih (A x) h1.2⟩

end History

/-! ## 4. A target recoverable from a history but not from a snapshot, while the state is not

`x = (x₁, x₂, x₃)`, `A(x₁, x₂, x₃) = (x₂, 0, x₃)`, `C x = x₁`, target `F x = x₂`. -/

section SnapshotHistory

/-- The dynamics. -/
def A1 : Module.End ℚ (ℚ × ℚ × ℚ) where
  toFun x := (x.2.1, 0, x.2.2)
  map_add' x y := by simp
  map_smul' c x := by simp

def C1 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (ℚ × ℚ)
def F1 : ℚ × ℚ × ℚ →ₗ[ℚ] ℚ := (LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ))

theorem snapshot_fails : ¬ Resolves Set.univ (hist A1 C1 1) F1 := by
  intro h
  have := h (0, 0, 0) trivial (0, 1, 0) trivial (by
    funext k; fin_cases k; simp [hist, C1])
  simp [F1] at this

theorem history_resolves : Resolves Set.univ (hist A1 C1 2) F1 := by
  intro x _ x' _ h
  have := congrFun h ⟨1, by norm_num⟩
  simpa [hist, C1, F1, A1] using this

theorem A1_pow_third (k : ℕ) (c : ℚ) : (A1 ^ k) (0, 0, c) = (0, 0, c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Module.End.mul_apply]; simp [A1]; exact ih

/-- The full state is never resolved: `(0,0,0)` and `(0,0,1)` have the same history of every
length (`Cascade.Abstraction.nonidentifiable` with the question "`x₃ = 0`?"). -/
theorem state_never_resolved (N : ℕ) :
    ¬ ∃ f : (Fin N → ℚ) → Bool,
      f (hist A1 C1 N (0, 0, 0)) = decide (((0, 0, 0) : ℚ × ℚ × ℚ).2.2 = 0) ∧
      f (hist A1 C1 N (0, 0, 1)) = decide (((0, 0, 1) : ℚ × ℚ × ℚ).2.2 = 0) :=
  Cascade.Abstraction.nonidentifiable (hist A1 C1 N) (fun x => decide (x.2.2 = 0))
    (by funext k; simp [hist, C1, A1_pow_third]) (by decide)

end SnapshotHistory

/-! ## 5. The generalized PBH test is not a recovery criterion outside its class

Montanari–Duan–Motter (2025), Example 2: `A` the nilpotent Jordan block
`(x₁, x₂, x₃) ↦ (x₂, x₃, 0)`, `C x = x₃`, `F x = x₂`, over any field. -/

section Jordan

variable {K : Type} [Field K]

def AJ : Module.End K (K × K × K) where
  toFun x := (x.2.1, x.2.2, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

def CJ : K × K × K →ₗ[K] K := (LinearMap.snd K K K).comp (LinearMap.snd K K (K × K))
def FJ : K × K × K →ₗ[K] K := (LinearMap.fst K K K).comp (LinearMap.snd K K (K × K))

/-- `(λ I - A) x`. -/
def pencil (l : K) (x : K × K × K) : K × K × K := l • x - AJ x

/-- **Statement 4 (row-space form) holds for every `λ`:** `F` is a combination of the rows of
`λI - A` and of `C`. -/
theorem jordan_pbh_holds (l : K) :
    ∃ (u : K × K × K) (v : K), ∀ x : K × K × K,
      FJ x = u.1 * (pencil l x).1 + u.2.1 * (pencil l x).2.1 + u.2.2 * (pencil l x).2.2 +
        v * CJ x := by
  by_cases hl : l = 0
  · refine ⟨(-1, 0, 0), 0, fun x => ?_⟩
    subst hl; simp [pencil, AJ, FJ, CJ]
  · refine ⟨(0, l⁻¹, l⁻¹ * l⁻¹), 0, fun x => ?_⟩
    simp [pencil, AJ, FJ, CJ]
    field_simp
    ring

theorem AJ_pow_e2 (k : ℕ) : CJ ((AJ ^ k) ((0, 1, 0) : K × K × K)) = 0 := by
  rcases k with _ | _ | k
  · simp [CJ]
  · simp [CJ, AJ]
  · have h2 : (AJ ^ 2) ((0, 1, 0) : K × K × K) = 0 := by
      rw [pow_two, Module.End.mul_apply]; simp [AJ]
    rw [show k + 1 + 1 = k + 2 by ring, pow_add, Module.End.mul_apply, h2, map_zero, map_zero]

/-- **The target is not recoverable from any history** (Eq. 3 fails at every length): the states
`0` and `(0,1,0)` have identical histories and different targets. -/
theorem jordan_not_recoverable (N : ℕ) : ¬ Resolves Set.univ (hist (AJ (K := K)) CJ N) FJ := by
  rw [hist_resolves_iff]
  intro h
  have := h (0, 1, 0) (fun k _ => AJ_pow_e2 k)
  simp [FJ] at this

end Jordan

end B3A06.Linear
