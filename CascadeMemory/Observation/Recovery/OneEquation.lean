import Cascade.Observation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# What one linear equation over a module determines

Finitely many unknowns `x i` in a module `M` satisfy one equation `∑ i, m i • x i = g` with scalar coefficients.
Suppose the coefficients generate a principal ideal: `d = ∑ i, a i * m i` and `m i = d * q i`; over a principal ideal
ring there always are such `d`, `a`, `q` (`exists_generator`).

* The equation is solvable exactly when `g` is a multiple of `d` (`solvable_iff`).
* The equation determines `∑ i, c i • x i` exactly when, with `t = ∑ i, c i * a i`, every `c i` acts on `M` as
  `t * q i`, and `t` kills whatever `d` kills (`forall_ker_iff`).  The value is then `t • w` for every `w` with
  `d • w = g` (`value_eq`).

`M` need not be free or torsion-free, so a sum can be determined because of torsion alone.  For a product of modules
both questions are asked factor by factor (`solvable_pi_iff`, `forall_ker_pi_iff`).  Over a domain acting on itself
the condition is that `c` is proportional to `m` (`forall_ker_self_iff`), so for `m ≠ 0` the reading `∑ i, m i * x i`
resolves `∑ i, c i * x i` iff `c i * m j = c j * m i` for all `i`, `j` (`resolves_sum_iff`).  For `ZMod n` with `n ≠ 0`
it is that `c` is a multiple of `m` (`forall_ker_zmod_iff`).  With integer coefficients the equation is solvable in
`ZMod n` exactly when the greatest common divisor of `n` and the coefficients divides the right-hand side
(`solvable_zmod_iff`).  So for integer coefficients and a product of finitely many cyclic groups, each finite or
infinite, both questions are decidable (`decidableSolvable`, `decidableForallKer`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.OneEquation

variable {ι : Type*} [Fintype ι]

section Module
variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {m c a q : ι → K} {d : K} {g : M}

theorem exists_generator [IsPrincipalIdealRing K] (m : ι → K) :
    ∃ (d : K) (a q : ι → K), ∑ i, a i * m i = d ∧ ∀ i, m i = d * q i := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range m))).principal
  have h1 : d ∈ Ideal.span (Set.range m) := hd ▸ Submodule.mem_span_singleton_self d
  have h2 (i : ι) : ∃ q, m i = d * q := by
    have : m i ∈ Submodule.span K {d} := hd ▸ Ideal.subset_span ⟨i, rfl⟩
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨q, by rw [← hq, smul_eq_mul, mul_comm]⟩
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  choose q hq using h2
  exact ⟨d, a, q, ha, hq⟩

theorem sum_smul_factor (hq : ∀ i, m i = d * q i) (x : ι → M) : ∑ i, m i • x i = d • ∑ i, q i • x i := by
  simp only [hq, mul_smul, Finset.smul_sum]

theorem solvable_iff (hd : ∑ i, a i * m i = d) (hq : ∀ i, m i = d * q i) :
    (∃ x : ι → M, ∑ i, m i • x i = g) ↔ ∃ w, d • w = g := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨_, (sum_smul_factor hq x).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i => a i • w, by simp only [smul_smul, ← Finset.sum_smul, ← hd, mul_comm]⟩

theorem forall_ker_iff (hd : ∑ i, a i * m i = d) (hq : ∀ i, m i = d * q i) :
    (∀ x : ι → M, ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0) ↔
      (∀ i, ∀ g : M, c i • g = ((∑ j, c j * a j) * q i) • g) ∧
        ∀ z : M, d • z = 0 → (∑ j, c j * a j) • z = 0 := by
  classical
  have hd' : ∑ i, m i * a i = d := by simp only [← hd, mul_comm]
  have scale (e : ι → K) (z : M) : ∑ i, e i • a i • z = (∑ i, e i * a i) • z := by
    simp only [smul_smul, Finset.sum_smul]
  constructor
  · intro h
    refine ⟨fun i g => ?_, fun z hz => ?_⟩
    · have key (e : ι → K) : ∑ j, e j • ((Pi.single i g : ι → M) j - a j • q i • g) =
          e i • g - ((∑ j, e j * a j) * q i) • g := by
        simp only [smul_sub, Finset.sum_sub_distrib, scale, mul_smul]
        congr 1
        rw [Finset.sum_eq_single i] <;> simp +contextual
      have := h _ ((key m).trans (by rw [hd', ← hq, sub_self]))
      rwa [key, sub_eq_zero] at this
    · rw [← scale]
      exact h _ (by rw [scale, hd', hz])
  · rintro ⟨h1, h2⟩ x hx
    rw [sum_smul_factor hq] at hx
    rw [Finset.sum_congr rfl fun i _ => h1 i (x i), sum_smul_factor fun _ => rfl]
    exact h2 _ hx

theorem value_eq (hq : ∀ i, m i = d * q i) {t : K} (h1 : ∀ i, ∀ g : M, c i • g = (t * q i) • g)
    (h2 : ∀ z : M, d • z = 0 → t • z = 0) {x : ι → M} {w : M} (hx : ∑ i, m i • x i = g) (hw : d • w = g) :
    ∑ i, c i • x i = t • w := by
  rw [Finset.sum_congr rfl fun i _ => h1 i (x i), sum_smul_factor fun _ => rfl, ← sub_eq_zero, ← smul_sub]
  exact h2 _ (by rw [smul_sub, ← sum_smul_factor hq, hx, hw, sub_self])

theorem solvable_pi_iff {κ : Type*} {N : κ → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)] {g : ∀ j, N j} :
    (∃ x : ι → ∀ j, N j, ∑ i, m i • x i = g) ↔ ∀ j, ∃ x : ι → N j, ∑ i, m i • x i = g j := by
  constructor
  · rintro ⟨x, rfl⟩ j
    exact ⟨fun i => x i j, by simp⟩
  · intro h
    choose x hx using h
    exact ⟨fun i j => x j i, funext fun j => by simpa using hx j⟩

theorem forall_ker_pi_iff {κ : Type*} {N : κ → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module K (N j)] :
    (∀ x : ι → ∀ j, N j, ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0) ↔
      ∀ j, ∀ x : ι → N j, ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0 := by
  classical
  constructor
  · intro h j x hx
    have key (e : ι → K) : ∑ i, e i • (Pi.single j (x i) : ∀ j, N j) = Pi.single j (∑ i, e i • x i) := by
      ext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    have := congrFun (h (fun i => Pi.single j (x i)) (by rw [key, hx, Pi.single_zero])) j
    rwa [key, Pi.single_eq_same] at this
  · intro h x hx
    ext j
    simpa using h j (fun i => x i j) (by simpa using congrFun hx j)

theorem forall_ker_self_iff [IsDomain K] :
    (∀ x : ι → K, ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0) ↔
      ((∀ i, m i = 0) → ∀ i, c i = 0) ∧ ∀ i j, c i * m j = c j * m i := by
  classical
  constructor
  · intro h
    refine ⟨fun h0 i => ?_, fun i j => ?_⟩
    · simpa [Pi.single_apply] using h (Pi.single i 1) (by simp [h0])
    · have key (e : ι → K) : ∑ k, e k • ((Pi.single i (m j) : ι → K) k - (Pi.single j (m i) : ι → K) k) =
          e i * m j - e j * m i := by
        simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
      have := h _ ((key m).trans (by ring))
      rwa [key, sub_eq_zero] at this
  · rintro ⟨h0, h⟩ x hx
    by_cases hm : ∀ i, m i = 0
    · simp [h0 hm]
    · push Not at hm
      obtain ⟨k, hk⟩ := hm
      refine (mul_eq_zero.1 (?_ : m k * _ = 0)).resolve_left hk
      calc m k * ∑ i, c i • x i = c k * ∑ i, m i • x i := by
            simp only [Finset.mul_sum, smul_eq_mul]
            exact Finset.sum_congr rfl fun i _ => by linear_combination x i * h i k
        _ = 0 := by rw [hx, mul_zero]

theorem resolves_sum_iff {ι K : Type} [Fintype ι] [CommRing K] [IsDomain K] {m c : ι → K} (hm : ∃ i, m i ≠ 0) :
    Resolves Set.univ (fun x : ι → K => ∑ i, m i * x i) (fun x => ∑ i, c i * x i) ↔
      ∀ i j, c i * m j = c j * m i := by
  obtain ⟨i, hi⟩ := hm
  refine Iff.trans ⟨fun h x hx => ?_, fun h x _ y _ e => ?_⟩
    (forall_ker_self_iff.trans (and_iff_right fun h => (hi (h i)).elim))
  · simpa using h x trivial 0 trivial (by simpa using hx)
  · have := h (x - y) (by simpa [mul_sub, sub_eq_zero] using e)
    simpa [mul_sub, sub_eq_zero] using this

end Module

section Cyclic

theorem dvd_of_forall_mul_eq_zero {n : ℕ} [NeZero n] {d t : ZMod n} (h : ∀ z, d * z = 0 → t * z = 0) : d ∣ t := by
  obtain ⟨D, rfl⟩ := ZMod.natCast_zmod_surjective d
  obtain ⟨T, rfl⟩ := ZMod.natCast_zmod_surjective t
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg : 0 < D.gcd n := Nat.gcd_pos_of_pos_right _ hn
  obtain ⟨e, he⟩ := Nat.gcd_dvd_left D n
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right D n
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
  have h1 : ((D * k : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ⟨e, by
    calc D * k = (D.gcd n * e) * k := by rw [← he]
      _ = (D.gcd n * k) * e := by ring
      _ = n * e := by rw [← hk]⟩
  have h2 := h k (by exact_mod_cast h1)
  have h3 : n ∣ T * k := (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h2)
  obtain ⟨s, hs⟩ : D.gcd n ∣ T := Nat.dvd_of_mul_dvd_mul_right hk0 (hk ▸ h3)
  have h4 : ((D.gcd n : ℕ) : ZMod n) = D * (D.gcdA n : ℤ) := by
    have := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab D n)
    simpa using this
  exact ⟨(D.gcdA n : ℤ) * s, by rw [← mul_assoc, ← h4, ← Nat.cast_mul, ← hs]⟩

theorem forall_ker_zmod_iff {n : ℕ} [NeZero n] {m c : ι → ZMod n} :
    (∀ x : ι → ZMod n, ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0) ↔ ∃ s, ∀ i, c i = s * m i := by
  constructor
  · have : IsPrincipalIdealRing (ZMod n) :=
      IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod n)) ZMod.intCast_surjective
    obtain ⟨d, a, q, hd, hq⟩ := exists_generator m
    intro h
    obtain ⟨h1, h2⟩ := (forall_ker_iff hd hq).1 h
    obtain ⟨s, hs⟩ := dvd_of_forall_mul_eq_zero h2
    refine ⟨s, fun i => ?_⟩
    have := h1 i 1
    simp only [smul_eq_mul, mul_one] at this
    rw [this, hs, hq i]; ring
  · rintro ⟨s, hs⟩ x hx
    simp only [hs, mul_smul, ← Finset.smul_sum, hx, smul_zero]

/-- Decides whether `∑ i, m i • x i = 0` implies `∑ i, c i • x i = 0` in a product of cyclic groups; a factor with
`n j = 0` is `ℤ`. -/
instance decidableForallKer {κ : Type*} [Fintype κ] (n : κ → ℕ) (m c : ι → ℤ) :
    Decidable (∀ x : ι → ∀ j, ZMod (n j), ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0) :=
  have (k : ℕ) : Decidable (∀ x : ι → ZMod k, ∑ i, m i • x i = 0 → ∑ i, c i • x i = 0) :=
    match k with
    | 0 => decidable_of_iff _ (forall_ker_self_iff (K := ℤ) (m := m) (c := c)).symm
    | k + 1 => decidable_of_iff (∃ s : ZMod (k + 1), ∀ i, (c i : ZMod (k + 1)) = s * m i) <| by
        rw [← forall_ker_zmod_iff]; simp only [smul_eq_mul, zsmul_eq_mul]
  decidable_of_iff _ forall_ker_pi_iff.symm

theorem solvable_zmod_iff {n : ℕ} (m : ι → ℤ) (r : ZMod n) :
    (∃ x : ι → ZMod n, ∑ i, m i • x i = r) ↔ (Int.gcd (Finset.univ.gcd m) n : ℤ) ∣ r.cast := by
  constructor
  · rintro ⟨x, hx⟩
    have : ((∑ i, m i * (x i).cast : ℤ) : ZMod n) = ((r.cast : ℤ) : ZMod n) := by
      simpa [zsmul_eq_mul] using hx
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
    have h2 : (Finset.univ.gcd m) ∣ ∑ i, m i * (x i).cast :=
      Finset.dvd_sum fun i hi => (Finset.gcd_dvd hi).mul_right _
    have := dvd_add ((Int.gcd_dvd_right _ _).trans h1) ((Int.gcd_dvd_left _ _).trans h2)
    simpa using this
  · rintro ⟨k, hk⟩
    obtain ⟨a, ha⟩ := Finset.gcd_eq_sum_mul Finset.univ m
    refine ⟨fun i => ((a i * (Int.gcdA (Finset.univ.gcd m) n * k) : ℤ) : ZMod n), ?_⟩
    have h1 : r = ((r.cast : ℤ) : ZMod n) := by simp
    rw [h1, hk, Int.gcd_eq_gcd_ab]
    simp only [zsmul_eq_mul]
    have h2 : ((Finset.univ.gcd m : ℤ) : ZMod n) = ∑ i, (m i : ZMod n) * a i := by
      rw [ha]; push_cast; rfl
    push_cast
    rw [h2, ZMod.natCast_self, zero_mul, add_zero, mul_assoc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Decides whether `∑ i, m i • x i = g` has a solution in a product of cyclic groups; a factor with `n j = 0` is
`ℤ`. -/
instance decidableSolvable {κ : Type*} [Fintype κ] (n : κ → ℕ) (m : ι → ℤ) (g : ∀ j, ZMod (n j)) :
    Decidable (∃ x : ι → ∀ j, ZMod (n j), ∑ i, m i • x i = g) :=
  decidable_of_iff (∀ j, (Int.gcd (Finset.univ.gcd m) (n j) : ℤ) ∣ (g j).cast) <| by
    simp only [solvable_pi_iff, solvable_zmod_iff]

end Cyclic

namespace Examples

theorem product_example :
    (∀ x : Fin 2 → ∀ j, ZMod (![0] j : ℕ), ∑ i, (![2, 4] i : ℤ) • x i = 0 → ∑ i, (![1, 2] i : ℤ) • x i = 0) ∧
      (¬ ∀ x : Fin 2 → ∀ j, ZMod (![0, 6] j : ℕ),
        ∑ i, (![2, 4] i : ℤ) • x i = 0 → ∑ i, (![1, 2] i : ℤ) • x i = 0) ∧
      ∀ x : Fin 2 → ∀ j, ZMod (![6] j : ℕ), ∑ i, (![2, 4] i : ℤ) • x i = 0 → ∑ i, (![4, 2] i : ℤ) • x i = 0 := by
  decide

end Examples

end Cascade.Observation.Recovery.OneEquation
