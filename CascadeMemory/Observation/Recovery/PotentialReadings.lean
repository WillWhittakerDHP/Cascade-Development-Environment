import Mathlib

/-!
# Linear questions about edge drops determined by potential readings

A finite oriented graph has nodes `V`, edges `E` and `head tail : E → V`.  Coefficients and potentials take values in a
commutative ring `R`.  A potential `φ : V → R` gives the drop `φ (head e) - φ (tail e)` on each edge.  A linear question
with coefficients `c : E → R` asks for `Σ_e c e * drop e`.

Let the potential be known on groups of nodes, each group up to its own level, with the levels of some groups known and
the other nodes unread: `g v` is the group of the node `v`, or `none`.  The question is determined exactly when its
divergence vanishes at every unread node and sums to zero over every group of unknown level (`levels_iff_div`).  So it
has one value on all potentials agreeing on `S` exactly when its divergence vanishes at every node outside `S`
(`determined_iff_div`).  On a path the divergence at an inner node is the difference of the coefficients of the two
segments that meet there (`path_div_inner`).
-/

namespace Cascade.Observation.Recovery.PotentialReadings

variable {R V E : Type*} [CommRing R] [Fintype V] [Fintype E] [DecidableEq V]

/-- The value of the linear edge question `c` at potential `φ`. -/
def val (head tail : E → V) (c : E → R) (φ : V → R) : R :=
  ∑ e, c e * (φ (head e) - φ (tail e))

/-- The divergence of `c` at node `v`. -/
def div (head tail : E → V) (c : E → R) (v : V) : R :=
  ∑ e, c e * ((if head e = v then 1 else 0) - (if tail e = v then 1 else 0))

theorem val_eq_sum_div (head tail : E → V) (c : E → R) (φ : V → R) :
    val head tail c φ = ∑ v, div head tail c v * φ v := by
  unfold val div
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mul_sub, sub_mul, mul_assoc, Finset.sum_sub_distrib]
  simp [ite_mul]

theorem val_sub (head tail : E → V) (c : E → R) (φ ψ : V → R) :
    val head tail c φ - val head tail c ψ = ∑ v, div head tail c v * (φ v - ψ v) := by
  rw [val_eq_sum_div, val_eq_sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ => by ring)

theorem levels_iff_div {J : Type*} [DecidableEq J] (head tail : E → V) (c : E → R) (g : V → Option J) (T : Set J) :
    (∀ (φ ψ : V → R) (a : J → R), (∀ j ∈ T, a j = 0) → (∀ v, ∀ j ∈ g v, φ v = ψ v + a j) →
        val head tail c φ = val head tail c ψ) ↔
      (∀ v, g v = none → div head tail c v = 0) ∧ ∀ j ∉ T, ∑ v with g v = some j, div head tail c v = 0 := by
  constructor
  · refine fun h => ⟨fun v hv => ?_, fun j hT => ?_⟩
    · have := h (Pi.single v 1) 0 0 (fun _ _ => rfl) fun w j hj => by
        rw [Pi.single_eq_of_ne (by rintro rfl; simp [hv] at hj)]; simp
      rw [← sub_eq_zero, val_sub] at this
      simpa [Pi.single_apply] using this
    · have := h (fun v => if g v = some j then 1 else 0) 0 (Pi.single j 1)
        (fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hT hi) _) fun w i hi => by
          simp [Option.mem_def.1 hi, Pi.single_apply]
      rw [← sub_eq_zero, val_sub] at this
      simpa [Finset.sum_filter] using this
  · rintro ⟨h0, hg⟩ φ ψ a ha h
    rw [← sub_eq_zero, val_sub, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g) (g := g)
      fun v hv => Finset.mem_image_of_mem _ hv]
    refine Finset.sum_eq_zero fun o _ => ?_
    cases o with
    | none => exact Finset.sum_eq_zero fun v hv => by rw [h0 v (Finset.mem_filter.1 hv).2, zero_mul]
    | some j =>
      rw [Finset.sum_congr rfl fun v hv => by rw [h v j (Finset.mem_filter.1 hv).2, add_sub_cancel_left],
        ← Finset.sum_mul]
      by_cases hT : j ∈ T
      · rw [ha j hT, mul_zero]
      · rw [hg j hT, zero_mul]

theorem determined_iff_div (head tail : E → V) (c : E → R) (S : Set V) :
    (∀ φ ψ : V → R, (∀ v ∈ S, φ v = ψ v) → val head tail c φ = val head tail c ψ) ↔
      ∀ v ∉ S, div head tail c v = 0 := by
  classical
  have := levels_iff_div head tail c (fun v => if v ∈ S then some () else none) Set.univ
  simp only [Set.mem_univ, not_true, false_implies, implies_true, and_true, true_implies, Option.mem_def,
    ite_eq_right_iff, ite_eq_left_iff, reduceCtorEq, imp_false] at this
  rw [← this]
  exact ⟨fun h φ ψ a ha e => h φ ψ fun v hv => by simpa [hv, ha] using e v () (by simp [hv]),
    fun h φ ψ e => h φ ψ 0 (fun _ => rfl) fun v _ hv => by simp [e v (by by_contra h; simp [h] at hv)]⟩

theorem path_div_inner (n : ℕ) (c : Fin (n + 1) → R) (i : Fin n) :
    div (fun e : Fin (n + 1) => (e.succ : Fin (n + 2))) (fun e => e.castSucc) c i.succ.castSucc
      = c i.castSucc - c i.succ := by
  have h1 : ∀ e : Fin (n + 1), (e.succ = i.succ.castSucc ↔ e = i.castSucc) := by
    intro e; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  have h2 : ∀ e : Fin (n + 1), (e.castSucc = i.succ.castSucc ↔ e = i.succ) := by
    intro e; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
  unfold div
  simp only [h1, h2, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Cascade.Observation.Recovery.PotentialReadings
