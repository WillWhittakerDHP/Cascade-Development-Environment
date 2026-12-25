import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Agreement.Rejoining.Factorization

/-!
# Compatible families with finite local sets

Setting: constituents `Q` (any type), value types `V p` (any), windows `U : ι → Set Q`.  Windows may be infinite; no
countability.

* `exists_agree`: in a pairwise compatible family every local reading agrees with some reading of each other window on
  their overlap.
* `exists_limit`: when every local set is finite, assignments whose readings on each window eventually lie, along an
  ultrafilter, in the local sets have a limit all of whose window readings lie in them.  The windows are arbitrary.
* The family `W` of all finite windows is a directed cover (`W_directed`, `W_cover`).
* `triangle_boundary`: on the three two-point windows of `Fin 3` all local sets are finite, but the windows are not
  directed and the full product does not realize every compatible family.  On directed covers it does
  (`ExactRealization.exact_of_finite`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.FiniteLocalSets

open Cascade.Answer JoinDependency Agreement.Rejoining.Factorization Filter

variable {Q ι : Type} {V : Q → Type}

lemma exists_agree {U : ι → Set Q} {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e)
    (i k : ι) {y : ∀ p : U k, V p} (hy : y ∈ e k) :
    ∃ w ∈ e i, ∀ p (hi : p ∈ U i) (hk : p ∈ U k), w ⟨p, hi⟩ = y ⟨p, hk⟩ := by
  have hm : resSub (Set.inter_subset_right : U i ∩ U k ⊆ U k) y ∈
      Field (e i) (resSub (Set.inter_subset_left : U i ∩ U k ⊆ U i)) := by
    rw [hc i k]; exact ⟨y, hy, rfl⟩
  obtain ⟨w, hw, hwy⟩ := hm
  exact ⟨w, hw, fun p hi hk => congrFun hwy ⟨p, hi, hk⟩⟩

theorem exists_limit {α : Type} {U : ι → Set Q} {e : ∀ i, Set (∀ p : U i, V p)} (l : Ultrafilter α)
    (hfin : ∀ i, (e i).Finite) (g : α → ∀ p, V p)
    (h : ∀ i, ∃ y : α → ∀ p : U i, V p, (∀ᶠ a in l, y a ∈ e i) ∧ ∀ p : U i, ∀ᶠ a in l, y a p = g a p) :
    ∃ w : ∀ p, V p, ∀ i, res (U i) w ∈ e i ∧ ∀ p : U i, ∀ᶠ a in l, g a p = w p := by
  classical
  have h' : ∀ i, ∃ y ∈ e i, ∀ p : U i, ∀ᶠ a in l, g a p = y p := fun i => by
    obtain ⟨y, hy, hyg⟩ := h i
    obtain ⟨x, hx, hxy⟩ := (Ultrafilter.finite_biUnion_mem_iff (s := fun x => {a | y a = x}) (hfin i)).1
      (by filter_upwards [hy] with a ha using Set.mem_biUnion ha rfl)
    refine ⟨x, hx, fun p => ?_⟩
    filter_upwards [hyg p, hxy] with a h h' using h.symm.trans (congrFun h' p)
  choose x hx hxg using h'
  obtain ⟨a₀⟩ := l.nonempty_of_mem univ_mem |>.to_type
  let w : ∀ p, V p := fun p => if h : ∃ i, p ∈ U i then x h.choose ⟨p, h.choose_spec⟩ else g a₀ p
  have hw : ∀ i (p : U i), x i p = w p := fun i p => by
    have h : ∃ i, p.1 ∈ U i := ⟨i, p.2⟩
    obtain ⟨a, h1, h2⟩ := ((hxg i p).and (hxg _ ⟨p, h.choose_spec⟩)).exists
    simpa [w, h] using h1.symm.trans h2
  exact ⟨w, fun i => ⟨(funext (hw i) : x i = res (U i) w) ▸ hx i, fun p => hw i p ▸ hxg i p⟩⟩

lemma W_directed : Directed (· ⊆ ·) (W (Q := Q)) := by
  classical
  intro F G
  exact ⟨F ∪ G, fun p hp => by simp [W] at hp ⊢; exact Or.inl hp,
    fun p hp => by simp [W] at hp ⊢; exact Or.inr hp⟩

/-! ## Boundary cases -/

theorem triangle_boundary :
    (∀ p, ∃ i, p ∈ JoinDependency.Examples.NoRunningIntersection.U i) ∧
    (∀ (e : ∀ i, Set (∀ p : JoinDependency.Examples.NoRunningIntersection.U i,
      Examples.NoRunningIntersection.B p)) i, (e i).Finite) ∧
    ¬ Directed (· ⊆ ·) JoinDependency.Examples.NoRunningIntersection.U ∧
    ¬ FreeRealization (V := Examples.NoRunningIntersection.B) Set.univ
      JoinDependency.Examples.NoRunningIntersection.U := by
  refine ⟨Agreement.Rejoining.Examples.Triangle.cover, fun e i => Set.toFinite _, ?_,
    Agreement.Rejoining.Examples.Triangle.univ_jd_not_free.2⟩
  intro h
  obtain ⟨k, h0, h1⟩ := h 0 1
  have a : (1 : Fin 3) ≠ k := h0 (show (1 : Fin 3) ≠ 0 by decide)
  have b : (0 : Fin 3) ≠ k := h1 (show (0 : Fin 3) ≠ 1 by decide)
  have c : (2 : Fin 3) ≠ k := h0 (show (2 : Fin 3) ≠ 0 by decide)
  fin_cases k <;> simp_all

end Cascade.Form.Glue.Windows.FiniteLocalSets
