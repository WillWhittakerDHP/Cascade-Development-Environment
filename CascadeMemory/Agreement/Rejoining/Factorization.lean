import Mathlib
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.Agreement.Rejoining.Reconstruction

/-!
# Gluing factors into a carrier condition and a free-realization condition

The windows and `Glue` are those of `Form.Glue.Windows.JoinDependency`, the hull `H U S` is that of
`Form.Splits.LocalHull`, and extraction and reconstruction are those of `Agreement.Rejoining.Reconstruction`.

1. `canon` is the reconstruction `Reconstruction.R` for the descriptions `res (U i)`, and
   `Field · (res (U i))` is the extraction `Reconstruction.E`.  Hence some `G` realizes `e` in `S` iff `canon S U e`
   does (`exists_realized_iff_canon`), and `field_subset_iff_subset_canon` is a Galois connection.
2. For a cover, `JD S U ↔ H U S ⊆ S` (`jd_iff_hull_subset`).  If `e` is locally attainable from `S` and
   `H U S ⊆ S`, realization in `univ` gives realization of `e` in `S` by `canon S U e`
   (`realized_canon_of_realized_univ`, for any windows).  For a cover by a nonempty family of windows,
   `Glue S U ↔ JD S U ∧ FreeRealization S U` (`glue_iff_jd_and_free`).  A running-intersection ordering gives free
   realization (`free_of_running`).  On the triangle the full product satisfies the join dependency without free
   realization, and the diagonal has both (`Examples.Triangle.univ_jd_not_free`, `Examples.Triangle.diag_jd_and_free`).
3. The family `W` of all finite windows covers (`W_cover`).  On a countable type gluing at these windows is the join
   dependency (`Form.Glue.Windows.Cofinality.glue_iff_jd_of_cofinal`).

`Cascade.Agreement.Rejoining.Factorization.exists_realized_iff_canon`, with `S` everything, is the case of relations
of Proposition 5.1 of SRC-0060 (Abramsky and Carù, arXiv 1911.03521v1, p. 15): local valuations agree globally iff
their combination projects back to each of them. That the combination is then the most informative is
`Cascade.Agreement.Rejoining.Factorization.field_subset_iff_subset_canon`.
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Factorization

open Cascade.Answer Form.Glue.Windows.JoinDependency
open Form.Splits.LocalHull (H proj_eq_iff)

variable {P ι : Type} {V : P → Type}

/-! ## 1. The canonical candidate is the reconstruction -/

theorem exists_realized_iff_canon (S : Set (∀ p, V p)) (U : ι → Set P)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    (∃ G, Realized S U e G) ↔ Realized S U e (canon S U e) :=
  Reconstruction.realize_iff e

theorem field_subset_iff_subset_canon {S G : Set (∀ p, V p)} (hG : G ⊆ S) (U : ι → Set P)
    (e : ∀ i, Set (∀ p : U i, V p)) :
    (∀ i, Field G (res (U i)) ⊆ e i) ↔ G ⊆ canon S U e :=
  Reconstruction.gc hG e

/-! ## 2. Factorization: carrier condition and free realization -/

/-- Free realization: every locally attainable, pairwise compatible family is realized in the
full product.  The carrier `S` enters only through its window fields `Field S (res (U i))`. -/
def FreeRealization (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ e : ∀ i, Set (∀ p : U i, V p), LocallyAttainable S U e → PairwiseCompatible U e →
    ∃ G, Realized Set.univ U e G

variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

theorem jd_iff_hull_subset (hcov : ∀ p, ∃ i, p ∈ U i) : JD S U ↔ H U S ⊆ S := by
  rw [jd_iff_rectangle hcov]
  exact forall_congr' fun g => imp_congr_left <| forall_congr' fun i => exists_congr fun d =>
    and_congr_right fun _ => eq_comm.trans (proj_eq_iff _ _ _)

lemma locallyAttainable_univ (hA : LocallyAttainable S U e) : LocallyAttainable Set.univ U e :=
  fun i _ hx => let ⟨s, _, h⟩ := hA i hx; ⟨s, trivial, h⟩

theorem canon_univ_eq (hA : LocallyAttainable S U e) (hH : H U S ⊆ S) :
    canon Set.univ U e = canon S U e :=
  Set.ext fun _ => ⟨fun hg =>
    ⟨hH fun i => (hA i (hg.2 i)).imp fun _ h => ⟨h.1, (proj_eq_iff _ _ _).1 h.2.symm⟩, hg.2⟩,
    fun hg => ⟨trivial, hg.2⟩⟩

theorem realized_canon_of_realized_univ (hA : LocallyAttainable S U e) (hH : H U S ⊆ S)
    {G : Set (∀ p, V p)} (h : Realized Set.univ U e G) : Realized S U e (canon S U e) := by
  have h' := (exists_realized_iff_canon _ _ _).mp ⟨G, h⟩
  rw [canon_univ_eq hA hH] at h'
  exact ⟨fun _ hs => hs.1, h'.2⟩

theorem realized_univ_of_realized {G : Set (∀ p, V p)} (h : Realized S U e G) :
    Realized Set.univ U e G :=
  ⟨Set.subset_univ _, h.2⟩

theorem glue_iff_jd_and_free [Nonempty ι] (hcov : ∀ p, ∃ i, p ∈ U i) :
    Glue S U ↔ JD S U ∧ FreeRealization S U := by
  constructor
  · intro h
    exact ⟨jd_of_glue h, fun e hA hc =>
      let ⟨G, hG⟩ := h e hA hc; ⟨G, realized_univ_of_realized hG⟩⟩
  · rintro ⟨hJ, hF⟩ e hA hc
    obtain ⟨G, hG⟩ := hF e hA hc
    exact ⟨_, realized_canon_of_realized_univ hA ((jd_iff_hull_subset hcov).mp hJ) hG⟩

theorem free_of_running {n : ℕ} {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hRI : RunningIntersection U) : FreeRealization S U :=
  fun e hA hc => ⟨_, realized_canon_univ hRI e (locallyAttainable_univ hA) hc⟩

/-- `Cascade.Form.Glue.Windows.JoinDependency.glue_of_jd` for covers, from the factorization and `free_of_running`. -/
example {n : ℕ} [NeZero n] {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hcov : ∀ p, ∃ i, p ∈ U i) (hRI : RunningIntersection U) (hJ : JD S U) : Glue S U :=
  (glue_iff_jd_and_free hcov).mpr ⟨hJ, free_of_running hRI⟩

end Cascade.Agreement.Rejoining.Factorization
namespace Cascade.Agreement.Rejoining.Examples.Triangle
open Cascade.Answer Cascade.Form.Glue.Windows.JoinDependency
variable {P ι : Type} {V : P → Type}
variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

open Examples.NoRunningIntersection

lemma cover : ∀ p : Fin 3, ∃ i, p ∈ Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U i := by
  intro p
  fin_cases p
  · exact ⟨1, by simp [Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U]⟩
  · exact ⟨0, by simp [Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U]⟩
  · exact ⟨0, by simp [Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U]⟩

theorem univ_jd_not_free :
    JD (V := B) Set.univ Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U ∧
      ¬ Factorization.FreeRealization (V := B) Set.univ
        Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U := by
  obtain ⟨hJ, hG⟩ := full_jd_not_glue
  exact ⟨hJ, fun hF => hG ((Factorization.glue_iff_jd_and_free cover).mpr ⟨hJ, hF⟩)⟩

theorem diag_jd_and_free :
    JD (V := B) diag Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U ∧
      Factorization.FreeRealization (V := B) diag Form.Glue.Windows.JoinDependency.Examples.NoRunningIntersection.U :=
  (Factorization.glue_iff_jd_and_free cover).mp diag_glue.1

end Cascade.Agreement.Rejoining.Examples.Triangle
namespace Cascade.Agreement.Rejoining.Factorization
open Cascade.Answer Cascade.Form.Glue.Windows.JoinDependency
variable {P ι : Type} {V : P → Type}
variable {S : Set (∀ p, V p)} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

/-! ## 3. All finite windows of a type -/

/-- Windows indexed by finite subsets: `W F = ↑F`. -/
def W {Q : Type} (F : Finset Q) : Set Q := ↑F

lemma W_cover {Q : Type} [DecidableEq Q] : ∀ p : Q, ∃ F : Finset Q, p ∈ W F :=
  fun p => ⟨{p}, by simp [W]⟩

instance {Q : Type} (F : Finset Q) : Finite (W F) := (Finset.finite_toSet F).to_subtype

end Cascade.Agreement.Rejoining.Factorization
