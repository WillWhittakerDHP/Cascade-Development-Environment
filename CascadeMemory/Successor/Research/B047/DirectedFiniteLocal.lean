import Mathlib
import Research.WindowGluing
import Research.B026.Factor

/-!
# B047 — free realization for compatible families with finite local sets (vfy3sx8t, conj. 1)

Nothing here is adopted.  Uses unchanged `Research.WindowGluing.{res, resSub, PairwiseCompatible,
Realized, canon, LocallyAttainable}` and `Research.B026.Factor.{FreeRealization, W}`.

Setting: constituents `Q` (any type), value types `V p` (any), windows `U : ι → Set Q` forming a
directed family (`Directed (· ⊆ ·) U`) that covers `Q`.  Windows may be infinite; no countability.

* `extend_of_finite`: if `e` is pairwise compatible and every local set `e i` is finite, every
  `z ∈ e K` is the window reading of a full assignment `g` all of whose window readings lie in `e`.
  (Compactness of `∏ i, e i` with discrete topologies: the inverse limit of the finite system
  surjects onto each stage.)
* `realized_canon_univ_of_finite`: such `e` is realized in the full product by `canon univ U e`.
* `free_of_finite_windows_values`: finite windows and finite value types make every local set
  finite, so `FreeRealization S U` holds for every directed cover by finite windows; and
  `free_finite_W` is the corollary for finite values on all finite windows (first stated by the
  B026 critic as `Compact.free_finite`, with its own Tychonoff extension step `extend_finite`;
  both are instances of the theorems here and are stated only here).
* Contrast (cited, not reproved): `Research.B026.Factor.Uncountable.univ_jd_not_glue` — with
  infinite local sets (injective `ℕ`-labellings on finite windows of an uncountable type) the
  conclusion fails.
-/

set_option autoImplicit false

namespace Research.B047.DirectedFiniteLocal

open Cascade.Answer Research.WindowGluing Research.B026.Factor

variable {Q ι : Type} {V : Q → Type}

/-- Compatibility gives, for any `y ∈ e k`, a member of `e i` agreeing with `y` on `U i ∩ U k`. -/
lemma exists_agree {U : ι → Set Q} {e : ∀ i, Set (∀ p : U i, V p)} (hc : PairwiseCompatible U e)
    (i k : ι) {y : ∀ p : U k, V p} (hy : y ∈ e k) :
    ∃ w ∈ e i, ∀ p (hi : p ∈ U i) (hk : p ∈ U k), w ⟨p, hi⟩ = y ⟨p, hk⟩ := by
  have hm : resSub (Set.inter_subset_right : U i ∩ U k ⊆ U k) y ∈
      Field (e i) (resSub (Set.inter_subset_left : U i ∩ U k ⊆ U i)) := by
    rw [hc i k]; exact ⟨y, hy, rfl⟩
  obtain ⟨w, hw, hwy⟩ := hm
  exact ⟨w, hw, fun p hi hk => congrFun hwy ⟨p, hi, hk⟩⟩

/-- **Finite local sets suffice** (vfy3sx8t, conjecture 1), on any directed cover. -/
theorem extend_of_finite {U : ι → Set Q} (hdir : Directed (· ⊆ ·) U)
    (hcov : ∀ p, ∃ i, p ∈ U i) {e : ∀ i, Set (∀ p : U i, V p)} (hfin : ∀ i, (e i).Finite)
    (hc : PairwiseCompatible U e) (K : ι) (z : ∀ p : U K, V p) (hz : z ∈ e K) :
    ∃ g : ∀ p, V p, (∀ i, res (U i) g ∈ e i) ∧ res (U K) g = z := by
  classical
  haveI : Nonempty ι := ⟨K⟩
  letI : ∀ i, TopologicalSpace (e i) := fun _ => ⊥
  haveI : ∀ i, DiscreteTopology (e i) := fun _ => ⟨rfl⟩
  haveI : ∀ i, Finite (e i) := fun i => (hfin i).to_subtype
  haveI : ∀ i, CompactSpace (e i) := fun _ => Finite.compactSpace
  -- the stage condition and the pairwise agreement conditions are closed
  let s0 : Set (∀ i, e i) := {x | (x K).1 = z}
  let t : ι × ι → Set (∀ i, e i) := fun ij =>
    {x | ∀ p (h1 : p ∈ U ij.1) (h2 : p ∈ U ij.2), (x ij.1).1 ⟨p, h1⟩ = (x ij.2).1 ⟨p, h2⟩}
  have hs0 : IsCompact s0 := show IsCompact ((fun x : ∀ i, e i => x K) ⁻¹' {y : e K | y.1 = z}) from
    ((isClosed_discrete {y : e K | y.1 = z}).preimage (continuous_apply K)).isCompact
  have ht : ∀ ij, IsClosed (t ij) := fun ij =>
    show IsClosed ((fun x : ∀ i, e i => (x ij.1, x ij.2)) ⁻¹'
      {pr : e ij.1 × e ij.2 | ∀ p (h1 : p ∈ U ij.1) (h2 : p ∈ U ij.2),
        pr.1.1 ⟨p, h1⟩ = pr.2.1 ⟨p, h2⟩}) from
    (isClosed_discrete {pr : e ij.1 × e ij.2 | ∀ p (h1 : p ∈ U ij.1) (h2 : p ∈ U ij.2),
      pr.1.1 ⟨p, h1⟩ = pr.2.1 ⟨p, h2⟩}).preimage
      ((continuous_apply ij.1).prodMk (continuous_apply ij.2))
  obtain ⟨x, hx0, hx⟩ := hs0.inter_iInter_nonempty t ht (by
    intro u
    obtain ⟨k, hk⟩ := hdir.finset_le (insert K (u.image Prod.fst ∪ u.image Prod.snd))
    have hKk : U K ⊆ U k := hk K (Finset.mem_insert_self _ _)
    have h1k : ∀ ij ∈ u, U ij.1 ⊆ U k := fun ij hij =>
      hk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hij)))
    have h2k : ∀ ij ∈ u, U ij.2 ⊆ U k := fun ij hij =>
      hk _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hij)))
    obtain ⟨y, hy, hyz⟩ := exists_agree hc k K hz
    choose w hw hwy using fun i => exists_agree hc i k hy
    refine ⟨fun i => ⟨w i, hw i⟩, ?_, ?_⟩
    · show w K = z
      funext ⟨p, hp⟩
      exact (hwy K p hp (hKk hp)).trans (hyz p (hKk hp) hp)
    · simp only [Set.mem_iInter]
      intro ij hij p h1 h2
      exact (hwy ij.1 p h1 (h1k ij hij h1)).trans (hwy ij.2 p h2 (h2k ij hij h2)).symm)
  simp only [Set.mem_iInter] at hx
  choose c hcp using hcov
  refine ⟨fun p => (x (c p)).1 ⟨p, hcp p⟩, fun i => ?_, ?_⟩
  · have : res (U i) (fun p => (x (c p)).1 ⟨p, hcp p⟩) = (x i).1 := by
      funext ⟨p, hp⟩
      exact hx (c p, i) p (hcp p) hp
    rw [this]; exact (x i).2
  · have : res (U K) (fun p => (x (c p)).1 ⟨p, hcp p⟩) = (x K).1 := by
      funext ⟨p, hp⟩
      exact hx (c p, K) p (hcp p) hp
    rw [this]; exact hx0

/-- Such a family is realized in the full product by its canonical candidate. -/
theorem realized_canon_univ_of_finite {U : ι → Set Q} (hdir : Directed (· ⊆ ·) U)
    (hcov : ∀ p, ∃ i, p ∈ U i) (e : ∀ i, Set (∀ p : U i, V p)) (hfin : ∀ i, (e i).Finite)
    (hc : PairwiseCompatible U e) : Realized Set.univ U e (canon Set.univ U e) := by
  refine ⟨Set.subset_univ _, fun K => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hs.2 K
  · intro z hz
    obtain ⟨g, hg, hgz⟩ := extend_of_finite hdir hcov hfin hc K z hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

/-- `FreeRealization` restricted to families with finite local sets. -/
theorem free_of_finite_local {U : ι → Set Q} (hdir : Directed (· ⊆ ·) U)
    (hcov : ∀ p, ∃ i, p ∈ U i) (S : Set (∀ p, V p)) (e : ∀ i, Set (∀ p : U i, V p))
    (_hA : LocallyAttainable S U e) (hc : PairwiseCompatible U e) (hfin : ∀ i, (e i).Finite) :
    ∃ G, Realized Set.univ U e G :=
  ⟨_, realized_canon_univ_of_finite hdir hcov e hfin hc⟩

/-- Finite windows and finite value types make every local set finite: full `FreeRealization`
on any directed cover by finite windows. -/
theorem free_of_finite_windows_values [∀ p, Finite (V p)] {U : ι → Set Q} [∀ i, Finite (U i)]
    (hdir : Directed (· ⊆ ·) U) (hcov : ∀ p, ∃ i, p ∈ U i) (S : Set (∀ p, V p)) :
    FreeRealization S U :=
  fun e hA hc => free_of_finite_local hdir hcov S e hA hc fun _ => Set.toFinite _

lemma W_directed : Directed (· ⊆ ·) (W (Q := Q)) := by
  classical
  intro F G
  exact ⟨F ∪ G, fun p hp => by simp [W] at hp ⊢; exact Or.inl hp,
    fun p hp => by simp [W] at hp ⊢; exact Or.inr hp⟩

/-- Corollary: finite values, all finite windows. -/
theorem free_finite_W [∀ p, Finite (V p)] (S : Set (∀ p, V p)) :
    FreeRealization S (W (Q := Q)) := by
  classical
  exact free_of_finite_windows_values W_directed W_cover S

/-- All finite windows of any type, any value types: finite local sets suffice. -/
theorem realized_W_of_finite (e : ∀ F : Finset Q, Set (∀ p : W F, V p))
    (hfin : ∀ F, (e F).Finite) (hc : PairwiseCompatible W e) :
    Realized Set.univ W e (canon Set.univ W e) := by
  classical
  exact realized_canon_univ_of_finite W_directed W_cover e hfin hc

/-! ## Boundary cases -/

/-- **Directedness cannot be dropped**: the triangle windows `{p | p ≠ i}` on `Fin 3 → Bool` cover
`Fin 3`, every local set is finite, yet free realization fails
(`Research.B026.Factor.Triangle.univ_jd_not_free`); the family is not directed. -/
theorem triangle_boundary :
    (∀ p, ∃ i, p ∈ Research.WindowGluing.Triangle.U i) ∧
    (∀ (e : ∀ i, Set (∀ p : Research.WindowGluing.Triangle.U i, Triangle.B p)) i, (e i).Finite) ∧
    ¬ Directed (· ⊆ ·) Research.WindowGluing.Triangle.U ∧
    ¬ FreeRealization (V := Triangle.B) Set.univ Research.WindowGluing.Triangle.U := by
  refine ⟨Research.B026.Factor.Triangle.cover, fun e i => Set.toFinite _, ?_,
    Research.B026.Factor.Triangle.univ_jd_not_free.2⟩
  intro h
  obtain ⟨k, h0, h1⟩ := h 0 1
  have a : (1 : Fin 3) ≠ k := h0 (show (1 : Fin 3) ≠ 0 by decide)
  have b : (0 : Fin 3) ≠ k := h1 (show (0 : Fin 3) ≠ 1 by decide)
  have c : (2 : Fin 3) ≠ k := h0 (show (2 : Fin 3) ≠ 0 by decide)
  fin_cases k <;> simp_all

/-- Infinite value types with finite local sets: on `ℝ` with `ℕ` values, the family "zero on the
window" is realized (a small instance of `realized_W_of_finite` beyond finite value types). -/
theorem real_nat_zero_realized :
    Realized (V := fun _ : ℝ => ℕ) Set.univ W
      (fun F => {fun _ => 0}) (canon Set.univ W (fun F => {fun _ => 0})) := by
  refine realized_W_of_finite _ (fun _ => Set.finite_singleton _) ?_
  intro F G
  simp only [Cascade.Answer.Field, Set.image_singleton]
  rfl

end Research.B047.DirectedFiniteLocal
