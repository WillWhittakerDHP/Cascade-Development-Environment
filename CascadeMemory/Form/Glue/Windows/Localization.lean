import CascadeMemory.Form.Glue.Windows.ExactRealization

/-!
# Localizing a compatible family at one reading

On a directed family of windows, a compatible family of local sets and a reading `z` of it give the readings that
occur together with `z` in a common larger window.  They form a compatible family of nonempty local sets, whose wholes
are the wholes of the given family that extend `z`.  So in a class of compatible families closed under this step, if
every family has a whole, every family is exactly realized.  The step keeps the constituents, the value types and the
windows, and it keeps finite local sets finite and, over compact Hausdorff value types, closed ones closed.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.Localization

open Cascade.Answer JoinDependency ExactRealization
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

/-- The readings on `U j` that some allowed reading of a window containing `U i` and `U j` has together with `z`. -/
def localize (e : ∀ i, Set (∀ p : U i, V p)) (i : ι) (z : ∀ p : U i, V p) (j : ι) : Set (∀ p : U j, V p) :=
  {x | ∃ (k : ι) (hi : U i ⊆ U k) (hj : U j ⊆ U k), ∃ y ∈ e k, resSub hi y = z ∧ resSub hj y = x}

theorem localize_eq (hd : Directed (· ⊆ ·) U) (hc : PairwiseCompatible U e) {i j k : ι} (z : ∀ p : U i, V p)
    (hi : U i ⊆ U k) (hj : U j ⊆ U k) : localize e i z j = resSub hj '' {y ∈ e k | resSub hi y = z} := by
  refine Set.Subset.antisymm ?_ fun x ⟨y, ⟨hy, hz⟩, hx⟩ => ⟨k, hi, hj, y, hy, hz, hx⟩
  rintro _ ⟨l, hi', hj', y, hy, rfl, rfl⟩
  obtain ⟨m, hk, hl⟩ := hd k l
  obtain ⟨w, hw, rfl⟩ := (subCompatible_of_pairwise hc l m hl).superset hy
  exact ⟨resSub hk w, ⟨(subCompatible_of_pairwise hc k m hk).subset ⟨w, hw, rfl⟩, rfl⟩, rfl⟩

theorem localize_compatible (hd : Directed (· ⊆ ·) U) (hc : PairwiseCompatible U e) (i : ι) (z : ∀ p : U i, V p) :
    PairwiseCompatible U (localize e i z) := by
  refine (pairwise_iff_subCompatible hd _).2 fun j l h => ?_
  obtain ⟨k, hi, hl⟩ := hd i l
  rw [localize_eq hd hc z hi hl, localize_eq hd hc z hi (h.trans hl)]
  exact Set.image_image ..

theorem localize_subset (hc : PairwiseCompatible U e) (i : ι) (z : ∀ p : U i, V p) (j : ι) :
    localize e i z j ⊆ e j := by
  rintro _ ⟨k, -, hj, y, hy, -, rfl⟩
  exact (subCompatible_of_pairwise hc j k hj).subset ⟨y, hy, rfl⟩

theorem localize_nonempty (hd : Directed (· ⊆ ·) U) (hc : PairwiseCompatible U e) {i : ι} {z : ∀ p : U i, V p}
    (hz : z ∈ e i) (j : ι) : (localize e i z j).Nonempty := by
  obtain ⟨k, hi, hj⟩ := hd i j
  obtain ⟨y, hy, hyz⟩ := (subCompatible_of_pairwise hc i k hi).superset hz
  exact ⟨_, k, hi, hj, y, hy, hyz, rfl⟩

theorem localize_self {i : ι} {z : ∀ p : U i, V p} (hz : z ∈ e i) : localize e i z i = {z} :=
  Set.Subset.antisymm (fun _ ⟨_, _, _, _, _, h, h'⟩ => h'.symm.trans h)
    (Set.singleton_subset_iff.2 ⟨i, subset_rfl, subset_rfl, z, hz, rfl, rfl⟩)

theorem whole_localize_iff (hd : Directed (· ⊆ ·) U) (hc : PairwiseCompatible U e) {i : ι} {z : ∀ p : U i, V p}
    (hz : z ∈ e i) (g : ∀ p, V p) :
    (∀ j, res (U j) g ∈ localize e i z j) ↔ (∀ j, res (U j) g ∈ e j) ∧ res (U i) g = z := by
  refine ⟨fun h => ⟨fun j => localize_subset hc i z j (h j), (localize_self hz).subset (h i)⟩, fun ⟨h, hg⟩ j => ?_⟩
  obtain ⟨k, hi, hj⟩ := hd i j
  exact ⟨k, hi, hj, _, h k, hg, rfl⟩

theorem isClosed_localize [∀ p, TopologicalSpace (V p)] [∀ p, CompactSpace (V p)] [∀ p, T2Space (V p)]
    (hd : Directed (· ⊆ ·) U) (hc : PairwiseCompatible U e) (hcl : ∀ i, IsClosed (e i)) (i : ι)
    (z : ∀ p : U i, V p) (j : ι) : IsClosed (localize e i z j) := by
  obtain ⟨k, hi, hj⟩ := hd i j
  have hr : ∀ {l} (h : U l ⊆ U k), Continuous (resSub (V := V) h) := fun h =>
    continuous_pi fun p => continuous_apply (⟨p.1, h p.2⟩ : U k)
  rw [localize_eq hd hc z hi hj]
  exact (((hcl k).inter (isClosed_singleton.preimage (hr hi))).isCompact.image (hr hj)).isClosed

theorem exactlyRealized_of_class (hd : Directed (· ⊆ ·) U) {C : (∀ i, Set (∀ p : U i, V p)) → Prop}
    (hC : ∀ e i z, PairwiseCompatible U e → C e → z ∈ e i → C (localize e i z))
    (hw : ∀ e, PairwiseCompatible U e → C e → (∀ i, (e i).Nonempty) → ∃ g : ∀ p, V p, ∀ i, res (U i) g ∈ e i)
    (hc : PairwiseCompatible U e) (he : C e) : ExactlyRealized U e := fun i z hz =>
  let ⟨g, hg⟩ := hw _ (localize_compatible hd hc i z) (hC e i z hc he hz) (localize_nonempty hd hc hz)
  ⟨g, (whole_localize_iff hd hc hz g).1 hg⟩

end Cascade.Form.Glue.Windows.Localization
