import CascadeMemory.Form.Glue.Windows.ExactRealization

/-!
# When the free criterion decides realization in a carrier

For a nonempty family of covering windows, the join dependency of a carrier says exactly that an attainable family is
realized in it iff every local reading extends to a whole in the full product (`jd_iff_realized_iff_exactlyRealized`).
On all finite windows it says that the carrier contains each condition whose finite restrictions are those of its
members (`jd_finite_windows_iff`).  A condition's own readings are realized in a carrier iff the carrier contains it
(`realized_singletons_iff`).

A family is realized in the full product iff every local reading extends to a whole
(`realized_univ_iff_exactlyRealized`).  On directed covers by finite windows, with finite value types, every compatible
family is (`free_of_finite_windows_values`).  On directed covers by finite windows, with nonempty value types, the full
product glues iff at most countably many constituents have infinitely many values
(`glue_univ_iff_countable_infinite`).  So on all finite windows of an uncountable type the full product of copies of `ℕ`
does not glue, although it satisfies the join dependency.
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Factorization
open Form.Glue.Windows JoinDependency ExactRealization

variable {P ι : Type} {V : P → Type} {S : Set (∀ p, V p)} {U : ι → Set P}

theorem pairwiseCompatible_of_agree {e : ∀ i, Set (∀ p : U i, V p)}
    (h : ∀ i j, ∀ x ∈ e i, ∃ y ∈ e j, ∀ p (hi : p ∈ U i) (hj : p ∈ U j), y ⟨p, hj⟩ = x ⟨p, hi⟩) :
    PairwiseCompatible U e := by
  refine fun i j => Set.Subset.antisymm ?_ ?_ <;> rintro _ ⟨x, hx, rfl⟩
  · obtain ⟨y, hy, hxy⟩ := h i j x hx
    exact ⟨y, hy, funext fun p => hxy p p.2.1 p.2.2⟩
  · obtain ⟨y, hy, hxy⟩ := h j i x hx
    exact ⟨y, hy, funext fun p => hxy p p.2.2 p.2.1⟩

theorem realized_univ_iff_exactlyRealized {e : ∀ i, Set (∀ p : U i, V p)} :
    (∃ G, Realized Set.univ U e G) ↔ ExactlyRealized U e := by
  rw [exists_realized_iff_canon]
  refine ⟨fun h i z hz => ?_, fun h => ⟨Set.subset_univ _, fun i => Set.Subset.antisymm ?_ fun z hz => ?_⟩⟩
  · obtain ⟨g, hg, hgz⟩ := (h.2 i).superset hz
    exact ⟨g, hg.2, hgz⟩
  · rintro _ ⟨g, hg, rfl⟩
    exact hg.2 i
  · obtain ⟨g, hg, hgz⟩ := h i z hz
    exact ⟨g, ⟨trivial, hg⟩, hgz⟩

theorem free_of_finite_windows_values [∀ p, Finite (V p)] [∀ i, Finite (U i)] (hd : Directed (· ⊆ ·) U)
    (hv : ∀ p, ∃ i, p ∈ U i) (S : Set (∀ p, V p)) : FreeRealization S U :=
  fun _ _ hc => realized_univ_iff_exactlyRealized.2 (exact_of_finite hd hv (fun _ => Set.toFinite _) hc)

theorem glue_univ_iff_countable_infinite [∀ p, Nonempty (V p)] (hd : Directed (· ⊆ ·) U) (hv : ∀ p, ∃ i, p ∈ U i)
    (hfin : ∀ i, (U i).Finite) : Glue (V := V) Set.univ U ↔ {p | Infinite (V p)}.Countable := by
  classical
  rw [← exact_iff_countable_infinite hd hv hfin]
  refine forall_congr' fun e => ⟨fun h hc => realized_univ_iff_exactlyRealized.1 (h (fun i x _ => ?_) hc),
    fun h _ hc => realized_univ_iff_exactlyRealized.2 (h hc)⟩
  exact ⟨fun p => if hp : p ∈ U i then x ⟨p, hp⟩ else Classical.arbitrary _, trivial,
    funext fun a => by simp [res, a.2]⟩

theorem realized_singletons_iff [Nonempty ι] (hcov : ∀ p, ∃ i, p ∈ U i) (g : ∀ p, V p) :
    (∃ G, Realized S U (fun i => {res (U i) g}) G) ↔ g ∈ S := by
  refine ⟨fun ⟨G, hGS, hG⟩ => ?_, fun h => ⟨{g}, by simpa, fun i => Set.image_singleton⟩⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨s, hs, -⟩ := (hG i).superset rfl
  suffices s = g from this ▸ hGS hs
  funext p
  obtain ⟨j, hj⟩ := hcov p
  exact congrFun ((hG j).subset ⟨s, hs, rfl⟩ : res (U j) s = _) ⟨p, hj⟩

theorem jd_iff_realized_iff_exactlyRealized [Nonempty ι] (hcov : ∀ p, ∃ i, p ∈ U i) :
    JD S U ↔ ∀ e, LocallyAttainable S U e → ((∃ G, Realized S U e G) ↔ ExactlyRealized U e) := by
  refine ⟨fun h e hA => ?_, fun h => (jd_iff_rectangle hcov).2 fun g hg => ?_⟩
  · rw [← realized_univ_iff_exactlyRealized]
    exact ⟨fun ⟨G, hG⟩ => ⟨G, realized_univ_of_realized hG⟩,
      fun ⟨_, hG⟩ => ⟨_, realized_canon_of_realized_univ hA ((jd_iff_hull_subset hcov).1 h) hG⟩⟩
  · refine (realized_singletons_iff hcov g).1 ((h _ ?_).2 ?_)
    · rintro i _ rfl
      exact hg i
    · rintro i _ rfl
      exact ⟨g, fun _ => rfl, rfl⟩

theorem jd_finite_windows_iff {S : Set (∀ p, V p)} :
    JD S W ↔ ∀ g, (∀ F : Finset P, ∃ s ∈ S, ∀ p ∈ F, s p = g p) → g ∈ S := by
  classical
  rw [jd_iff_rectangle W_cover]
  refine forall_congr' fun g => imp_congr_left <| forall_congr' fun F =>
    exists_congr fun s => and_congr_right fun _ => ?_
  exact ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p.1 p.2⟩

end Cascade.Agreement.Rejoining.Factorization
