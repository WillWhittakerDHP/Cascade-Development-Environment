import CascadeMemory.Withdrawal.Partners.Equivalence
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number of hitting profiles

A side is a relation from readings to interface values, and its profile says which tests each reading meets.  A profile
is a free choice, for each reading, of the union of the tests that the reading misses (`profile_eq_iff_missed`,
`missed_surjective`).  So for finitely many readings the number of profiles is the number of unions of tests, the empty
union included, to the power of the number of readings (`card_range_profile`).  With `pequiv_iff_profileEq` this is the
number of classes of sides that a class of partners distinguishes, when every relation may arise.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Partners

variable {U T : Type*}

/-- The hitting profile of a side on the tests in `𝒮`, as a saved value. -/
def profile (𝒮 : Set (Set T)) (L : U → T → Prop) (u : U) (S : 𝒮) : Prop := Hits L u S

theorem profile_eq_iff {𝒮 : Set (Set T)} {L L' : U → T → Prop} :
    profile 𝒮 L = profile 𝒮 L' ↔ ProfileEq 𝒮 L L' := by
  simp [funext_iff, profile, ProfileEq, Hits, FutureTests.Calculus.Same]

/-- For each reading, the union of the tests that it misses. -/
def missed (𝒮 : Set (Set T)) (L : U → T → Prop) (u : U) : UnionClosure 𝒮 :=
  ⟨⋃₀ {S ∈ 𝒮 | ¬ Hits L u S}, _, Set.sep_subset _ _, rfl⟩

theorem profile_eq_iff_missed {𝒮 : Set (Set T)} {L L' : U → T → Prop} :
    profile 𝒮 L = profile 𝒮 L' ↔ missed 𝒮 L = missed 𝒮 L' := by
  have key (L : U → T → Prop) (u : U) (S : Set T) (hS : S ∈ 𝒮) : Hits L u S ↔ ¬ S ⊆ (missed 𝒮 L u : Set T) :=
    ⟨fun ⟨t, hL, ht⟩ h => let ⟨_, hV, htV⟩ := h ht; hV.2 ⟨t, hL, htV⟩,
      fun h => by_contra fun hn => h (Set.subset_sUnion_of_mem (show S ∈ {S ∈ 𝒮 | ¬ Hits L u S} from ⟨hS, hn⟩))⟩
  rw [profile_eq_iff]
  constructor
  · exact fun h => funext fun u => Subtype.ext (congrArg Set.sUnion (Set.ext fun S =>
      and_congr_right fun hS => not_congr (h u S hS)))
  · exact fun h u S hS => (key L u S hS).trans (by rw [h]; exact (key L' u S hS).symm)

theorem missed_surjective (𝒮 : Set (Set T)) : Function.Surjective (missed (U := U) 𝒮) := by
  intro B
  refine ⟨fun u t => t ∉ (B u : Set T), funext fun u => Subtype.ext ?_⟩
  obtain ⟨F, hF, hB⟩ := (B u).2
  refine Set.Subset.antisymm (Set.sUnion_subset fun S hS t ht => by_contra fun h => hS.2 ⟨t, h, ht⟩) ?_
  intro t ht
  obtain ⟨S, hS, htS⟩ : t ∈ ⋃₀ F := hB ▸ ht
  exact ⟨S, ⟨hF hS, fun ⟨s, hn, hs⟩ => hn (hB ▸ ⟨S, hS, hs⟩)⟩, htS⟩

theorem card_range_profile [Finite U] (𝒮 : Set (Set T)) :
    Nat.card (Set.range (profile (U := U) 𝒮)) = Nat.card (UnionClosure 𝒮) ^ Nat.card U := by
  rw [← Nat.card_fun]
  refine Nat.card_congr (Equiv.ofBijective (fun p => missed 𝒮 p.2.choose) ⟨fun p p' h => ?_, fun B => ?_⟩)
  · exact Subtype.ext (p.2.choose_spec.symm.trans ((profile_eq_iff_missed.2 h).trans p'.2.choose_spec))
  · obtain ⟨L, rfl⟩ := missed_surjective 𝒮 B
    let p : Set.range (profile (U := U) 𝒮) := ⟨_, L, rfl⟩
    exact ⟨p, profile_eq_iff_missed.1 p.2.choose_spec⟩

end Cascade.Withdrawal.Partners
