import CascadeMemory.Reorganization.Refinement.Directional

/-!
# Membership carried to occurrence in a value

An orthogonal decomposition beneath an old place ends the membership of its bearers
(`Cascade.Reorganization.Refinement.refines_not_member`): the values there are tuples.  Reading the old membership of a
bearer as its occurrence, at any depth, in some value of the new place carries it across a constituency correspondence,
provided that no blob at or below the new place has an empty meaning.  Only one direction needs the proviso: a bearer
that occurs in a value is always a constituent (`FinHigraph.constituent_of_entry`), but a constituent beside an empty
component may occur in no value (`Cascade.Examples.Listed.annihilation_example`).
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph Correspondence.Harel

theorem constituent_iff_exists_entry {n : ℕ} {D : Type} (H : FinHigraph n) (μ : Fin n → List D) {x : Fin n} {b : D}
    (hne : ∀ y, H.SubStar x y → ∃ v, OrdMeans H μ y v) :
    ConstituentOf H μ x b ↔ ∃ v, OrdMeans H μ x v ∧ b ∈ entries v := by
  classical
  constructor
  · rintro ⟨a, ha, h0, hb⟩
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨.atom b, .atom h0 hb, rfl⟩
    | @head x y hy _ ih =>
      obtain ⟨v, hv, hbv⟩ := ih fun z hz => hne z (.head hy hz)
      by_cases hp : H.partitioned x = true
      · have : ∀ c ∈ H.labels x, ∃ w, (∃ z ∈ H.component x c, OrdMeans H μ z w) ∧ (c = H.comp x y → w = v) := by
          intro c hc
          by_cases e : c = H.comp x y
          · exact ⟨v, ⟨y, (H.mem_component_iff ..).2 ⟨hy, e.symm⟩, hv⟩, fun _ => rfl⟩
          · obtain ⟨z, hz, e'⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
            obtain ⟨w, hw⟩ := hne z (.single hz)
            exact ⟨w, ⟨z, (H.mem_component_iff ..).2 ⟨hz, e'⟩, hw⟩, fun h => absurd h e⟩
        choose! f hf hf' using this
        have hc : H.comp x y ∈ H.labels x := List.mem_dedup.2 (List.mem_map_of_mem hy)
        exact ⟨_, .prod hp (ordMeansTup_of_forall H μ f _ hf),
          (mem_entriesList_map f b _).2 ⟨_, hc, by rwa [hf' _ hc rfl]⟩⟩
      · exact ⟨v, .union (List.ne_nil_of_mem hy) (by simpa using hp) hy hv, hbv⟩
  · exact fun ⟨_, hv, hb⟩ => constituent_of_entry H μ hv hb

theorem member_iff_exists_entry {O O' : Org} {g : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n} {bs : ℕ → Prop}
    (hcc : ConstituencyCorrespondence O O' g bs) (X : Fin O.n) {b : ℕ} (hb : bs b)
    (hu : ∀ y, O.H.SubStar X y → O.H.partitioned y = false)
    (hne : ∀ y, O'.H.SubStar (gF g hr X) y → ∃ v, OrdMeans O'.H O'.μ y v) :
    OrdMeans O.H O.μ X (.atom b) ↔ ∃ v, OrdMeans O'.H O'.μ (gF g hr X) v ∧ b ∈ entries v := by
  rw [means_atom_iff_constituent_of_unpartitioned _ _ hu, ← cc_fin (hr := hr) hcc X hb,
    constituent_iff_exists_entry _ _ hne]

end Cascade.Reorganization.Refinement
