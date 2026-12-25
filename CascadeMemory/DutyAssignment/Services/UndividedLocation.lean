import CascadeMemory.DutyAssignment.Services.Division

/-!
# Location for a joint requirement that comes with no division into duties

Let every history be admitted, and let the parts have disjoint windows that together cover all that the joint
requirement `W` depends on.  Consider the divisions into duties, one for each part on its own window, that can be met
together and that suffice for `W`.  Under all of them some part in `K` is in breach in every case of the evidence iff no
history that meets `W` looks to the parts in `K` as a case of the evidence does (`locatedTo_every_division_iff`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type}

theorem locatedTo_every_division_iff {u : J → Set ι} (hu : Pairwise fun i j => Disjoint (u i) (u j))
    {W : Set (∀ i, X i)} (hW : ReadsOnly (⋃ j, u j) (· ∈ W)) (E : Set (∀ i, X i)) (K : Set J) :
    (∀ D, WindowLocal u D → Sound Set.univ W D → (⋂ j, D j).Nonempty → LocatedTo E D K) ↔
      ∀ v ∈ E, ¬ ∃ y ∈ W, ∀ j ∈ K, AgreeOn (u j) v y := by
  classical
  constructor
  · rintro h v hv ⟨y, hy, hvy⟩
    obtain ⟨j, hj, hn⟩ := h (canon u {y}) (windowLocal_canon u _) (fun x hx => (hW x y fun i hi =>
        let ⟨j, hj⟩ := Set.mem_iUnion.1 hi
        let ⟨_, hg, hx⟩ := Set.mem_iInter.1 hx.2 j
        (hx i hj).trans (congrFun hg i)).2 hy)
      ⟨y, clears_canon u _ rfl⟩ v hv
    exact hn ⟨y, rfl, hvy j hj⟩
  · rintro h D hD hS ⟨y, hy⟩ v hv
    by_contra! hc
    let z := (⋃ j ∈ K, u j).piecewise v y
    have hz : ∀ j ∈ K, AgreeOn (u j) v z := fun j hj i hi =>
      (Set.piecewise_eq_of_mem _ _ _ (Set.mem_biUnion hj hi)).symm
    refine h v hv ⟨z, hS ⟨trivial, Set.mem_iInter.2 fun j => ?_⟩, hz⟩
    by_cases hj : j ∈ K
    · exact (hD j v z (hz j hj)).1 (hc j hj)
    · refine (hD j y z fun i hi => (Set.piecewise_eq_of_notMem _ _ _ fun hi' => ?_).symm).1 (Set.mem_iInter.1 hy j)
      obtain ⟨k, hk, hik⟩ := Set.mem_iUnion₂.1 hi'
      exact Set.disjoint_left.1 (hu fun e : j = k => hj (e ▸ hk)) hi hik

end Cascade.DutyAssignment.Services.Division
