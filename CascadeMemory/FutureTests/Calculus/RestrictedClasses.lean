import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Universal questions on restricted classes of families

`all_iff_covered` decides "every member lies in `U`" from the hit tests when all families may arise.

* Among the subfamilies of `B`, "some `U a` contains the family", with `a` chosen before the member, is a function of
  the hit tests exactly when for every `a` some `b` works: every point of `B` outside `U b` lies in a test that
  `B ∩ U a` misses (`exists_subset_iff`).
* When the families that may arise are the subfamilies of the sets `L i` (every class closed under subfamilies has this
  form), exclusion is iterated.  A point is excluded by a test all of whose points on the other side are already
  excluded, and "every member lies in `U`" is a function of the tests exactly when every point of an `L i` outside `U`
  is excluded from `L i` against every `L j ∩ U` (`subset_iff_excluded`).  In a class that is not closed under
  subfamilies the tests can decide it though a point is not excluded (`decided_without_exclusion`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

variable {X : Type*} {ι : Sort*}

theorem exists_subset_iff (S : Set (Set X)) (B : Set X) (U : ι → Set X) :
    (∀ D E, D ⊆ B → E ⊆ B → Same S D E → ((∃ a, D ⊆ U a) ↔ ∃ a, E ⊆ U a)) ↔
      ∀ a, ∃ b, ∀ x ∈ B, x ∉ U b → ∃ T ∈ S, x ∈ T ∧ ∀ y ∈ B, y ∈ U a → y ∉ T := by
  constructor
  · intro h a
    have same : Same S (B ∩ U a) (B ∩ hull S (B ∩ U a)) := fun T hT =>
      ⟨fun ⟨x, hx, hxT⟩ => ⟨x, ⟨hx.1, fun _ _ hxV => ⟨x, hx, hxV⟩⟩, hxT⟩, fun ⟨_, hx, hxT⟩ => hx.2 T hT hxT⟩
    obtain ⟨b, hb⟩ := (h _ _ Set.inter_subset_left Set.inter_subset_left same).1 ⟨a, Set.inter_subset_right⟩
    refine ⟨b, fun x hx hxb => ?_⟩
    by_contra hn
    push Not at hn
    exact hxb (hb ⟨hx, fun T hT hxT => let ⟨y, hy, hya, hyT⟩ := hn T hT hxT; ⟨y, ⟨hy, hya⟩, hyT⟩⟩)
  · intro h
    have key : ∀ D E, D ⊆ B → E ⊆ B → Same S D E → (∃ a, D ⊆ U a) → ∃ a, E ⊆ U a := by
      rintro D E hD hE hs ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h a
      refine ⟨b, fun x hx => by_contra fun hxb => ?_⟩
      obtain ⟨T, hT, hxT, hn⟩ := hb x (hE hx) hxb
      obtain ⟨y, hy, hyT⟩ := (hs T hT).2 ⟨x, hx, hxT⟩
      exact hn y (hD hy) (ha hy) hyT
    exact fun D E hD hE hs => ⟨key D E hD hE hs, key E D hE hD fun T hT => (hs T hT).symm⟩

/-- `Excluded S A B x`: some test contains `x` and only points of `B` that are themselves excluded from `B` against `A`.
Over `A`, such an `x` lies in no subfamily with the tests of a subfamily of `B` (`excluded_iff`). -/
inductive Excluded (S : Set (Set X)) : Set X → Set X → X → Prop
  | mk {A B : Set X} {x : X} (T : Set X) (hT : T ∈ S) (hx : x ∈ T) (h : ∀ y ∈ B, y ∈ T → Excluded S B A y) :
      Excluded S A B x

theorem excluded_iff {S : Set (Set X)} {A B : Set X} {x : X} (hx : x ∈ A) :
    Excluded S A B x ↔ ∀ D ⊆ A, ∀ E ⊆ B, Same S D E → x ∉ D := by
  constructor
  · intro h
    clear hx
    induction h with
    | mk T hT hxT _ ih =>
      intro D hD E hE hs hxD
      obtain ⟨y, hy, hyT⟩ := (hs T hT).1 ⟨_, hxD, hxT⟩
      exact ih y (hE hy) hyT E hE D hD (fun T hT => (hs T hT).symm) hy
  · intro h
    by_contra hn
    have half : ∀ A B : Set X, ∀ T ∈ S, Hit {y ∈ A | ¬ Excluded S A B y} T → Hit {y ∈ B | ¬ Excluded S B A y} T := by
      rintro A B T hT ⟨y, ⟨_, hy⟩, hyT⟩
      by_contra hm
      exact hy ⟨T, hT, hyT, fun z hz hzT => by_contra fun hzn => hm ⟨z, ⟨hz, hzn⟩, hzT⟩⟩
    exact h _ (Set.sep_subset _ _) _ (Set.sep_subset _ _) (fun T hT => ⟨half A B T hT, half B A T hT⟩) ⟨hx, hn⟩

theorem subset_iff_excluded (S : Set (Set X)) (L : ι → Set X) (U : Set X) :
    (∀ i j, ∀ D ⊆ L i, ∀ E ⊆ L j, Same S D E → (D ⊆ U ↔ E ⊆ U)) ↔
      ∀ i j, ∀ x ∈ L i, x ∉ U → Excluded S (L i) (L j ∩ U) x := by
  constructor
  · exact fun h i j x hx hxU => (excluded_iff hx).2 fun D hD E hE hs hxD =>
      hxU ((h i j D hD E (hE.trans Set.inter_subset_left) hs).2 (hE.trans Set.inter_subset_right) hxD)
  · intro h
    have key : ∀ i j, ∀ D ⊆ L i, ∀ E ⊆ L j, Same S D E → E ⊆ U → D ⊆ U := fun i j D hD E hE hs hU x hx =>
      by_contra fun hxU => (excluded_iff (hD hx)).1 (h i j x (hD hx) hxU) D hD E (Set.subset_inter hE hU) hs hx
    exact fun i j D hD E hE hs => ⟨key j i E hE D hD fun T hT => (hs T hT).symm, key i j D hD E hE hs⟩

theorem decided_without_exclusion :
    (∀ D ∈ ({Set.univ} : Set (Set Bool)), ∀ E ∈ ({Set.univ} : Set (Set Bool)), Same ∅ D E →
      (D ⊆ {true} ↔ E ⊆ {true})) ∧ ¬ Excluded (∅ : Set (Set Bool)) Set.univ (Set.univ ∩ {true}) false :=
  ⟨by rintro _ rfl _ rfl _; rfl, fun h => by cases h with | mk T hT => exact hT⟩

end Cascade.FutureTests.Calculus
