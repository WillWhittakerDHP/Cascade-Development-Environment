import Cascade.Support

/-!
# Infinite premise catalogues with finitely many representative counterexamples

If finitely many forbidden situations represent all of them (`CoversBad`), an excluding set contains a support with at
most one premise per representative (`small_support_of_cover`).  In the diagonal example each row has one possible
blocker, and the full catalogue is the only excluding set (`diagonal_excludes_iff`).
-/

namespace Cascade.Support.Catalogues.CounterexampleCovers

open Cascade.Support

/-- Every forbidden situation fails each premise failed by at least one
    representative of its kind, where comparison is relative to S. -/
def CoversBad {M P A : Type} (base : Set M) (prem : P → M → Prop) (q : M → A)
    (X : Set A) (S : Set P) (R : Finset M) : Prop :=
  (∀ r ∈ R, r ∈ base ∧ q r ∈ X) ∧
  ∀ m ∈ base, q m ∈ X → ∃ r ∈ R, ∀ p ∈ S, ¬ prem p r → ¬ prem p m

theorem small_support_of_cover {M P A : Type} {base : Set M} {prem : P → M → Prop}
    {q : M → A} {X : Set A} {S C : Set P} (hSC : S ⊆ C)
    (hx : Excludes base prem q X S) {R : Finset M} (hR : CoversBad base prem q X S R) :
    ∃ T : Finset P, (↑T : Set P) ⊆ S ∧ IsSupport base prem q X C ↑T ∧ T.card ≤ R.card := by
  classical
  have fail (r : ↥R) : ∃ p ∈ S, ¬ prem p r := by
    by_contra! hall
    obtain ⟨hb, hbad⟩ := hR.1 r r.property
    exact hx r ⟨hb, hall⟩ hbad
  let pick (r : ↥R) : P := (fail r).choose
  let E : Finset P := Finset.univ.image pick
  have hES : (↑E : Set P) ⊆ S := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hp
    exact (fail r).choose_spec.1
  have hE : Excludes base prem q X ↑E := by
    intro m hm hbad
    obtain ⟨r, hr, lift⟩ := hR.2 m hm.1 hbad
    let d : ↥R := ⟨r, hr⟩
    have hp : pick d ∈ E := Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
    exact (lift (pick d) ((fail d).choose_spec.1) ((fail d).choose_spec.2)) (hm.2 _ hp)
  obtain ⟨T, hTE, hs⟩ := exists_support E (hES.trans hSC) hE
  refine ⟨T, (Finset.coe_subset.mpr hTE).trans hES, hs, (Finset.card_le_card hTE).trans ?_⟩
  calc E.card ≤ (Finset.univ : Finset ↥R).card := Finset.card_image_le
       _ = R.card := by simp

theorem diagonal_excludes_iff {P : Type} (S : Set P) :
    Excludes Set.univ (fun p m : P => p ≠ m) (fun _ : P => ()) Set.univ S ↔ S = Set.univ := by
  constructor
  · intro hx
    apply Set.eq_univ_of_forall
    intro m
    by_contra hm
    exact hx m ⟨trivial, fun p hp he => hm (he ▸ hp)⟩ trivial
  · rintro rfl m hm _
    exact hm.2 m trivial rfl

end Cascade.Support.Catalogues.CounterexampleCovers
