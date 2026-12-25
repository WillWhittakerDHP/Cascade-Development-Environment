import CascadeMemory.Reference.Presentations.Counterexamples
import CascadeMemory.Language.Identifications.DistributiveEncoding

/-!
# Pair flags on three handles are the equivalence relations

The Boolean flags satisfying `isEqv` correspond to the equivalence relations on `Fin 3`, with `meetF` as `⊓` and
`joinF` as `⊔`.  So `no_distributive_encoding` in `DistributiveEncoding`, which concerns `Setoid α`,
applies to flags when `α = Fin 3`.
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.Counterexamples
open Kinds.DegreesOfFreedom

/-- An identification given by flags, as an equivalence relation, and back. -/
noncomputable def flagsEquiv : {R : Flags // isEqv R} ≃ Setoid (Fin 3) where
  toFun R := ⟨fun i j => R.1 i j = true, R.2.1, fun {i j} h => (R.2.2.1 j i).trans h, fun {i j k} => R.2.2.2 i j k⟩
  invFun r := open Classical in ⟨fun i j => decide (r i j), fun i => by simp,
    fun i j => by simpa using ⟨r.symm', r.symm'⟩, fun i j k => by simpa using r.trans'⟩
  left_inv R := Subtype.ext <| funext fun i => funext fun j => Bool.decide_eq_true
  right_inv r := Setoid.ext fun _ _ => @decide_eq_true_iff _ (Classical.propDecidable _)

theorem flagsEquiv_meetF (R S : {R : Flags // isEqv R}) :
    ∃ h : isEqv (meetF R.1 S.1), flagsEquiv ⟨_, h⟩ = flagsEquiv R ⊓ flagsEquiv S := by
  obtain ⟨⟨R, r1, r2, r3⟩, ⟨S, s1, s2, s3⟩⟩ := R, S
  refine ⟨⟨fun i => by simp [meetF, r1, s1], fun i j => by simp only [meetF, r2 i, s2 i], fun i j k => ?_⟩,
    Setoid.ext fun i j => Bool.and_eq_true_iff⟩
  simp only [meetF, Bool.and_eq_true]
  exact fun h h' => ⟨r3 _ _ _ h.1 h'.1, s3 _ _ _ h.2 h'.2⟩

set_option maxRecDepth 100000 in
theorem flagsEquiv_joinF (R S : {R : Flags // isEqv R}) :
    ∃ h : isEqv (joinF R.1 S.1), flagsEquiv ⟨_, h⟩ = flagsEquiv R ⊔ flagsEquiv S := by
  have step : ∀ u : Flags, (∀ i, u i i = true) → (∀ i j, u i j = u j i) → isEqv fun i j =>
      u i j || (u i 0 && u 0 j) || (u i 1 && u 1 j) || (u i 2 && u 2 j) := by decide
  have h : isEqv (joinF R.1 S.1) := step (unionF R.1 S.1) (fun i => by simp [unionF, R.2.1])
    fun i j => by simp only [unionF, R.2.2.1 i, S.2.2.1 i]
  refine ⟨h, le_antisymm (fun i j hij => ?_) (sup_le (fun i j hij => ?_) fun i j hij => ?_)⟩
  · have hu : ∀ {i j}, unionF R.1 S.1 i j = true → (flagsEquiv R ⊔ flagsEquiv S) i j := fun {i j} hu =>
      (Bool.or_eq_true_iff.1 hu).elim (fun h => (le_sup_left : flagsEquiv R ≤ _) h)
        fun h => (le_sup_right : flagsEquiv S ≤ _) h
    have hij : joinF R.1 S.1 i j = true := hij
    simp only [joinF, Bool.or_eq_true, Bool.and_eq_true] at hij
    obtain ((h | h) | h) | h := hij
    · exact hu h
    all_goals exact Setoid.trans' _ (hu h.1) (hu h.2)
  · have hij : R.1 i j = true := hij
    show joinF R.1 S.1 i j = true
    simp [joinF, unionF, hij]
  · have hij : S.1 i j = true := hij
    show joinF R.1 S.1 i j = true
    simp [joinF, unionF, hij]

end Cascade.Reference.Presentations.Counterexamples
