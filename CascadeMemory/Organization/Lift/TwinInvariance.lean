import Organization.Lift
import CascadeMemory.Organization.Lift.Visibility

open Cascade.Organization.Lift.Visibility (fold inc2 inc3)

/-!
# Lifts under maps of participants

The every-pair and coverage lifts are invariant under any surjective map of participants along which membership of the
wholes and the relation are both pulled back exactly (`all_pullback_iff`, `cov_pullback_iff`).  For coverage and the
some-pair lift it is enough that the surjection preserves the relation and lifts each related target
(`cov_ex_iff_of_lifts`).

A surjection with exact pullbacks adds strict twins: a twin is in the same wholes as its original, and the relation of
a twin to itself and to its original is copied too. For a lax twin, whose relations to the old participants are copied
and whose relation to itself is not, coverage survives and the every-pair lift can fail, as in a whole compared with
itself (`lax_twin`).
The map `Visibility.fold` pulls membership and a relation back exactly and is not surjective (`twin_strict`).
-/

namespace Cascade.Organization.Lift.TwinInvariance
open _root_.Organization.Lift

variable {P P' W : Type}

theorem all_pullback_iff (g : P' → P) (hg : Function.Surjective g) (R : P → P → Prop)
    (U V : Set P) :
    All (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' V) ↔ All R U V := by
  constructor
  · intro h a ha b hb
    obtain ⟨a', rfl⟩ := hg a; obtain ⟨b', rfl⟩ := hg b
    exact h a' ha b' hb
  · intro h a ha b hb; exact h _ ha _ hb

theorem cov_ex_iff_of_lifts {g : P' → P} (hg : Function.Surjective g) {R : P → P → Prop} {R' : P' → P' → Prop}
    (hR : ∀ x y, R' x y → R (g x) (g y)) (hback : ∀ x b, R (g x) b → ∃ y, g y = b ∧ R' x y) (U V : Set P) :
    (Cov R' (g ⁻¹' U) (g ⁻¹' V) ↔ Cov R U V) ∧ (Ex R' (g ⁻¹' U) (g ⁻¹' V) ↔ Ex R U V) := by
  refine ⟨⟨fun h a ha => ?_, fun h x hx => ?_⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨g x, hx, g y, hy, hR x y h⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hg a
    obtain ⟨y, hy, h⟩ := h x ha
    exact ⟨g y, hy, hR x y h⟩
  · obtain ⟨b, hb, h⟩ := h _ hx
    obtain ⟨y, rfl, h'⟩ := hback x b h
    exact ⟨y, hb, h'⟩
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨x, rfl⟩ := hg a
    obtain ⟨y, rfl, h'⟩ := hback x b h
    exact ⟨x, ha, y, hb, h'⟩

theorem cov_pullback_iff (g : P' → P) (hg : Function.Surjective g) (R : P → P → Prop)
    (U V : Set P) :
    Cov (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' V) ↔ Cov R U V :=
  (cov_ex_iff_of_lifts hg (fun _ _ => id) (fun _ b h => let ⟨y, e⟩ := hg b; ⟨y, e, e ▸ h⟩) U V).1

theorem lax_twin :
    All (fun (_ _ : Unit) => True) Set.univ Set.univ ∧
    (let R' : Bool → Bool → Prop := fun x y => ¬ (x = true ∧ y = true)
     -- copies of the old facts
     (R' true false ↔ True) ∧ (R' false true ↔ True) ∧ R' false false ∧
     ¬ All R' Set.univ Set.univ ∧ Cov R' Set.univ Set.univ) := by
  refine ⟨fun _ _ _ _ => trivial, by simp, by simp, by simp, ?_, ?_⟩
  · intro h; exact h true trivial true trivial ⟨rfl, rfl⟩
  · intro a _; exact ⟨false, trivial, by simp⟩

theorem twin_strict :
    (∀ p w, inc3 p w ↔ inc2 (fold p) w) ∧
    (∀ p q, ((p = 0 ∨ p = 1) ∧ q = 2) ↔ (fold p = 0 ∧ fold q = 2)) ∧
    ¬ Function.Surjective fold := by
  refine ⟨by unfold inc3 inc2 fold; decide, by unfold fold; decide, ?_⟩
  intro h; obtain ⟨p, hp⟩ := h 1; revert p hp; unfold fold; decide

end Cascade.Organization.Lift.TwinInvariance
