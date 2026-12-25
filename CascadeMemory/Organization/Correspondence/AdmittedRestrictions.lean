import CascadeMemory.Organization.Correspondence.Wholes
import Mathlib.Logic.Relation

/-!
# Stability tested on the admitted restrictions only

`Wholes.resolves_iff_restrict` tests a readout on every restriction of a family, where two alternatives can always be
selected.  Here only the restrictions in `D` are available, and `E a b` says that the subjects at `a` and `b` count as
the same.  For one total subject `s` this is `s a = s b`.  When the carrier varies with the alternative, it is that a
supplied identification relates `s a` and `s b`; when `s` is partial, that both are designated and equal, so that
undesignated alternatives are not constrained, or equality in `Option`, which counts them as one more subject.

A readout passes the test on `D` exactly when it is constant along chains of admitted links
(`constant_on_restrictions_iff`).  If readouts can take two values, passing gives stability over `Γ`, for every readout,
exactly when alternatives of `Γ` with the same subject are joined by such chains (`restrictions_suffice_iff`,
and `resolves_of_restrictions_iff` for one total subject).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.Wholes
open Relation
open Cascade.Observation (Resolves)

variable {Ω X Y : Type} {D : Set (Set Ω)} {E : Ω → Ω → Prop} {Γ : Set Ω}

/-- An admitted restriction contains both alternatives, and all its alternatives have the same subject. -/
def Linked (D : Set (Set Ω)) (E : Ω → Ω → Prop) (a b : Ω) : Prop :=
  ∃ Δ ∈ D, (∀ c ∈ Δ, ∀ d ∈ Δ, E c d) ∧ a ∈ Δ ∧ b ∈ Δ

theorem constant_on_restrictions_iff {g : Ω → Y} :
    (∀ Δ ∈ D, (∀ a ∈ Δ, ∀ b ∈ Δ, E a b) → ∀ a ∈ Δ, ∀ b ∈ Δ, g a = g b) ↔
      ∀ a b, EqvGen (Linked D E) a b → g a = g b := by
  refine ⟨fun h a b hab => ?_, fun h Δ hΔ hE a ha b hb => h a b (.rel _ _ ⟨Δ, hΔ, hE, ha, hb⟩)⟩
  induction hab with
  | rel a b h' => obtain ⟨Δ, hΔ, hE, ha, hb⟩ := h'; exact h Δ hΔ hE a ha b hb
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem restrictions_suffice_iff [Nontrivial Y] :
    (∀ g : Ω → Y, (∀ Δ ∈ D, (∀ a ∈ Δ, ∀ b ∈ Δ, E a b) → ∀ a ∈ Δ, ∀ b ∈ Δ, g a = g b) →
        ∀ a ∈ Γ, ∀ b ∈ Γ, E a b → g a = g b) ↔
      ∀ a ∈ Γ, ∀ b ∈ Γ, E a b → EqvGen (Linked D E) a b := by
  classical
  simp only [constant_on_restrictions_iff]
  refine ⟨fun h a ha b hb hab => ?_, fun h g hg a ha b hb hab => hg a b (h a ha b hb hab)⟩
  obtain ⟨y, z, hyz⟩ := exists_pair_ne Y
  by_contra hn
  have := h (fun c => if EqvGen (Linked D E) a c then y else z)
    (fun c d hcd => by simp only [show EqvGen (Linked D E) a c ↔ EqvGen (Linked D E) a d from
      ⟨fun h => h.trans _ _ _ hcd, fun h => h.trans _ _ _ hcd.symm⟩]) a ha b hb hab
  simp [hn, EqvGen.refl a, hyz] at this

theorem resolves_of_restrictions_iff [Nontrivial Y] {s : Ω → X} :
    (∀ g : Ω → Y, (∀ Δ ∈ D, ∀ x, Answer.Field.Determined Δ s x → ∃ y, Answer.Field.Determined Δ g y) →
        Resolves Γ s g) ↔
      ∀ a ∈ Γ, ∀ b ∈ Γ, s a = s b → EqvGen (Linked D fun a b => s a = s b) a b := by
  rw [← restrictions_suffice_iff (Y := Y)]
  refine forall_congr' fun g => imp_congr (forall₂_congr fun Δ _ => ?_) Iff.rfl
  constructor
  · intro h hs a ha b hb
    obtain ⟨y, -, hy⟩ := h (s a) ⟨⟨a, ha⟩, fun c hc => hs c hc a ha⟩
    exact (hy a ha).trans (hy b hb).symm
  · rintro h x ⟨⟨a, ha⟩, hx⟩
    exact ⟨g a, ⟨a, ha⟩, fun b hb => h (fun c hc d hd => (hx c hc).trans (hx d hd).symm) b hb a ha⟩

end Cascade.Organization.Correspondence.Wholes
