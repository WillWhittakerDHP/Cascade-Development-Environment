import Organization.Language.Incidence
import CascadeMemory.Organization.Correspondence.Wholes

/-!
# Which questions see an adjoined whole

Adjoining a whole with any contents to an incidence in which some whole is inhabited gives a homomorphically equivalent
incidence, because everything can be sent to one old participant and one old whole.  So no positive existential sentence
sees the new whole.  Questions about named old participants and wholes can see it, and a map back that fixes the old
participants need not exist (`separate_fibres`).  Adjoining the union of two old fibres changes no old incidence or
overlap; the new whole overlaps exactly the wholes that overlap one of the two, and joins their participants
(`adjoin_fibres`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.AdjoinedWholeQuestions

open Cascade.Language Wholes
open _root_.Organization.Language _root_.Organization.Incidence

theorem adjoin_homEquiv {M W : Type} {I : M → W → Prop} {a : M} {w : W} (h : I a w) (S : Set M) :
    HomEquiv (incInterp I) (incInterp (adjoin I S)) :=
  ⟨⟨(⟨id, some, fun _ _ h => h⟩ : IncHom I (adjoin I S)).toHom⟩,
   ⟨(⟨fun _ => a, fun _ => w, fun _ _ _ => h⟩ : IncHom (adjoin I S) I).toHom⟩⟩

theorem adjoin_fibres {M W : Type} (I : M → W → Prop) (u v : W) :
    let J := adjoin I (fib I u ∪ fib I v)
    (∀ m w, J m (some w) ↔ I m w) ∧ (∀ w w', ShareM J (some w) (some w') ↔ ShareM I w w') ∧
      (∀ w, ShareM J none (some w) ↔ ShareM I u w ∨ ShareM I v w) ∧ ∀ a b, I a u → I b v → ShareW J a b :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => by simp [ShareM, adjoin, fib, or_and_right, exists_or],
    fun _ _ h h' => ⟨none, .inl h, .inr h'⟩⟩

theorem separate_fibres : let I : Bool → Bool → Prop := Eq
    let J := adjoin I (fib I false ∪ fib I true)
    HomEquiv (incInterp I) (incInterp J) ∧ (¬ ∃ r, PresRetraction I (fib I false ∪ fib I true) r) ∧
      ¬ ShareW I false true ∧ ShareW J false true ∧
      ShareM J (some false) none ∧ ShareM J none (some true) ∧ ¬ ShareM J (some false) (some true) := by
  refine ⟨adjoin_homEquiv (a := true) rfl _, ?_, ?_, ⟨none, .inl rfl, .inr rfl⟩, ⟨false, rfl, .inl rfl⟩,
    ⟨true, .inr rfl, rfl⟩, ?_⟩
  · rw [presRetraction_iff]
    rintro ⟨w, h⟩
    exact Bool.false_ne_true ((h (.inl rfl) : false = w).trans (h (.inr rfl) : true = w).symm)
  · rintro ⟨w, h, h'⟩; exact Bool.false_ne_true (h.trans h'.symm)
  · rintro ⟨m, h, h'⟩; exact Bool.false_ne_true ((h : m = false).symm.trans h')

end Cascade.Organization.Correspondence.AdjoinedWholeQuestions
