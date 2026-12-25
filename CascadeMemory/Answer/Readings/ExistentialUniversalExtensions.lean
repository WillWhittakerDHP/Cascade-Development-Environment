import Cascade.Answer.Readings
import Form.JointPotential

/-!
# Possible, forced and determined as existential and universal extensions

For `e : O → E` and `P : O → Prop`, `extE x := ∃ o, e o = x ∧ P o` and `extA x := ∀ o, e o = x → P o`.  The
following notions about readings and fields are these two extensions along a view map.

* Meanings: the view map is the projection of the **contract graph** `{(x, σ) // within x σ}` to the
  member; unrealized values are members with an empty contract; `Possible a` and `Forced a` are the
  stratum-existential of `extE` and `extA` of `P_a (x, σ) := cons x σ ∧ ans x σ = a`
  (`possible_iff_extE`, `forced_iff_extA`).
* Unrealized fibres: `extA` is true there (`of_unrealized`, in `ExtensionBounds`), so an empty contract at one stratum
  member makes every answer forced and invariance vacuous (`Examples.ForcedAndRelativeFields.vacuous`).
* Sections and factorizations: a relative reading, a section of the view map, is implied by `extA` and implies `extE`
  (`section_between`).  A predicate on `E` that extends `P` lies the other way, implied by `extE` and implying `extA`
  (`extends_iff_between`, in `ExtensionBounds`).
* `Pointwise` is fibre constancy and gives `extE → extA` on the stratum (`pointwise_extE_extA`), so an answer possible
  at a member is forced at that very member.
* Admissibility: the joint potential-admission stratum is `extE` of `AdmUnder` along the map that forgets the reading
  (`potential_iff_extE`).
* Absence and determination: `Field.Determined` is `extA` **plus realization** (`determined_iff`),
  and differs from bare `extA` exactly on the unrealized (empty) fibre: over the empty family `extA` holds and nothing
  is determined (`determined_ne_extA`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.ExistentialUniversalExtensions

def extE {O E : Type} (e : O → E) (P : O → Prop) (x : E) : Prop := ∃ o, e o = x ∧ P o
def extA {O E : Type} (e : O → E) (P : O → Prop) (x : E) : Prop := ∀ o, e o = x → P o

section Readings
open Cascade.Answer.Readings
variable {X Sig A : Type}

/-- The contract graph of a reading space. -/
def Gr (S : Space X Sig A) := {p : X × Sig // S.within p.1 p.2}
/-- Its view map: forget the reading. -/
def eG (S : Space X Sig A) : Gr S → X := fun p => p.1.1
/-- Under this reading the constraints hold and the answer is `a`. -/
def Pa (S : Space X Sig A) (a : A) : Gr S → Prop := fun p => S.cons p.1.1 p.1.2 ∧ S.ans p.1.1 p.1.2 = a

theorem extE_iff (S : Space X Sig A) (a : A) (x : X) :
    extE (eG S) (Pa S a) x ↔ ∃ σ, S.within x σ ∧ S.cons x σ ∧ S.ans x σ = a := by
  constructor
  · rintro ⟨⟨⟨y, σ⟩, hw⟩, rfl, hc, he⟩
    exact ⟨σ, hw, hc, he⟩
  · rintro ⟨σ, hw, hc, he⟩
    exact ⟨⟨(x, σ), hw⟩, rfl, hc, he⟩

theorem extA_iff (S : Space X Sig A) (a : A) (x : X) :
    extA (eG S) (Pa S a) x ↔ ∀ σ, S.within x σ → S.cons x σ ∧ S.ans x σ = a := by
  constructor
  · intro h σ hw
    exact h ⟨(x, σ), hw⟩ rfl
  · rintro h ⟨⟨y, σ⟩, hw⟩ rfl
    exact h σ hw

theorem possible_iff_extE (S : Space X Sig A) (a : A) :
    S.Possible a ↔ ∃ x, S.base x ∧ extE (eG S) (Pa S a) x := by
  simp only [extE_iff]
  rfl

theorem forced_iff_extA (S : Space X Sig A) (a : A) :
    S.Forced a ↔ ∃ x, S.base x ∧ extA (eG S) (Pa S a) x := by
  simp only [extA_iff]
  rfl

theorem section_between (S : Space X Sig A) {M : X → Sig} (hM : S.Relative M) {x : X}
    (hb : S.base x) (a : A) :
    (extA (eG S) (Pa S a) x → S.cons x (M x) ∧ S.ans x (M x) = a) ∧
      (S.cons x (M x) ∧ S.ans x (M x) = a → extE (eG S) (Pa S a) x) := by
  refine ⟨fun h => (extA_iff S a x).1 h (M x) (hM x hb), fun h => (extE_iff S a x).2 ⟨M x, hM x hb, h⟩⟩

theorem pointwise_extE_extA {S : Space X Sig A} (hp : S.Pointwise) {x : X} (hb : S.base x)
    (a : A) : extE (eG S) (Pa S a) x → extA (eG S) (Pa S a) x := by
  rw [extE_iff, extA_iff]
  rintro ⟨σ, hw, hc, he⟩ σ' hw'
  obtain ⟨h1, h2⟩ := hp x hb σ σ' hw hw'
  exact ⟨h1.mp hc, (h2 hc).symm.trans he⟩

end Readings

/-! ## Admissibility -/

section Admission
open Form.Joint

theorem potential_iff_extE (J : JInput) (s : JSit) :
    J.Potential s ↔ extE (Prod.fst : JSit × (String → List Nat → Prop) → JSit)
      (fun p => J.AdmUnder p.1 p.2) s := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨(s, σ), rfl, h⟩
  · rintro ⟨⟨t, σ⟩, rfl, h⟩
    exact ⟨σ, h⟩

end Admission

/-! ## Absence and determination -/

section Determination
open Cascade.Answer
variable {M A : Type}

theorem determined_iff (Γ : Set M) (q : M → A) (a : A) :
    Field.Determined Γ q a ↔
      (∃ o : Γ, (fun _ => ()) o = ()) ∧ extA (fun _ : Γ => ()) (fun o => q o.1 = a) () := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    exact ⟨⟨⟨m, hm⟩, rfl⟩, fun o _ => h o.1 o.2⟩
  · rintro ⟨⟨⟨m, hm⟩, -⟩, h⟩
    exact ⟨⟨m, hm⟩, fun m hm => h ⟨m, hm⟩ rfl⟩

theorem determined_ne_extA :
    extA (fun _ : (∅ : Set Unit) => ()) (fun o => (fun _ : Unit => ()) o.1 = ()) () ∧
      ¬ Field.Determined (∅ : Set Unit) (fun _ => ()) () := by
  refine ⟨fun o _ => rfl, ?_⟩
  rintro ⟨⟨m, hm⟩, -⟩
  exact hm

end Determination
end Cascade.Answer.Readings.ExistentialUniversalExtensions
