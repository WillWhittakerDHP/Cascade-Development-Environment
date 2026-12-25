import Cascade.Answer.Field

/-!
# When listing more bearers leaves a "none" answer alone

"`x` has no successor" is read on the listed bearers, over a family of situations that stays fixed while the listing
grows.

* `no_successor_iff`: if the larger listing extends the smaller one along `e`, and in a situation every successor of
  `e x` in the larger listing is the image of a listed bearer (no unlisted successor), then the sentence has the same
  truth value in both listings there.  If this holds in every situation of the family, the answer field is the same
  (`field_eq`).
* Without the premise the answer can go from determined to underdetermined (`exists_extension_loses`, in
  `Listed/Expansion/ClosurePremise.lean`).
* `closed_necessary`: where the smaller listing shows no successor and the two readings agree, there is no unlisted
  successor.
-/

namespace Cascade.Listed.Expansion
open Cascade.Answer

variable {S B B' : Type}

/-- The larger listing agrees with the smaller on listed bearers. -/
def Extends (r : S → B → B → Prop) (r' : S → B' → B' → Prop) (e : B → B') : Prop :=
  ∀ s x y, r' s (e x) (e y) ↔ r s x y

/-- In situation `s`, every successor of `e x` in the larger listing is a listed bearer. -/
def NoUnlisted (r' : S → B' → B' → Prop) (e : B → B') (x : B) (s : S) : Prop :=
  ∀ y', r' s (e x) y' → ∃ y, e y = y'

theorem no_successor_iff {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} (he : Extends r r' e)
    {x : B} {s : S} (hc : NoUnlisted r' e x s) : (∀ y', ¬ r' s (e x) y') ↔ ∀ y, ¬ r s x y := by
  constructor
  · exact fun h y hy => h (e y) ((he s x y).2 hy)
  · intro h y' hy'
    obtain ⟨y, rfl⟩ := hc y' hy'
    exact h y ((he s x y).1 hy')

theorem field_eq {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} (he : Extends r r' e) {x : B}
    {Γ : Set S} (hc : ∀ s ∈ Γ, NoUnlisted r' e x s) :
    Field Γ (fun s => ∀ y', ¬ r' s (e x) y') = Field Γ (fun s => ∀ y, ¬ r s x y) :=
  Field.congr fun s hs => propext (no_successor_iff he (hc s hs))

theorem closed_necessary {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} {x : B} {s : S}
    (hsmall : ∀ y, ¬ r s x y) (hagree : (∀ y', ¬ r' s (e x) y') ↔ ∀ y, ¬ r s x y) : NoUnlisted r' e x s :=
  fun y' hy' => absurd hy' (hagree.2 hsmall y')

end Cascade.Listed.Expansion
