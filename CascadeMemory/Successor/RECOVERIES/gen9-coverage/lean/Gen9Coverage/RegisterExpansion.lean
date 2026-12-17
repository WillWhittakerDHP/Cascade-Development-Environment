import Cascade.Answer.Field

/-!
# Gen9Coverage.RegisterExpansion — when listing more bearers leaves a "none" answer alone

Recovered from the Governor's dependency crosswalk for Gen 9 Book II (row "register growth") and the Gen 9
declarations `CascadeGen9.BookII.Relations.Extends`, `Examples.register_expansion_control`,
`CascadeGen9.BookI.Revision.expansion_preserves_of_closed`.  Gen 9 had two expansions and no theorem relating
them: enlarging the family of accounts (Book I), and enlarging the list of bearers while the accounts stay
fixed (Book II).  The crosswalk asked that register growth be reconciled with the Book II verdicts; the
reconciliation was closed by a remark.  Gen 9 proved only the adverse control: a "has no successor" answer goes
from settled to open when one unlisted successor is added.

The missing positive statement, for a relation read on listed bearers:

* `no_successor_iff` — if the larger listing extends the smaller one along `e`, and in every situation of the
  family every successor of `e x` in the larger listing is the image of a listed bearer (**no unlisted
  successor**), then "x has no successor" has the same truth value in both listings, situation by situation.
* `field_eq` — hence the same answer field over the family (Version N's `Field.congr`).
* `Control.reopens` — without the premise the answer can go from determined to underdetermined (the Gen 9
  control, over N's field).
* `closed_necessary` — and the premise is exactly what is needed: if the two readings agree in a situation
  where the small listing shows no successor, there is no unlisted successor there.

The premise is a closed-register premise about one bearer and one relation, not about the whole listing.
-/

namespace Gen9Coverage.RegisterExpansion
open Cascade.Answer

variable {S B B' : Type}

/-- The larger listing agrees with the smaller on listed bearers (Gen 9 `Extends`, relation part). -/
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

/-- **With no unlisted successor on the family, the "none" answer has the same field in both listings.** -/
theorem field_eq {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} (he : Extends r r' e) {x : B}
    {Γ : Set S} (hc : ∀ s ∈ Γ, NoUnlisted r' e x s) :
    Field Γ (fun s => ∀ y', ¬ r' s (e x) y') = Field Γ (fun s => ∀ y, ¬ r s x y) :=
  Field.congr fun s hs => propext (no_successor_iff he (hc s hs))

/-- The premise is necessary where the small listing shows none. -/
theorem closed_necessary {r : S → B → B → Prop} {r' : S → B' → B' → Prop} {e : B → B'} {x : B} {s : S}
    (hsmall : ∀ y, ¬ r s x y) (hagree : (∀ y', ¬ r' s (e x) y') ↔ ∀ y, ¬ r s x y) : NoUnlisted r' e x s :=
  fun y' hy' => absurd hy' (hagree.2 hsmall y')

/-! ## The adverse control -/

namespace Control

/-- One listed bearer; the larger listing adds one more.  Two situations: in situation `true` the listed bearer
has the unlisted one as successor. -/
def r : Bool → Unit → Unit → Prop := fun _ _ _ => False
def r' : Bool → Bool → Bool → Prop := fun s x y => s = true ∧ x = false ∧ y = true
def e : Unit → Bool := fun _ => false

theorem extends_ : Extends r r' e := fun s _ _ =>
  ⟨fun h => Bool.noConfusion h.2.2, fun h => h.elim⟩

/-- **Settled before, open after.** -/
theorem reopens :
    Field.Determined (Set.univ : Set Bool) (fun s => ∀ y, ¬ r s () y) True ∧
      Field.Underdetermined (Set.univ : Set Bool) (fun s => ∀ y', ¬ r' s (e ()) y') := by
  refine ⟨⟨⟨true, trivial⟩, fun s _ => eq_true fun _ h => h⟩, false, trivial, true, trivial, ?_⟩
  have h1 : (∀ y', ¬ r' false (e ()) y') = True := eq_true fun _ h => Bool.noConfusion h.1
  have h2 : (∀ y', ¬ r' true (e ()) y') = False := eq_false fun h => h true ⟨rfl, rfl, rfl⟩
  show (∀ y', ¬ r' false (e ()) y') ≠ (∀ y', ¬ r' true (e ()) y')
  rw [h1, h2]; exact fun h => h ▸ trivial

end Control

end Gen9Coverage.RegisterExpansion
