import CascadeMemory.Histories.Equivalence.JoiningAtCut
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Restrict

/-!
# Which hidden witnesses two segments of a record must share

A segment fits under a witness with several components, such as a middle state, an assignment of names and a
calibration.  Two segments that each fit, with witnesses agreeing on the components in `K`, fit together with one
witness exactly under `Relational.MiddleExchange` at the restriction to `K`: this is the criterion for given classes of
earlier and later segments.  If the later segments can be anything, finitely many components have a least such `K`:
those of which a change, all others kept, spoils the fit of some earlier segment (`leftSat_restrict_iff`, with
`middleExchange_forall_iff`).  For a given class of later segments there may be no least `K`
(`middleExchange_copies_iff`: of two components that are always equal, either may be dropped, not both).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Relational

theorem leftSat_restrict_iff {α ι : Type} {V : ι → Type} [Finite ι] {R : α → (∀ i, V i) → Prop} {K : Set ι} :
    LeftSat R K.domRestrict ↔
      ∀ i, (∃ a w w', R a w ∧ (∀ j ≠ i, w' j = w j) ∧ ¬ R a w') → i ∈ K := by
  classical
  constructor
  · rintro H i ⟨a, w, w', hw, he, hn⟩
    by_contra hi
    exact hn (H a w w' hw (funext fun j => (he j fun e => hi (e ▸ j.2)).symm))
  · intro H a m m' hm he
    have := Fintype.ofFinite ι
    have key : ∀ s : Finset ι, R a fun i => if i ∈ s then m' i else m i := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using hm
      | insert i s _ ih =>
        by_contra hn
        have hi := H i ⟨a, _, _, ih, fun j hj => by simp [hj], hn⟩
        refine hn (by convert ih using 2 with j; by_cases hj : j = i <;> simp_all [funext_iff])
    simpa using key Finset.univ

theorem middleExchange_copies_iff (K : Set Bool) :
    MiddleExchange (fun (a : Bool) (w : Bool → Bool) => ∀ i, w i = a) K.domRestrict (fun w c => ∀ i, w i = c) ↔
      K.Nonempty := by
  constructor
  · intro H
    by_contra hK
    obtain ⟨w, h, h'⟩ := H true false ⟨_, ⟨fun _ => true, fun _ => rfl, rfl⟩, fun _ => false,
      funext fun i => (hK ⟨i, i.2⟩).elim, fun _ => rfl⟩
    exact absurd ((h true).symm.trans (h' true)) (by decide)
  · rintro ⟨i, hi⟩ a c ⟨_, ⟨m, hm, rfl⟩, m', he, hc⟩
    have : m' i = m i := congrFun he ⟨i, hi⟩
    exact ⟨m, hm, fun j => by rw [hm j, ← hm i, ← this, hc i]⟩

end Cascade.Histories.Equivalence
