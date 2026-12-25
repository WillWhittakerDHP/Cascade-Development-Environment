import Mathlib.Data.Set.Basic

/-!
# Several distinctions for one account along one route

`T a d r` says that account `a` admits distinction `d` along route `r`.  `Several` takes a sameness for accounts, for
routes and for distinctions.  With identity for accounts and routes, "one account admits several distinctions along the
same route" and "one route has several distinctions in the same account" are one statement.  When routes count as the
same by their endpoints alone the first can hold and the second fail (`same_endpoints_separate`).  Several distinctions
for one account along one route do not give several accounts for one distinction along one route (`pairs_independent`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer

/-- Two distinctions of `T` that are not the same by `sD`, at accounts the same by `sA` and routes the same by `sR`.
Equality for `sA` gives the reading that fixes one account, equality for `sR` the reading that fixes one route. -/
def Several {A D R : Type*} (T : A → D → R → Prop) (sA : A → A → Prop) (sR : R → R → Prop) (sD : D → D → Prop) :
    Prop :=
  ∃ a a' r r' d d', sA a a' ∧ sR r r' ∧ ¬ sD d d' ∧ T a d r ∧ T a' d' r'

theorem same_endpoints_separate : ∃ (T : Unit → Bool → Bool → Prop) (ends : Bool → Unit × Unit),
    Several T Eq (fun r r' => ends r = ends r') Eq ∧ ∀ sA sD, Std.Refl sD → ¬ Several T sA Eq sD :=
  ⟨fun _ d r => d = r, fun _ => ((), ()), ⟨(), (), true, false, true, false, by simp⟩,
    fun _ sD hD ⟨_, _, _, _, _, _, _, hr, hd, h, h'⟩ => hd ((h.trans (hr.trans h'.symm)) ▸ hD.refl _)⟩

theorem pairs_independent : ∃ T : Unit → Bool → Unit → Prop,
    Several T Eq Eq Eq ∧ ¬ Several (fun d a r => T a d r) Eq Eq Eq :=
  ⟨fun _ _ _ => True, ⟨(), (), (), (), true, false, by simp⟩, fun ⟨_, _, _, _, a, a', _, _, h, _⟩ => h rfl⟩

end Cascade.Correspondence.Transfer
