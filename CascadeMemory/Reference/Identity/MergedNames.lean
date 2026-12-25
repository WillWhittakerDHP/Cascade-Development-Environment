import Mathlib.Data.Option.Basic

/-!
# Attributions along a change of names

`e` takes the names of one list of candidates to those of another, and `r` is a referent, or none.  Every exclusion
`r ≠ some c` survives exactly when `e` merges no names (`exclusions_survive_iff`).  If `e` keeps the bearer each name
lists, it merges only names of one bearer, and what is said of bearers is unchanged (`bearer_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.MergedNames

variable {C C' B : Type*}

theorem exclusions_survive_iff (e : C → C') :
    (∀ (r : Option C) (c : C), r ≠ some c → r.map e ≠ some (e c)) ↔ Function.Injective e :=
  ⟨fun h a b hab => by_contra fun hne => h (some a) b (by simpa using hne) (by simp [hab]),
    fun he _ _ => (Option.map_injective he).ne⟩

theorem bearer_iff {e : C → C'} {reg : C → B} {reg' : C' → B} (h : ∀ c, reg' (e c) = reg c) :
    (∀ c d, e c = e d → reg c = reg d) ∧ ∀ (r : Option C) b, (r.map e).map reg' = some b ↔ r.map reg = some b :=
  ⟨fun c d hcd => by rw [← h, hcd, h], fun r b => by simp [Function.comp_def, h]⟩

end Cascade.Reference.Identity.MergedNames
