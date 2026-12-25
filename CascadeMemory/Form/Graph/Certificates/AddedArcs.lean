import CascadeMemory.Form.Graph.Certificates.TranslatedObservation

/-!
# Arcs that change no bounded reachability

If `E'` contains `E`, the two graphs have the same routes of length at most `n` between all vertices and for all `n` iff
each arc of `E'` is a loop or an arc of `E` (`reachLe_iff_of_le`).  Any set of arcs may be added at once.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

variable {V : Type*} {E E' : V → V → Prop}

theorem reachLe_of_nreach (h : ∀ a b, E' a b → a = b ∨ E a b) : ∀ (n : ℕ) (x y : V), NReach E' n x y → ReachLe E x y n
  | 0, x, y, r => ⟨0, le_rfl, r⟩
  | n + 1, x, y, r => by
    obtain ⟨z, hz, hzq⟩ := r
    obtain ⟨m, hm, hr⟩ := reachLe_of_nreach h n z y hzq
    rcases h _ _ hz with rfl | e
    · exact ⟨m, hm.trans n.le_succ, hr⟩
    · exact ⟨m + 1, by omega, z, e, hr⟩

theorem reachLe_iff_of_le (hE : ∀ a b, E a b → E' a b) :
    (∀ (x y : V) (n : ℕ), ReachLe E' x y n ↔ ReachLe E x y n) ↔ ∀ a b, E' a b → a = b ∨ E a b := by
  constructor
  · intro h a b e
    obtain ⟨m, hm, hr⟩ := (h a b 1).1 ⟨1, le_rfl, b, e, rfl⟩
    interval_cases m
    · exact .inl hr
    · obtain ⟨z, hz, rfl⟩ := hr; exact .inr hz
  · intro h x y n
    constructor
    · rintro ⟨m, hm, r⟩
      obtain ⟨k, hk, r⟩ := reachLe_of_nreach h m x y r
      exact ⟨k, hk.trans hm, r⟩
    · rintro ⟨m, hm, r⟩; exact ⟨m, hm, r.mono hE⟩

end Cascade.Form.Graph.Certificates.TranslatedObservation
