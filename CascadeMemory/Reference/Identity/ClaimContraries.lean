import CascadeMemory.Reference.Identity.SameCandidate

/-!
# Contraries of identity claims, and what a renaming of handles keeps

Every claim about handles has a contrary among the claims: the other value, or `apart` for `same` (`satD_contrary`).

Rename the handles by `ρ` and keep only the renamed claims.  They settle every claim, in all cases, iff `ρ` is
surjective (`rename_settles_iff`): a handle outside its range may or may not share its subject with another handle, and
no renamed claim says which.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

variable {H K : Type} (sub : K → Bool)

/-- The claim that holds in exactly the cases where the given one fails. -/
def Claim.contrary : Claim H K → Claim H K
  | .attr h k b => .attr h k (!b)
  | .same h h' => .apart h h'
  | .apart h h' => .same h h'

theorem satD_contrary (c : Case H K) (κ : Claim H K) : satD sub c κ.contrary ↔ ¬ satD sub c κ := by
  cases κ <;> simp [satD, Claim.contrary, Bool.eq_not]

theorem rename_settles_iff (ρ : H → H) :
    (∀ c d : Case H K, (∀ κ : Claim H K, satD sub c (κ.rename ρ) ↔ satD sub d (κ.rename ρ)) →
      ∀ κ : Claim H K, satD sub c κ ↔ satD sub d κ) ↔ Function.Surjective ρ := by
  classical
  constructor
  · intro h h₀
    by_contra hn
    have hn : ∀ x, ρ x ≠ h₀ := fun x e => hn ⟨x, e⟩
    let c : Case H K := ⟨fun _ => 0, fun _ _ => true, fun _ _ => true⟩
    let d : Case H K := ⟨fun x => if x = h₀ then 1 else 0, fun _ _ => true, fun _ _ => true⟩
    have := h c d (fun κ => by cases κ <;> simp [satD, Claim.rename, Case.at, c, d, hn]) (.same (ρ h₀) h₀)
    simp [satD, c, d, hn] at this
  · intro hρ c d h κ
    obtain ⟨g, hg⟩ := hρ.hasRightInverse
    have := h (κ.rename g)
    cases κ <;> simpa [Claim.rename, hg _] using this

end Cascade.Reference.Identity
