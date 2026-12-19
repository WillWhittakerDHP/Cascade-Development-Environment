import Cascade.Language.LeafClaims
/-! Trial: `Claim.possYes_iff_top` as an instance of the general extremal-decision principle
`Cascade.Language.extremal_exists_iff` (inward). Statement restated exactly. -/
open Cascade.Language Cascade.Language.Completions Form Form.LeafClaim

namespace ReuseBlind

theorem possYes_iff_top_via_extremal (P : Form.Pres) (h1 : P.presOK = true) (h2 : P.knownOK = true)
    {φ : Claim} (hφ : φ.PosEx) :
    (∃ G, P.Completes G ∧ Claim.holds P G Env.empty φ) ↔
      sat (compInterp P P.top) Assign.empty (Claim.translate φ) := by
  have htop := P.top_completes h1 h2
  rw [← extremal_exists_iff (Γ := {I | ∃ G, P.Completes G ∧ I = compInterp P G})
    ⟨fun _ ⟨_, hG, e⟩ => e ▸ ⟨toTopHom hG⟩, ⟨_, ⟨_, htop, rfl⟩, ⟨Hom.id _⟩⟩⟩
    (Claim.translate_posEx hφ)]
  constructor
  · rintro ⟨G, hG, h⟩; exact ⟨_, ⟨G, hG, rfl⟩, (Claim.translate_correct hG φ Assign.empty).2 h⟩
  · rintro ⟨_, ⟨G, hG, rfl⟩, h⟩; exact ⟨G, hG, (Claim.translate_correct hG φ Assign.empty).1 h⟩

#print axioms possYes_iff_top_via_extremal

end ReuseBlind
