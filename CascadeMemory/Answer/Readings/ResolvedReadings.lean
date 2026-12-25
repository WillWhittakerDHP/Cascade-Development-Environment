import Cascade.Answer.Readings
import Cascade.Observation

/-!
# Uniform readings are the readings an observation resolves

Invariance over the readings uniform through an observation is invariance over the relative readings which that
observation resolves on all members.  So it weakens as the observation is coarsened, in particular from `π'` to
`f ∘ π'` (`UniformInvariant.of_resolves`), and depends on the observation only through its fibres.
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.Space

open Observation

variable {X Sig A Y Y' : Type} {S : Space X Sig A} {π : X → Y} {π' : X → Y'}

theorem uniformInvariant_iff_resolves :
    S.UniformInvariant π ↔ ∀ M M', S.Relative M → S.Relative M' → Resolves Set.univ π M → Resolves Set.univ π M' →
      S.field M = S.field M' := by
  rcases isEmpty_or_nonempty Sig with _ | _
  · have := fun M : X → Sig => Function.isEmpty M
    exact iff_of_true (fun M M' _ _ _ _ => congrArg _ (Subsingleton.elim M M'))
      (fun M M' _ _ _ _ => congrArg _ (Subsingleton.elim M M'))
  · simp only [resolves_iff_factor, Set.mem_univ, true_imp_iff]; rfl

theorem UniformInvariant.of_resolves (h : S.UniformInvariant π') (hπ : Resolves Set.univ π' π) : S.UniformInvariant π :=
  uniformInvariant_iff_resolves.2 fun M M' hM hM' h₁ h₂ =>
    uniformInvariant_iff_resolves.1 h M M' hM hM' (hπ.trans h₁) (hπ.trans h₂)

end Cascade.Answer.Readings.Space
