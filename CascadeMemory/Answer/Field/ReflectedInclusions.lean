import Cascade.Answer.Field

/-!
# When one question compares families

Inclusion of the fields of every question is inclusion of the families (`Field.subset_iff_forall`).  One fixed question
suffices for the families inside `U` exactly when it is injective on `U`.
-/

set_option autoImplicit false

namespace Cascade.Answer

theorem Field.reflects_subset_iff_injOn {M A : Type} (U : Set M) (q : M → A) :
    (∀ Γ ⊆ U, ∀ Γ' ⊆ U, Field Γ' q ⊆ Field Γ q → Γ' ⊆ Γ) ↔ Set.InjOn q U := by
  refine ⟨fun h m hm m' hm' e => ?_, fun h Γ hΓ Γ' hΓ' => (h.image_subset_image_iff hΓ' hΓ).1⟩
  simpa using h {m'} (by simpa) {m} (by simpa) (by simp [Field, e])

end Cascade.Answer
