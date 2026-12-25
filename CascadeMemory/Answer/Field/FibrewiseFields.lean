import Cascade.Family

/-!
# The answers at each value of a second reading

Let `r` read off each member of a family a value, for example its organization.  Two families, possibly of different
kinds, give `q` the same answers at every value of `r` iff the pairs of a value and an answer that occur in them are the
same (`forall_field_restrict_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field

open Cascade.Family

variable {M M' O A : Type}

theorem mem_restrict_iff {Γ : Set M} {r : M → O} {q : M → A} {o : O} {a : A} :
    a ∈ Field (restrict Γ fun m => r m = o) q ↔ (o, a) ∈ Field Γ fun m => (r m, q m) :=
  ⟨fun ⟨m, hm, e⟩ => ⟨m, hm.1, Prod.ext hm.2 e⟩, fun ⟨m, hm, e⟩ => ⟨m, ⟨hm, congrArg Prod.fst e⟩, congrArg Prod.snd e⟩⟩

theorem forall_field_restrict_eq_iff (Γ : Set M) (Γ' : Set M') (r : M → O) (r' : M' → O) (q : M → A) (q' : M' → A) :
    (∀ o, Field (restrict Γ fun m => r m = o) q = Field (restrict Γ' fun m => r' m = o) q') ↔
      (Field Γ fun m => (r m, q m)) = Field Γ' fun m => (r' m, q' m) := by
  simp only [Set.ext_iff, mem_restrict_iff, Prod.forall]

end Cascade.Answer.Field
