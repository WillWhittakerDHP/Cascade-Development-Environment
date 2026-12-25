import Cascade.Supply

/-!
# Conservativity does not determine an interpretation

Every nonempty set `S` of interpretations of a new word, admitted at every situation of a nonempty family,
gives a conservative expansion, and the word's own field is then `S` (`conservative_and_field_snd`).  So two such sets
agree on every old question and can settle the new one differently.
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion
open Cascade.Answer

theorem conservative_and_field_snd {M X : Type} {Γ : Set M} (hΓ : Γ.Nonempty) {S : Set X} (hS : S.Nonempty) :
    Supply.Conservative Γ (expand Γ fun _ => S) Prod.fst ∧ Field (expand Γ fun _ => S) Prod.snd = S :=
  ⟨Supply.expand_conservative_iff.2 fun _ _ => hS, Set.snd_image_prod hΓ S⟩

end Cascade.Family.Expansion
