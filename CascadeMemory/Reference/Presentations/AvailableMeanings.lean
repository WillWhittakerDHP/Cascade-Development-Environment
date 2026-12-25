import CascadeMemory.Reference.Presentations.DependentCarrier
import CascadeMemory.Family.Expansion.IntroducedDistinction

/-!
# Two encodings of a meaning that depends on the organization

A word may have a meaning at some organizations only.  An interpreted question (`IQ`) keeps every case and answers
*uninterpreted* where the meaning is missing.  An expansion by the meanings available at each case
(`Cascade.Family.expand`) loses the cases without one: supplying the meaning `μ` restricts the family to the cases
that have `μ` (`field_witnessed`; with `q = Prod.fst` it gives the cases that remain).  When each case is expanded by
the answer its meaning gives there, which is `none` where the presupposition fails, the cases that remain are those the
question does not answer *uninterpreted* (`fst_image_expand_interp`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier
open Cascade.Answer Cascade.Family Cascade.Family.Expansion

theorem field_witnessed {M X A : Type} (Γ : Set M) (I : M → Set X) (μ : X) (q : M × X → A) :
    Field (witnessed Γ I μ) q = Field (restrict Γ fun m => μ ∈ I m) fun m => q (m, μ) := by
  ext a
  constructor
  · rintro ⟨⟨m, _⟩, ⟨⟨hm, hI⟩, rfl⟩, rfl⟩
    exact ⟨m, ⟨hm, hI⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hI⟩, rfl⟩
    exact ⟨(m, μ), ⟨⟨hm, hI⟩, rfl⟩, rfl⟩

theorem fst_image_expand_interp {P : Pres} {A : Type} (Γ : Set P.Case) (q : IQ P A) :
    Prod.fst '' expand Γ (fun x => {a | ∃ f, q.interp x.1 = some f ∧ f x.2 = a}) =
      restrict Γ fun x => q.eval x ≠ .uninterpreted := by
  rw [fst_image_expand]
  ext x
  simp only [restrict, Set.mem_ofPred_eq, ne_eq, q.eval_uninterpreted_iff, ← Option.isSome_iff_ne_none,
    Option.isSome_iff_exists]
  exact and_congr_right fun _ => ⟨fun ⟨_, f, h, _⟩ => ⟨f, h⟩, fun ⟨f, h⟩ => ⟨_, f, h, rfl⟩⟩

end Cascade.Reference.Presentations.DependentCarrier
