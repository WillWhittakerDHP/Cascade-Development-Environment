import Cascade.Assembly

/-!
# RR-14 close-out: point evidences force amalgamation for every question

Supports the bounded correction to Book I §10.3 (after the cross-review by RR-13 critic-2): what
forces amalgamation is that the evidences include the point evidences, not that they are
universal.  For every question `q : X → A`, the field equation for `q ∘ ins` at every pair of
point evidences ("the inside part is that of `m`", "the outside part is that of `m'`") is
equivalent to amalgamation.  The equation is written out as in `RR14.FieldEqQ`
(`AnyQuestion.lean`) so that this file stands alone.  Experimental; not adopted.
-/

namespace RR14.Points
open Cascade.Assembly Cascade.Answer Cascade.Family

variable {M X Y I A : Type} {Γ : Set M}

/-- **Point evidences suffice, for any question.** -/
theorem fieldEq_q_points_iff_amalg (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ m ∈ Γ, ∀ m' ∈ Γ,
      Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.out m₀ = S.out m')) (q ∘ S.ins) =
        ⋃ v ∈ {v | ∃ m₀ ∈ Γ, S.out m₀ = S.out m' ∧ S.κ (S.out m₀) = v},
          Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v)) (q ∘ S.ins)) ↔
      Amalg S := by
  constructor
  · intro h m hm m' hm' he
    have key := h m hm m' hm'
    have hin : q (S.ins m) ∈ ⋃ v ∈ {v | ∃ m₀ ∈ Γ, (S.out m₀ = S.out m') ∧ S.κ (S.out m₀) = v},
        Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v)) (q ∘ S.ins) := by
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨S.κ (S.out m'), ⟨m', hm', rfl, rfl⟩, m, ⟨hm, rfl, he⟩, rfl⟩
    rw [← key] at hin
    obtain ⟨m'', ⟨hm'', h1, h2⟩, -⟩ := hin
    exact ⟨m'', hm'', h1, h2⟩
  · intro hA m _ m' _
    exact field_of_amalg S hA q (fun x => x = S.ins m) (fun y => y = S.out m')

end RR14.Points
