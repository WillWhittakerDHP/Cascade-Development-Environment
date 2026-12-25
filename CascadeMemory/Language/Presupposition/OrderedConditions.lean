import Cascade.Language.Canonical

/-!
# Conditions presupposed in order, and open designation

A list of conditions stands before a body, and a question presupposes the first `k` of them and asks the rest together
with the body.  Where every condition holds, each of these questions answers as the body does
(`answer_placed_of_forall`).  Where a condition fails after all earlier ones hold, the question answers inapplicable if
it presupposes that condition and no if it asks it (`answer_placed_of_first_failure`).  So a no entails that the body
fails once every condition is presupposed, while an asked condition that fails gives a no whatever the body does.

When only the designation of a constant is open, among elements at which the presupposition holds, the field is the set
of answers those elements give (`field_open_designation`): it can be `{no}` while the designation is open, and it is
open only if the body differs between the elements.
-/

set_option autoImplicit false

namespace Cascade.Language.Presupposition.Ordered
open Cascade Cascade.Language

variable {σ : Signature} {E : Type}

/-- The question that presupposes the first `k` conditions and asks the others together with `p`. -/
def placed (cs : List (Formula σ)) (p : Formula σ) (k : ℕ) : Question σ :=
  ⟨.conj (cs.take k), .and (.conj (cs.drop k)) p⟩

theorem answer_placed_of_forall {cs : List (Formula σ)} {J : Interp σ E}
    (h : ∀ c ∈ cs, sat J Assign.empty c) (p : Formula σ) (k : ℕ) :
    (placed cs p k).answer J = (⟨.tt, p⟩ : Question σ).answer J := by
  have h₁ := (sat_conj (cs.take k)).2 fun c hc => h c (List.mem_of_mem_take hc)
  have h₂ := (sat_conj (cs.drop k)).2 fun c hc => h c (List.mem_of_mem_drop hc)
  by_cases hp : sat J Assign.empty p <;> simp [placed, Question.answer, sat, h₁, h₂, hp]

theorem answer_placed_of_first_failure (pre post : List (Formula σ)) {c : Formula σ}
    {J : Interp σ E} (hpre : ∀ b ∈ pre, sat J Assign.empty b) (hc : ¬ sat J Assign.empty c)
    (p : Formula σ) (k : ℕ) :
    (placed (pre ++ c :: post) p k).answer J = if pre.length < k then .inapplicable else .no := by
  split_ifs with hk
  · refine (Question.answer_inapplicable_iff _ J).2 fun h => hc ((sat_conj _).1 h c ?_)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simp [List.take_append, Nat.add_assoc]
  · have hk := not_lt.1 hk
    refine (Question.answer_no_iff _ J).2 ⟨(sat_conj _).2 fun b hb => ?_,
      fun h => hc ((sat_conj _).1 h.1 c ?_)⟩
    · rw [List.take_append_of_le_length hk] at hb
      exact hpre b (List.mem_of_mem_take hb)
    · simp [List.drop_append_of_le_length hk]

open Classical in
theorem field_open_designation (base : Interp σ E) (c : ℕ) (φ ψ : Formula σ) {D : Set E}
    (hφ : ∀ e ∈ D,
      sat { base with const := Function.update base.const c (some e) } Assign.empty φ) :
    (⟨φ, ψ⟩ : Question σ).field
        ((fun e => { base with const := Function.update base.const c (some e) }) '' D) =
      (fun e => if sat { base with const := Function.update base.const c (some e) } Assign.empty ψ
        then .yes else .no) '' D := by
  rw [Question.field, Cascade.Answer.Field, Set.image_image]
  refine Set.image_congr fun e he => ?_
  simp [Question.answer, hφ e he]

end Cascade.Language.Presupposition.Ordered
