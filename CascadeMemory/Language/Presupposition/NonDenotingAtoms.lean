import Cascade.Language.Polarity

/-!
# Atoms at a non-denoting term

An atom whose terms do not all denote is false (`Cascade.Language.not_sat_rel_of_none`), so a question about it answers
inapplicable there only if its presupposition fails there; otherwise the atom answers no and its negation yes
(`answer_rel_of_none`).  Over a family where a constant `c` denotes in some members and not in others, and `R(c)` holds
in none, the trivial presupposition gives the determined fields `{no}` for `R(c)` and `{yes}` for `¬R(c)`, while the
presupposition `c = c` gives `{no, inapplicable}` and `{yes, inapplicable}` (`fields_of_partly_denoting`).
-/

set_option autoImplicit false

namespace Cascade.Language.Presupposition.NonDenoting
open Cascade Cascade.Language

variable {σ : Signature} {E : Type}

open Classical in
theorem answer_rel_of_none (p : Formula σ) {r : σ.rel} {ts : List Term} {J : Interp σ E}
    (h : Term.evalList J Assign.empty ts = none) :
    (⟨p, .rel r ts⟩ : Question σ).answer J =
        (if sat J Assign.empty p then .no else .inapplicable) ∧
      (⟨p, .not (.rel r ts)⟩ : Question σ).answer J =
        (if sat J Assign.empty p then .yes else .inapplicable) := by
  have hb : ¬ sat J Assign.empty (.rel r ts) := not_sat_rel_of_none h
  have hn : sat J Assign.empty (.not (.rel r ts)) := hb
  by_cases hp : sat J Assign.empty p <;> simp only [Question.answer, hb, hn, hp, if_false, if_true, and_self]

theorem fields_of_partly_denoting {Γ : Set (Interp σ E)} (r : σ.rel) (c : ℕ)
    (hnone : ∃ J ∈ Γ, J.const c = none) (hsome : ∃ J ∈ Γ, ∃ e, J.const c = some e)
    (hR : ∀ J ∈ Γ, ∀ e, J.const c = some e → ¬ J.holds r [e]) :
    (⟨.tt, .rel r [.const c]⟩ : Question σ).field Γ = {.no} ∧
      (⟨.tt, .not (.rel r [.const c])⟩ : Question σ).field Γ = {.yes} ∧
      (⟨.eq (.const c) (.const c), .rel r [.const c]⟩ : Question σ).field Γ =
        {.no, .inapplicable} ∧
      (⟨.eq (.const c) (.const c), .not (.rel r [.const c])⟩ : Question σ).field Γ =
        {.yes, .inapplicable} := by
  have key : ∀ J ∈ Γ,
      (⟨.tt, .rel r [.const c]⟩ : Question σ).answer J = .no ∧
      (⟨.tt, .not (.rel r [.const c])⟩ : Question σ).answer J = .yes ∧
      (⟨.eq (.const c) (.const c), .rel r [.const c]⟩ : Question σ).answer J =
        (if J.const c = none then .inapplicable else .no) ∧
      (⟨.eq (.const c) (.const c), .not (.rel r [.const c])⟩ : Question σ).answer J =
        (if J.const c = none then .inapplicable else .yes) := by
    intro J hJ
    have hb : ¬ sat J Assign.empty (.rel r [.const c]) := by
      rintro ⟨es, hes, hh⟩
      cases hc : J.const c with
      | none => simp [Term.evalList, Term.eval, hc] at hes
      | some e =>
        simp [Term.evalList, Term.eval, hc] at hes
        exact hR J hJ e hc (hes ▸ hh)
    have hn : sat J Assign.empty (.not (.rel r [.const c])) := hb
    have ht : sat J Assign.empty (.tt : Formula σ) := trivial
    have hp : sat J Assign.empty (.eq (.const c) (.const c) : Formula σ) ↔ J.const c ≠ none := by
      cases h : J.const c <;> simp [sat, Term.eval, h]
    by_cases h : J.const c = none
    · have hp' := mt hp.1 (not_not.2 h)
      simp only [Question.answer, hb, hn, ht, hp', h, if_true, if_false, and_self]
    · have hp' := hp.2 h
      simp only [Question.answer, hb, hn, ht, hp', h, if_true, if_false, and_self]
  obtain ⟨J₀, hJ₀, h₀⟩ := hnone
  obtain ⟨J₁, hJ₁, e, h₁⟩ := hsome
  have h₁' : J₁.const c ≠ none := by simp [h₁]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a <;>
    simp only [Question.field, Cascade.Answer.Field.mem_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] <;> constructor
  · rintro ⟨J, hJ, rfl⟩; exact (key J hJ).1
  · rintro rfl; exact ⟨J₀, hJ₀, (key J₀ hJ₀).1⟩
  · rintro ⟨J, hJ, rfl⟩; exact (key J hJ).2.1
  · rintro rfl; exact ⟨J₀, hJ₀, (key J₀ hJ₀).2.1⟩
  · rintro ⟨J, hJ, rfl⟩; rw [(key J hJ).2.2.1]; split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨J₁, hJ₁, by rw [(key J₁ hJ₁).2.2.1, if_neg h₁']⟩
    · exact ⟨J₀, hJ₀, by rw [(key J₀ hJ₀).2.2.1, if_pos h₀]⟩
  · rintro ⟨J, hJ, rfl⟩; rw [(key J hJ).2.2.2]; split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨J₁, hJ₁, by rw [(key J₁ hJ₁).2.2.2, if_neg h₁']⟩
    · exact ⟨J₀, hJ₀, by rw [(key J₀ hJ₀).2.2.2, if_pos h₀]⟩

end Cascade.Language.Presupposition.NonDenoting
