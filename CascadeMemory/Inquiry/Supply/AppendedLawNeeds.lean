import Inquiry.Revision

/-!
# Which appended laws remove a law need

A need for a law at slot `i` with `k` arguments is met by an appended list exactly when the lengthened list holds a law
of arity `k` at slot `i` (`law_need_removed_iff`).  Appending replaces no slot: a law of the right arity is not enough
when it lands in another slot, and a slot that holds a law of another arity is not repaired by appending.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Supply

open _root_.Inquiry

theorem law_need_removed_iff {I : Input} {q : Question} {i k : ℕ} (h : Need.law i k ∈ questionNeeds I q)
    (M : List Law) :
    Need.law i k ∉ questionNeeds (appendLaws I M) q ↔
      I.laws.length ≤ i ∧ ∃ l ∈ M[i - I.laws.length]?, l.arity = k := by
  let Supplied (J : Input) : Prop := ∃ l ∈ J.laws[i]?, l.arity = k
  have slot (J : Input) (j : ℕ) (args : List Tm) :
      Need.law i k ∈ lawNeed J J.laws.length j args ↔ (i = j ∧ k = args.length) ∧ ¬ Supplied J := by
    unfold lawNeed Supplied
    by_cases hj : j < J.laws.length
    · simp only [hj, if_true, List.getElem?_eq_getElem hj]
      by_cases e : args.length = J.laws[j].arity
      · simp only [e, beq_self_eq_true, if_true, List.not_mem_nil, false_iff]
        rintro ⟨⟨rfl, rfl⟩, H⟩; exact H ⟨_, List.getElem?_eq_getElem hj, rfl⟩
      · simp only [beq_iff_eq, e, if_false, List.mem_singleton, Need.law.injEq, iff_self_and]
        rintro ⟨rfl, rfl⟩ ⟨l, hl, hk⟩
        rw [List.getElem?_eq_getElem hj] at hl; cases hl; exact e hk.symm
    · simp only [hj, if_false, List.mem_singleton, Need.law.injEq, iff_self_and]
      rintro ⟨rfl, rfl⟩ ⟨l, hl, -⟩
      rw [List.getElem?_eq_none (by omega)] at hl; cases hl
  have term (J : Input) (dep : ℕ) (t : Tm) : Need.law i k ∉ needsT J dep t := by
    cases t <;> unfold needsT <;> split <;> simp
  have blob (J : Input) (X : ℕ) : Need.law i k ∉ blobNeed J X := by unfold blobNeed; split <;> simp
  let E : Input := { I with laws := [] }
  have hE : ¬ Supplied E := by simp [Supplied, E]
  have key (J : Input) (φ : Fml) : ∀ dep, Need.law i k ∈ needs J J.laws.length dep φ ↔
      Need.law i k ∈ needs E E.laws.length dep φ ∧ ¬ Supplied J := by
    induction φ <;> intro dep <;> simp only [needs, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_and_right,
      and_false, exists_false, or_self, false_or, false_and, not_false_eq_true, and_true, *]
  simp only [questionNeeds, List.mem_append, key I, key (appendLaws I M), ← or_and_right] at h ⊢
  rw [and_iff_right h.1, not_not]
  have hI := h.2
  simp only [Supplied, appendLaws] at hI ⊢
  rcases lt_or_ge i I.laws.length with hi | hi
  · rw [List.getElem?_append_left hi]
    exact iff_of_false hI fun H => absurd H.1 (by omega)
  · rw [List.getElem?_append_right hi, and_iff_right hi]

end Cascade.Inquiry.Supply
