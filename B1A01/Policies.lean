import Cascade.Reference.Consequences
import Cascade.Reference.Locality
import Cascade.Answer.Field

/-!
# B1-A01 · The three report policies, exactly

Book I §1.3 and §3.2.  Policies attach to *sources* (`InputA.policyOf`), unlisted sources are
`record`.  We change one source's policy (`setPol`) and compare the admissible families.

* pointwise: `ifDenotes` = `strict` ∨ "the description denotes nothing";
* the policies are ordered by strength, so families and fields are nested;
* `ifDenotes` and `strict` give the same family whenever *nothing* is not a candidate of any
  description that source reports on (the Book's §1.3 sentence, not previously a declaration);
* `ifDenotes` and `record` give the same family whenever no such description can denote.
-/

namespace B1A01
open Cascade Cascade.Reference

/-- Strength of a policy: `record < ifDenotes < strict`. -/
def Policy.rank : Policy → Nat
  | .record => 0
  | .ifDenotes => 1
  | .strict => 2

/-- The conditional reading is the strict one, or failure to denote. -/
theorem ifDenotes_iff_strict_or_none (W : World) (r : Report) :
    reportHolds W r .ifDenotes ↔ reportHolds W r .strict ∨ W.ref r.desc = none := by
  unfold reportHolds
  constructor
  · intro h
    cases hd : W.ref r.desc with
    | none => exact Or.inr rfl
    | some b => exact Or.inl ⟨b, rfl, h b hd⟩
  · rintro (⟨b, hb, hv⟩ | hn) b' hb'
    · rw [hb] at hb'; cases hb'; exact hv
    · rw [hn] at hb'; cases hb'

/-- A stronger policy demands more. -/
theorem reportHolds_mono {W : World} {r : Report} {p p' : Policy}
    (hle : Policy.rank p ≤ Policy.rank p') (h : reportHolds W r p') : reportHolds W r p := by
  cases p <;> cases p' <;> simp [Policy.rank] at hle <;> try exact h
  all_goals first
    | trivial
    | exact (ifDenotes_iff_strict_or_none W r).2 (Or.inl h)

/-- Set the policy of source `s`. -/
def setPol (I : InputA) (s : Nat) (p : Policy) : InputA := { I with policy := (s, p) :: I.policy }

theorem policyOf_setPol (I : InputA) (s t : Nat) (p : Policy) :
    (setPol I s p).policyOf t = if t = s then p else I.policyOf t := by
  unfold InputA.policyOf setPol
  by_cases h : t = s
  · subst h; simp
  · have : (s == t) = false := by simp; omega
    simp [List.find?_cons, this, h]

/-- Families are nested along policy strength (one source at a time). -/
theorem admissible_setPol_mono {A : Atoms} {I : InputA} {s : Nat} {p p' : Policy}
    (hle : Policy.rank p ≤ Policy.rank p') {W : World}
    (h : AdmissibleA A (setPol I s p') W) : AdmissibleA A (setPol I s p) W := by
  refine ⟨h.dom, h.exist, h.cons, fun r hr => ?_⟩
  have hr' := h.rep r hr
  rw [policyOf_setPol] at hr' ⊢
  by_cases hs : r.source = s
  · rw [if_pos hs] at hr' ⊢; exact reportHolds_mono hle hr'
  · rw [if_neg hs] at hr' ⊢; exact hr'

/-- …and so are answer fields (Book I §2.1's `Field`), for every question. -/
theorem field_setPol_mono (A : Atoms) (I : InputA) (s : Nat) {p p' : Policy}
    (hle : Policy.rank p ≤ Policy.rank p') (q : Question) :
    Answer.Field {W | AdmissibleA A (setPol I s p') W} (answerOfA A (setPol I s p') q) ⊆
      Answer.Field {W | AdmissibleA A (setPol I s p) W} (answerOfA A (setPol I s p) q) := by
  rintro a ⟨W, hW, rfl⟩
  exact ⟨W, admissible_setPol_mono hle hW, rfl⟩

/-- **Decomposition.**  Under `ifDenotes`, an interpretation is admissible iff it is admissible
under `record` and each report of `s` either holds strictly or its description denotes nothing. -/
theorem admissible_ifDenotes_iff {A : Atoms} {I : InputA} {s : Nat} {W : World} :
    AdmissibleA A (setPol I s .ifDenotes) W ↔
      AdmissibleA A (setPol I s .record) W ∧
        ∀ r ∈ I.reports, r.source = s → reportHolds W r .strict ∨ W.ref r.desc = none := by
  constructor
  · intro h
    refine ⟨admissible_setPol_mono (by decide) h, fun r hr hs => ?_⟩
    have := h.rep r hr
    rw [policyOf_setPol, if_pos hs] at this
    exact (ifDenotes_iff_strict_or_none W r).1 this
  · rintro ⟨h, hs⟩
    refine ⟨h.dom, h.exist, h.cons, fun r hr => ?_⟩
    have hr' := h.rep r hr
    rw [policyOf_setPol] at hr' ⊢
    by_cases e : r.source = s
    · rw [if_pos e]; exact (ifDenotes_iff_strict_or_none W r).2 (hs r hr e)
    · rw [if_neg e] at hr' ⊢; exact hr'

/-- **Collapse of `ifDenotes` to `strict`** (Book I §1.3: the conditional policy "differs from the
strict one only when the description may denote nothing").  If *nothing* is not a candidate of any
description reported on by source `s`, the two policies admit the same interpretations. -/
theorem ifDenotes_eq_strict_of_no_none {A : Atoms} {I : InputA} {s : Nat}
    (hnone : ∀ r ∈ I.reports, r.source = s → none ∉ I.candOf r.desc) (W : World) :
    AdmissibleA A (setPol I s .ifDenotes) W ↔ AdmissibleA A (setPol I s .strict) W := by
  constructor
  · intro h
    refine ⟨h.dom, h.exist, h.cons, fun r hr => ?_⟩
    have hr' := h.rep r hr
    rw [policyOf_setPol] at hr' ⊢
    by_cases e : r.source = s
    · rw [if_pos e] at hr' ⊢
      rcases (ifDenotes_iff_strict_or_none W r).1 hr' with h1 | h1
      · exact h1
      · exfalso
        have hd := h.dom r.desc
        have : (setPol I s .ifDenotes).candOf r.desc = I.candOf r.desc := rfl
        rw [this, h1] at hd
        exact hnone r hr e hd
    · rw [if_neg e] at hr' ⊢; exact hr'
  · exact admissible_setPol_mono (by decide)

/-- **Collapse of `ifDenotes` to `record`**: if no description reported on by `s` has a bearer
among its candidates, the conditional reports are vacuous. -/
theorem ifDenotes_eq_record_of_only_none {A : Atoms} {I : InputA} {s : Nat}
    (honly : ∀ r ∈ I.reports, r.source = s → ∀ b, some b ∉ I.candOf r.desc) (W : World) :
    AdmissibleA A (setPol I s .ifDenotes) W ↔ AdmissibleA A (setPol I s .record) W := by
  constructor
  · exact admissible_setPol_mono (by decide)
  · intro h
    refine admissible_ifDenotes_iff.2 ⟨h, fun r hr e => Or.inr ?_⟩
    have hd := h.dom r.desc
    have : (setPol I s .record).candOf r.desc = I.candOf r.desc := rfl
    rw [this] at hd
    cases hW : W.ref r.desc with
    | none => rfl
    | some b => rw [hW] at hd; exact absurd hd (honly r hr e b)

/-! ## Conflicting reports and co-reference (Book I §3.2)

The Book attributes "two conflicting reports forbid their descriptions to co-refer" to the strict
policy.  The conditional policy suffices, on either or both sides.  What `strict` adds is that both
descriptions *denote*, so they denote distinct bearers. -/

/-- Conflicting non-`record` reports forbid co-reference, whatever mix of `ifDenotes` and `strict`. -/
theorem conflict_forbids_coref {W : World} {r s : Report} {p₁ p₂ : Policy}
    (hp₁ : p₁ ≠ .record) (hp₂ : p₂ ≠ .record)
    (h₁ : reportHolds W r p₁) (h₂ : reportHolds W s p₂)
    (ha : r.attr = s.attr) (hc : r.claim ≠ s.claim) : ¬ corefA W r.desc s.desc := by
  have c₁ : reportHolds W r .ifDenotes := by
    cases p₁
    · exact absurd rfl hp₁
    · exact h₁
    · exact reportHolds_mono (by decide) h₁
  have c₂ : reportHolds W s .ifDenotes := by
    cases p₂
    · exact absurd rfl hp₂
    · exact h₂
    · exact reportHolds_mono (by decide) h₂
  rintro ⟨b, e₁, e₂⟩
  have v₁ := c₁ b e₁
  have v₂ := c₂ b e₂
  rw [ha] at v₁
  exact hc (v₁.symm.trans v₂)

/-- Strict conflicting reports force two distinct bearers. -/
theorem strict_conflict_distinct_bearers {W : World} {r s : Report}
    (h₁ : reportHolds W r .strict) (h₂ : reportHolds W s .strict)
    (ha : r.attr = s.attr) (hc : r.claim ≠ s.claim) :
    ∃ b₁ b₂, W.ref r.desc = some b₁ ∧ W.ref s.desc = some b₂ ∧ b₁ ≠ b₂ := by
  obtain ⟨b₁, e₁, v₁⟩ := h₁
  obtain ⟨b₂, e₂, v₂⟩ := h₂
  refine ⟨b₁, b₂, e₁, e₂, fun hb => ?_⟩
  subst hb; rw [ha] at v₁; exact hc (v₁.symm.trans v₂)

/-- Conditional conflicting reports do not: both hold where neither description denotes. -/
theorem ifDenotes_conflict_no_bearers :
    ∃ (W : World) (r s : Report), r.attr = s.attr ∧ r.claim ≠ s.claim ∧
      reportHolds W r .ifDenotes ∧ reportHolds W s .ifDenotes ∧
      ¬ ∃ b₁ b₂, W.ref r.desc = some b₁ ∧ W.ref s.desc = some b₂ ∧ b₁ ≠ b₂ :=
  ⟨⟨fun _ => none, fun _ => true, fun _ _ => false⟩, ⟨0, 0, 0, true⟩, ⟨1, 1, 0, false⟩,
    rfl, by decide, by simp [reportHolds], by simp [reportHolds], by simp⟩

end B1A01
