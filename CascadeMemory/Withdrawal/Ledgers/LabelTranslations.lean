import CascadeMemory.Correspondence.Presentations.Transfer

/-!
# Document withdrawal as deletion of labels, uniformly in the state

Giving each entry the label `(content, document)` is injective (`τ_injective`).  Each operation has a translation into a
list of operations on labels that serves every state exactly when there are finitely many contents or no documents
(`exists_hstrong_τ_iff`).  `τ_runOps` is the translation relative to the labels present.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Ledgers.EntryLedger

open Correspondence.Presentations.Transfer (HStrong)

variable {P D : Type*} [DecidableEq P] [DecidableEq D]

omit [DecidableEq P] [DecidableEq D] in
theorem τ_injective : Function.Injective (τ : State P D → State₂ P D) :=
  List.map_injective_iff.2 fun ⟨p, d, b⟩ ⟨p', d', b'⟩ h => by simpa [label, and_assoc] using h

theorem exists_hstrong_τ_iff :
    (∃ ω : Op P D → List (Op₂ P D), HStrong act act₂ ω τ) ↔ Finite P ∨ IsEmpty D := by
  constructor
  · rintro ⟨ω, h⟩
    refine or_iff_not_imp_right.2 fun hD => ?_
    obtain ⟨d⟩ := not_isEmpty_iff.1 hD
    -- the entry `(p, d)` is withdrawn only if the translation deletes its label
    have keep : ∀ (l : List (Op₂ P D)) (p : P) (b : Bool), Op₂.delete (p, d) ∉ l →
        runOps act₂ [((p, d), b)] l ≠ [] := by
      intro l
      induction l with
      | nil => simp [runOps]
      | cons o l ih =>
        intro p b hl
        rw [List.mem_cons, not_or] at hl
        rw [runOps_cons]
        cases o with
        | delete ℓ =>
          have : (p, d) ≠ ℓ := fun e => hl.1 (e ▸ rfl)
          simpa [act₂, this] using ih p b hl.2
        | acceptL ℓ => by_cases e : (p, d) = ℓ <;> simpa [act₂, e] using ih p _ hl.2
    have mem (p : P) : Op₂.delete (p, d) ∈ ω (.withdraw d) := by
      by_contra hp
      exact keep _ p true hp ((h [⟨p, d, true⟩] (.withdraw d)).symm.trans (by simp [act, withdraw, τ]))
    have := (List.finite_toSet (ω (.withdraw d))).to_subtype
    exact Finite.of_injective (β := {o | o ∈ ω (.withdraw d)}) (fun p => ⟨.delete (p, d), mem p⟩)
      fun p p' e => by simpa using e
  · rintro (h | h)
    · have := Fintype.ofFinite P
      refine ⟨fun | .withdraw d => (Finset.univ.toList.map fun p : P => (p, d)).map .delete
                  | .accept p d => [.acceptL (p, d)], fun S o => ?_⟩
      cases o with
      | withdraw d =>
        simp only [runOps_deletes, act, withdraw, τ, List.filter_map]
        congr 2
        funext ⟨p, e, b⟩
        simp [label, eq_comm]
      | accept p d => exact τ_act (fun e he => List.mem_map_of_mem he) (.accept p d)
    · exact ⟨fun _ => [], fun _ o => by cases o <;> exact h.elim ‹D›⟩

end Cascade.Withdrawal.Ledgers.EntryLedger
