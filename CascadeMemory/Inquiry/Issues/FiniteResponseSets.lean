import CascadeMemory.Settling.Obstructions.CertificateSize

/-!
# A situation with finitely many acceptable responses

With infinitely many situations an unresolved state need not contain an obstruction.  It contains a finite one as soon
as one of its situations has finitely many acceptable responses (`exists_finite_obstruction`).  So a relation whose
resolving states are the finite sets of naturals, such as `ltRel` (`mentionSome_ltRel`), gives every situation
infinitely many (`infinite_wholesOf_of_eq_finIssue`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.FiniteResponseSets

open _root_.Inquiry.Resolution _root_.Organization.Incidence MentionSome Settling.Obstructions.AccessWitness

theorem exists_finite_obstruction {X Y : Type} {R : X → Y → Prop} {Γ : Set X} {x : X} (hΓ : Γ ∉ mentionSome R)
    (hx : x ∈ Γ) (hR : (wholesOf R x).Finite) : ∃ S ⊆ Γ, S.Finite ∧ IsObstruction (mentionSome R) S := by
  obtain ⟨T, hTΓ, -, hT, hk⟩ := exists_small_unresolved hΓ hx
  have hf : T.Finite := Set.encard_lt_top_iff.1
    (hk.trans_lt (by rw [← hR.cast_ncard_eq]; exact_mod_cast ENat.coe_lt_top ((wholesOf R x).ncard + 1)))
  obtain ⟨S, hS, h⟩ := exists_obstruction_of_not_mem hf hT
  exact ⟨S, hS.trans hTΓ, hf.subset hS, h⟩

theorem infinite_wholesOf_of_eq_finIssue {Y : Type} {R : ℕ → Y → Prop} (h : mentionSome R = finIssue) (x : ℕ) :
    (wholesOf R x).Infinite := fun hR => by
  obtain ⟨S, -, -, hS⟩ := exists_finite_obstruction (h ▸ Set.infinite_univ) (Set.mem_univ x) hR
  rw [h] at hS
  exact finiteSets_no_obstruction.2.2 ⟨S, hS⟩

end Cascade.Inquiry.Issues.FiniteResponseSets
