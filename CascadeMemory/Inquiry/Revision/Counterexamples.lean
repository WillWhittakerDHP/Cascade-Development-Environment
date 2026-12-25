import CascadeMemory.Inquiry.Revision.Acts

/-!
# Withdrawal, re-admission and revision of the law: counterexamples

A withdrawal that removes everything resting on the withdrawn tokens takes unions to intersections
(`withdraw_union_active`), so no `rests` relation expresses alternative support (`no_rests_for_alternative_support`),
which alternative justifications do (`Justification.Examples.Alternatives.alternative_support`).

* Withdrawal followed by re-admission does not reinstate dependents (`readmit_does_not_restore_copy`), and admission
  and withdrawal do not commute on a token admitted twice (`admit_withdraw_not_commute`).
* A revision of the law separates two inquiries that no withdrawal separates (`law_revision_separates`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Counterexamples
open Withdrawal.Ledgers.EntryLedger (Fut)

theorem withdraw_union_active {M Tok : Type} (I : Inquiry M Tok) (W W' : Set Tok) :
    (I.withdraw (W ∪ W')).active = (I.withdraw W).active ∩ (I.withdraw W').active := by
  ext t
  simp only [Inquiry.withdraw, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, fun s hs => h s (Or.inl hs)⟩, ⟨ha, fun s hs => h s (Or.inr hs)⟩⟩
  · rintro ⟨⟨ha, h1⟩, ⟨-, h2⟩⟩
    exact ⟨ha, fun s hs => hs.elim (h1 s) (h2 s)⟩

/-- An inquiry over three tokens with a given resting relation, all active. -/
def mk3 {M : Type} (base : Set M) (content : Fin 3 → M → Prop) (rests : Fin 3 → Fin 3 → Prop) :
    Inquiry M (Fin 3) := ⟨base, content, rests, Set.univ⟩

theorem no_rests_for_alternative_support {M : Type} (base : Set M) (content : Fin 3 → M → Prop) :
    ¬ ∃ rests : Fin 3 → Fin 3 → Prop,
      2 ∈ ((mk3 base content rests).withdraw {0}).active ∧
      2 ∈ ((mk3 base content rests).withdraw {1}).active ∧
      2 ∉ ((mk3 base content rests).withdraw {0, 1}).active := by
  rintro ⟨rests, h0, h1, h01⟩
  apply h01
  have e : ({0, 1} : Set (Fin 3)) = {0} ∪ {1} := by ext; simp [or_comm]
  rw [e, withdraw_union_active]
  exact ⟨h0, h1⟩

theorem readmit_does_not_restore_copy :
    1 ∈ Copy.copied.active ∧
      1 ∉ ((Copy.copied.withdraw {0}).admit 0 (fun m => m = true)).active := by
  refine ⟨trivial, ?_⟩
  rintro (h | ⟨-, h⟩)
  · exact absurd h (by decide)
  · exact h 0 rfl (Relation.ReflTransGen.single ⟨rfl, rfl⟩)

/-- A chain `2 → 1 → 0` of resting. -/
def chain : Inquiry Unit (Fin 3) :=
  ⟨Set.univ, fun _ _ => True, fun t s => (t = 2 ∧ s = 1) ∨ (t = 1 ∧ s = 0), Set.univ⟩

theorem admit_withdraw_not_commute :
    2 ∈ ((chain.admit 1 (fun _ => True)).withdraw {0}).active ∧
      2 ∉ ((chain.withdraw {0}).admit 1 (fun _ => True)).active := by
  constructor
  · refine ⟨Set.mem_insert_of_mem _ trivial, fun s hs hd => ?_⟩
    have hs0 : s = 0 := hs
    subst hs0
    have key : ∀ b, Relation.ReflTransGen (chain.admit 1 (fun _ => True)).rests 2 b → b ≠ 0 := by
      intro b hb
      induction hb with
      | refl => decide
      | tail _ hs _ =>
        rcases hs with ⟨⟨-, rfl⟩ | ⟨rfl, -⟩, hne⟩
        · decide
        · exact absurd rfl hne
    exact key 0 hd rfl
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h 0 rfl (show chain.Depends 2 0 from (Relation.ReflTransGen.single
        (show chain.rests 2 1 from Or.inl ⟨rfl, rfl⟩)).tail (show chain.rests 1 0 from Or.inr ⟨rfl, rfl⟩))

/-- Revise the law: widen the base. -/
def reviseBase (K : Inquiry ℕ Unit) : Inquiry ℕ Unit := { K with base := Set.univ }

theorem law_revision_separates :
    Fut (fun K W => Inquiry.withdraw K W) Inquiry.fam Set.univ Redundant.I Redundant.J ∧
      (reviseBase Redundant.I).fam ≠ (reviseBase Redundant.J).fam := by
  refine ⟨Redundant.profile_forgets_content.2, fun h => ?_⟩
  have h8 : (8 : ℕ) ∈ (reviseBase Redundant.J).fam := ⟨trivial, fun _ _ => Or.inr (by norm_num)⟩
  rw [← h] at h8
  exact absurd (h8.2 () trivial) (show ¬ ((8 : ℕ) < 3) by norm_num)

end Cascade.Inquiry.Revision.Counterexamples
