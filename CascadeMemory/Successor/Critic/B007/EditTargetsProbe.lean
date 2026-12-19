import Research.B007.EditTargets

/-!
# B007 critic-4 · probes of `B007.EditTargets`

Nothing here is adopted.  Witnesses for the review of Research/B007/EditTargets.lean @ 80e651e.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace B007.EditTargets.CriticProbe

open B007.EditTargets Classical

/-! ## P1. No question sees a withdraw/readmit pair with no reply between (general) -/

theorem pair_invisible_to_Q {M E C A : Type} [DecidableEq E] (S : Setup M E) (pol : Policy E C)
    (R : M → A → Prop) (h : History M E C A) (e : E) (hpos : 0 < (run S pol h).cnt e) :
    (∀ k, Q1 (h ++ [.withdraw e, .readmit e]) k = Q1 h k) ∧
    (∀ k, Q2 S pol R (h ++ [.withdraw e, .readmit e]) k ↔ Q2 S pol R h k) ∧
    Q3 S pol R (h ++ [.withdraw e, .readmit e]) = Q3 S pol R h ∧
    (∀ k, Q2reread S pol R (h ++ [.withdraw e, .readmit e]) k ↔ Q2reread S pol R h k) := by
  have hm : ∀ ev ∈ ([.withdraw e, .readmit e] : History M E C A), replyOf ev = none := by
    intro ev hev; simp at hev; rcases hev with rfl | rfl <;> rfl
  refine ⟨fun k => Q1_append_noReply h _ hm k, fun k => Q2_append_noReply S pol R h _ hm k,
    (withdraw_readmit_invisible S pol R h e hpos).2.1, fun k => ?_⟩
  simp only [Q2reread, Q1_append_noReply h _ hm k, run_withdraw_readmit S pol h e hpos]

namespace V
open B007.EditTargets.Valves

/-! ## P2. "exactly when the entry stands" fails for family and answers (only-if direction) -/

/-- Entry 0 never made (count 0, no content): withdraw-then-readmit changes the state but not the
family nor the warranted replies. -/
theorem family_restored_without_standing :
    (run S pol ([] : H)).cnt 0 = 0 ∧
    run S pol (([] : H) ++ [.withdraw 0, .readmit 0]) ≠ run S pol ([] : H) ∧
    fam S (run S pol (([] : H) ++ [.withdraw 0, .readmit 0])) = fam S (run S pol ([] : H)) ∧
    Q3 S pol R (([] : H) ++ [.withdraw 0, .readmit 0]) = Q3 S pol R ([] : H) := by
  have hf : fam S (run S pol (([] : H) ++ [.withdraw 0, .readmit 0])) = fam S (run S pol ([] : H)) := by
    ext m; simp [mem_famS, run, step, St.init, Function.update_apply, cond]
  refine ⟨rfl, ?_, hf, ?_⟩
  · intro heq
    have := congrArg (fun s => s.cnt 0) heq
    simp [run, step, St.init] at this
  · ext a; simp only [Q3, Warranted, hf]

/-! ## P3. readmit adds an occurrence even when nothing was withdrawn -/

theorem readmit_without_withdraw :
    0 < (run S pol ([.assert 0 true (ind 0), .readmit 0, .withdraw 0] : H)).cnt 0 ∧
    fam S (run S pol ([.assert 0 true (ind 0), .readmit 0, .withdraw 0] : H)) = {m | m 0 = true} := by
  constructor
  · simp [run, step, St.init]
  · ext m; simp [mem_famS, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

/-! ## P4. One content slot: a second assertion overwrites the first's content -/

/-- Entry 0 asserted "open" then "closed", one withdrawal: the entry stands with the *later* content.
RR13's list semantics (erase one occurrence of a content) could remove the "closed" occurrence and
keep "open"; here no history does that without re-asserting. -/
theorem one_slot :
    fam S (run S pol ([.assert 0 true (ind 0), .assert 0 false (ind 0), .withdraw 0] : H)) =
      {m | m 0 = false} := by
  ext m; simp [mem_famS, run, step, St.init, Function.update_apply, cond, ind, Fin.forall_fin_two]

end V

/-! ## P5. "stands" as derived (in) rather than admitted: withdraw-readmit promotes a copy -/

namespace Cp
open B007.EditTargets.CopyEx

theorem copy_stands : In S (env (run S pol hc)) 1 := by
  rw [in_S]; simp [hc, run, step, St.init, env, Function.update_apply]

/-- The copy `1` stands (derived from `0`), withdraw-then-readmit of `1` leaves today's family
unchanged but changes the state, and a later withdrawal of the original now spares it. -/
theorem readmit_promotes_copy :
    run S pol (hc ++ [.withdraw 1, .readmit 1]) ≠ run S pol hc ∧
    fam S (run S pol (hc ++ [.withdraw 1, .readmit 1])) = fam S (run S pol hc) ∧
    fam S (run S pol (hc ++ [.withdraw 1, .readmit 1, .withdraw 0])) = {true} ∧
    fam S (run S pol (hc ++ [.withdraw 0])) = Set.univ := by
  refine ⟨?_, ?_, ?_, fam_hc_w⟩
  · intro heq
    have := congrArg (fun s => s.cnt 1) heq
    simp [hc, run, step, St.init, Function.update_apply] at this
  · rw [fam_hc]; ext m
    simp [mem_famC, hc, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]
  · ext m
    simp [mem_famC, hc, run, step, St.init, Function.update_apply, cond, L, Fin.forall_fin_succ]

end Cp

/-! ## P6. Ex falso: an inconsistent state warrants every reply -/

namespace K
open B007.EditTargets.Correct

/-- Under the stale policy the 7 → 3 correction empties the family, so every reply to every demand is
"warranted" and the demand is "resolved". -/
theorem stale_warrants_everything {A : Type} [Nonempty A] (R : ℕ → A → Prop) :
    (∀ a, Warranted S R (run S stale h) a) ∧ Resolved S R (run S stale h) ∧
      Q3 S stale (fun _ _ => False) h = Set.univ := by
  have hw : ∀ {A : Type} (R : ℕ → A → Prop) a, Warranted S R (run S stale h) a := by
    intro A R a m hm; rw [fam_h_stale] at hm; exact absurd hm (Set.notMem_empty _)
  exact ⟨hw R, ⟨Classical.arbitrary A, hw R _⟩, Set.eq_univ_of_forall (hw _)⟩

/-! ## P7. Correction reaches direct dependents only -/

/-- A chain: `1` inferred from `0`, `2` inferred from `1`. -/
def S2 : Setup ℕ (Fin 3) := ⟨Set.univ, fun t => if t = 1 then {{0}} else if t = 2 then {{1}} else ∅⟩

def pre2 : History ℕ (Fin 3) P Unit :=
  [.assert 0 (· = 7) idL, .infer 1 (· = 7) idL, .infer 2 (· = 7) idL, .correct 0 (· = 3)]

def ref2 : Policy (Fin 3) P := fun _ p _ => p

/-- Under the reference policy the second-level dependent keeps "7": its content is unchanged. -/
theorem reference_not_transitive :
    (run S2 ref2 pre2).content 1 = some (· = 3) ∧ (run S2 ref2 pre2).content 2 = some (· = 7) := by
  constructor
  · simp [pre2, run, step, St.init, Function.update_apply, Setup.Dep, S2, ref2]
  · simp [pre2, run, step, St.init, Function.update_apply, Setup.Dep, S2, ref2]

theorem in2 : In S2 (env (run S2 ref2 pre2)) 2 := by
  have h0 : In S2 (env (run S2 ref2 pre2)) 0 :=
    In.asserted (by simp [env, pre2, run, step, St.init, Function.update_apply])
  have h1 : In S2 (env (run S2 ref2 pre2)) 1 :=
    In.derived (B := {0}) (by simp [S2]) fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact h0
  exact In.derived (B := {1}) (by simp [S2]) fun u hu => by rw [Set.mem_singleton_iff] at hu; subst hu; exact h1

/-- Hence the family is empty, not `{3}`. -/
theorem reference_chain_empty : fam S2 (run S2 ref2 pre2) = ∅ := by
  ext m
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hm
  have h0 := ((mem_fam S2 _ m).1 hm).2 0
    (In.asserted (by simp [env, pre2, run, step, St.init, Function.update_apply]))
  have h2 := ((mem_fam S2 _ m).1 hm).2 2 in2
  have c2 := reference_not_transitive.2
  have c0 : (run S2 ref2 pre2).content 0 = some (· = 3) := by
    simp [pre2, run, step, St.init, Function.update_apply]
  have l0 : (run S2 ref2 pre2).law 0 = idL := by simp [pre2, run, step, St.init, Function.update_apply]
  have l2 : (run S2 ref2 pre2).law 2 = idL := by simp [pre2, run, step, St.init, Function.update_apply]
  have a0 := h0 _ c0
  have a2 := h2 _ c2
  rw [l0] at a0; rw [l2] at a2
  simp [idL] at a0 a2
  omega

end K

end B007.EditTargets.CriticProbe
