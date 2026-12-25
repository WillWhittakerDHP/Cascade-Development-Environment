import CascadeMemory.Answer.Scope.Converse.Examples.DefaultBudget
import CascadeMemory.Answer.Scope.Converse.Instances
import CascadeMemory.Answer.Scope.Converse.SupportFreeForm

/-!
# A refused comparison run says nothing about supports

Two answered supplied questions have the same `notAnalysed` scope at the default policy.  In one no support of the
reply's exclusion lies in the warranted premises, in the other one does (`refused_run_uninformative`).  Both compare
with the question of `DefaultBudget` without premises, whose answer is open between yes and no.  Pinning every
description to nothing changes that answer; pinning the first seventeen to bearer 0 leaves it as it was.
-/

set_option autoImplicit false

namespace Cascade.Answer.Scope.Converse.Examples.DefaultBudget
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer Cascade.Frontier G

/-- One hypothesis for each of the first seventeen descriptions: it denotes something. -/
def present : List Fml := (List.range 17).map fun d => .denotes (.d d)

theorem open_answer {cs : List Fml} (hcs : ∀ φ ∈ cs, ∃ d < 17, φ = .denotes (.d d)) :
    semanticAnswerOver {(⟨0, []⟩ : AtomTable).toAtoms} (I cs) q = .underdetermined ⟨true, true, false⟩ := by
  let W (k : ℕ) : World := ⟨fun d => if d < k then some 0 else none, fun _ => true, fun _ _ => false⟩
  have hW {k : ℕ} (h1 : 17 ≤ k) (h2 : k ≤ 18) : AdmissibleA (⟨0, []⟩ : AtomTable).toAtoms (I cs) (W k) := by
    refine ⟨fun d => ?_, by simp [W], fun φ hφ => ?_, by simp [I]⟩
    · by_cases hd : d < 18
      · by_cases hk : d < k <;> interval_cases d <;> simp [InputA.candOf, I, W, hk]
      · simp [InputA.candOf, I, W, hd, show ¬ d < k by omega]
    · obtain ⟨d, hd, rfl⟩ := hcs φ hφ
      simp [fsemA, Tm.eval, W, show d < k by omega]
  have hp (b : Ans) : (possSemOver {(⟨0, []⟩ : AtomTable).toAtoms} (I cs) q).has b = true ↔ b ≠ .inapplicable := by
    rw [possSemOver_has]
    cases b with
    | yes =>
      refine iff_of_true ⟨_, rfl, W 17, hW le_rfl (by decide), ?_⟩ (by simp)
      simp only [answerOfA, q, fsemA, ite_true]
      exact if_pos fun h => absurd (h 17 (by simp [I]) trivial) (by simp [Tm.eval, W])
    | no =>
      refine iff_of_true ⟨_, rfl, W 18, hW (by decide) le_rfl, ?_⟩ (by simp)
      simp only [answerOfA, q, fsemA, ite_true]
      exact if_neg fun h => h fun d hd _ => by simpa [Tm.eval, W, I] using hd
    | inapplicable =>
      refine iff_of_false ?_ (by simp)
      rintro ⟨A, -, w, -, h⟩
      simp only [answerOfA, q, fsemA, ite_true] at h
      split at h <;> cases h
  have h1 := hp .yes; have h2 := hp .no; have h3 := hp .inapplicable
  rw [semanticAnswerOver]
  generalize possSemOver _ _ _ = P at *
  obtain ⟨y, n, i⟩ := P
  simp [Poss.has] at h1 h2 h3
  subst h1 h2 h3; rfl

theorem reply_present : Setting.supplied.askWith Setting.supplied.default (ask present) =
    .answered (.underdetermined ⟨true, true, false⟩) .evaluator := by
  rw [reply_of_bound (by decide), open_answer fun φ h => by simpa [present, eq_comm] using h]
  refine fun _ _ _ _ => states_of_fixed ?_ 1 fun d hd => ⟨.denotes (.d d), ?_, ?_, fun w hw h => ?_⟩
  · simp only [allVars2, constraintsG2, chainParts, bodyParts, q, constraintsG, I, present, List.range,
      List.range.loop, List.map_cons, List.map_nil, Supplied.compile]
    set_option maxRecDepth 4000 in decide
  · exact List.mem_map_of_mem (List.mem_range.2 hd)
  · intro u hu
    rw [Supplied.compile] at hu
    exact vars_mkIn _ _ _ u (vars_mkNot _ _ hu)
  · rw [Supplied.compile, eval_mkNot, Bool.not_eq_true', ← Bool.not_eq_true] at h
    have h := mt (eval_mkIn w _ _ _ hw).2 h
    have hd' : (I present).refDom d = [0, 1] := by interval_cases d <;> rfl
    rw [hd'] at hw
    simp_all

theorem refused_run_uninformative :
    ((askSuppliedScoped (ask pins) (List.replicate 18 .hypothetical)).scope = .notAnalysed why ∧
      ¬ suppliedFamCat.SuppIn (ask pins) (warrantedSet (List.replicate 18 .hypothetical))) ∧
    ((askSuppliedScoped (ask present) (List.replicate 17 .hypothetical)).scope = .notAnalysed why ∧
      suppliedFamCat.SuppIn (ask present) (warrantedSet (List.replicate 17 .hypothetical))) := by
  have h0 : Setting.supplied.Correct (ask []) (.underdetermined ⟨true, true, false⟩) := (open_answer (by simp)).symm
  have k1 : suppliedCatalogue.keep (ask pins) (warrantedSet (List.replicate 18 .hypothetical)) = ask [] := rfl
  have k2 : suppliedCatalogue.keep (ask present) (warrantedSet (List.replicate 17 .hypothetical)) = ask [] := rfl
  refine ⟨⟨determined_notAnalysed.2, ?_⟩, ?_, ?_⟩
  · rw [SupportFreeForm.suppIn_iff_correct _ (Setting.askWith_sound reply_pins), k1]
    exact fun h => Verdict.noConfusion (h.trans h0.symm)
  · rw [askSuppliedScoped, Setting.askScoped_scope_of_answered reply_present]
    unfold Setting.scopeOf
    rw [k2, refused]; rfl
  · rw [SupportFreeForm.suppIn_iff_correct _ (Setting.askWith_sound reply_present), k2]
    exact h0

end Cascade.Answer.Scope.Converse.Examples.DefaultBudget
