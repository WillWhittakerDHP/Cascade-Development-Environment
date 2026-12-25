import CascadeMemory.Histories.Edits.CorrectionReach

/-!
# Limits of the statements about the reach of a correction

* **Locality** of the rules is needed for contents to be determined, both for uniqueness and for existence
  (`Examples.NonLocal`), and for the bound on the reach, even where the graph is acyclic and the contents are unique
  (`Examples.Hidden`).
* **Well-foundedness** of the justification graph is needed for both as well (`Examples.Cycle`).
* `CorrectionReach.withdraw_fresh_eq_iff` is an equivalence for the entries left standing.  For the families only one
  direction holds: they can agree although the criterion fails
  (`Examples.FamilyConverse.criterion_fails_families_agree`).
* An entry survives a withdrawal when some derivation avoids the withdrawn entries *as assertions*; every derivation may
  still pass through a withdrawn entry that is itself derived (`Examples.NodeAvoidance`).
* `ExactConditions.edit_unchanged_iff` is about an edit of one condition with the others fixed.  Editing one entry's
  content can change the family while that entry's own condition is unchanged everywhere, because a dependent is
  rewritten (`Examples.DependencyEdit`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## Locality is needed for `determined` -/

namespace Cascade.Histories.Edits.Limits.Examples.NonLocal
open Cascade.Histories.Edits Cascade.Histories.Edits.CorrectionReach Classical

def S : Setup Unit (Fin 1) := ⟨Set.univ, fun _ => ∅⟩

theorem not_dep (x y : Fin 1) : ¬ S.Dep x y := by
  rintro ⟨B, hB, -⟩; simp [S] at hB

theorem wf : WellFounded (flip S.Dep) := ⟨fun a => ⟨a, fun y h => absurd h (not_dep _ _)⟩⟩

/-- A computed entry whose rule reads itself (not an antecedent). -/
def selfRule : Fin 1 → (Fin 1 → Option ℕ) → Option ℕ := fun d κ => κ d

theorem selfRule_not_local : ¬ Local S selfRule := by
  intro h
  have := h 0 (fun _ => none) (fun _ => some 0) (fun u hu => absurd hu (not_dep _ _))
  simp [selfRule] at this

theorem not_unique :
    Consistent (fun _ => true) selfRule (fun _ => none) (fun _ => none) ∧
      Consistent (fun _ => true) selfRule (fun _ => none) (fun _ => some 0) ∧
      (fun _ => none : Fin 1 → Option ℕ) ≠ (fun _ => some 0) := by
  refine ⟨fun d => by simp [selfRule], fun d => by simp [selfRule], fun h => ?_⟩
  have := congrFun h 0; simp at this

/-- A non-local rule with no consistent assignment at all. -/
def flipRule : Fin 1 → (Fin 1 → Option ℕ) → Option ℕ :=
  fun d κ => if κ d = none then some 0 else none

theorem no_consistent : ¬ ∃ κ, Consistent (fun _ => true) flipRule (fun _ => none) κ := by
  rintro ⟨κ, h⟩
  have h0 := h 0
  simp only [flipRule, if_true] at h0
  cases hk : κ 0 <;> rw [hk] at h0 <;> simp at h0

end Cascade.Histories.Edits.Limits.Examples.NonLocal

/-! ## Acyclicity (well-foundedness) is needed, for `determined` and for the reach bound -/

namespace Cascade.Histories.Edits.Limits.Examples.Cycle
open Cascade.Histories.Edits Cascade.Histories.Edits.CorrectionReach Classical

/-- `1` rests on `2`, `2` rests on `1`; `0` is isolated. -/
def S : Setup Unit (Fin 3) :=
  ⟨Set.univ, fun t => if t = 1 then {{2}} else if t = 2 then {{1}} else ∅⟩

theorem dep12 : S.Dep 1 2 := ⟨{2}, by simp [S], rfl⟩
theorem dep21 : S.Dep 2 1 := ⟨{1}, by simp [S], rfl⟩

theorem not_dep_to0 (x : Fin 3) : ¬ S.Dep x 0 := by
  rintro ⟨B, hB, h0⟩
  fin_cases x <;> simp [S] at hB <;> subst hB <;> simp at h0

def rule : Fin 3 → (Fin 3 → Option ℕ) → Option ℕ :=
  fun d κ => if d = 1 then κ 2 else if d = 2 then κ 1 else none

theorem loc : Local S rule := by
  intro d κ κ' h
  fin_cases d
  · rfl
  · exact h 2 dep12
  · exact h 1 dep21

theorem not_wf : ¬ WellFounded (flip S.Dep) := by
  intro h
  have := h.asymmetric (a := 1) (b := 2)
  exact this dep21 dep12

theorem not_unique :
    Consistent Edits.Examples.ChainComputed.allC rule ![some 7, none, none] ![some 7, none, none] ∧
      Consistent Edits.Examples.ChainComputed.allC rule ![some 7, none, none] ![some 7, some 5, some 5] := by
  constructor <;> intro d <;> fin_cases d <;> rfl

theorem not_reach (d : Fin 3) (hd : d ≠ 0) : ¬ Reach S Edits.Examples.ChainComputed.allC 0 d := by
  intro h
  have h' : Relation.ReflTransGen S.Dep d 0 := reach_sub_down S Edits.Examples.ChainComputed.allC 0 h
  rcases Relation.ReflTransGen.cases_tail h' with h | ⟨c, -, hc⟩
  · exact hd h.symm
  · exact not_dep_to0 c hc

theorem bound_fails :
    Consistent Edits.Examples.ChainComputed.allC rule ![some 7, none, none] ![some 7, none, none] ∧
      Consistent Edits.Examples.ChainComputed.allC rule ![some 3, none, none] ![some 3, some 5, some 5] ∧
      (![some 3, some 5, some 5] : Fin 3 → Option ℕ) 1 ≠ ![some 7, none, none] 1 ∧
      ¬ Reach S Edits.Examples.ChainComputed.allC 0 1 := by
  refine ⟨?_, ?_, by simp, not_reach 1 (by decide)⟩ <;> intro d <;> fin_cases d <;> rfl

end Cascade.Histories.Edits.Limits.Examples.Cycle

/-! ## Locality is needed for the reach bound (acyclic, uniqueness holds) -/

namespace Cascade.Histories.Edits.Limits.Examples.Hidden
open Cascade.Histories.Edits Cascade.Histories.Edits.CorrectionReach Classical

def S : Setup Unit (Fin 2) := ⟨Set.univ, fun _ => ∅⟩

theorem not_dep (x y : Fin 2) : ¬ S.Dep x y := by
  rintro ⟨B, hB, -⟩; simp [S] at hB

def kind : Fin 2 → Bool := ![false, true]

/-- Entry `1` copies `0` without resting on it. -/
def rule : Fin 2 → (Fin 2 → Option ℕ) → Option ℕ := fun d κ => if d = 1 then κ 0 else none

theorem not_local : ¬ Local S rule := by
  intro h
  have := h 1 ![some 7, none] ![some 3, none] (fun u hu => absurd hu (not_dep _ _))
  simp [rule] at this

theorem bound_fails :
    Consistent kind rule ![some 7, none] ![some 7, some 7] ∧
      Consistent kind rule ![some 3, none] ![some 3, some 3] ∧
      ¬ Reach S kind 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro d; fin_cases d <;> rfl
  · intro d; fin_cases d <;> rfl
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨_, h, -⟩
    · exact absurd h (by decide)
    · exact not_dep _ _ h.1

end Cascade.Histories.Edits.Limits.Examples.Hidden

/-! ## `withdraw_fresh_eq_iff` is an iff on standing sets; at the family level only `if` holds -/

namespace Cascade.Histories.Edits.Limits.Examples.FamilyConverse
open Cascade.Histories.Edits Cascade.Histories.Edits.CorrectionReach Classical

open Examples.ThreeAlternatives

theorem criterion_fails_families_agree :
    (∃ d ∈ Down SB 0, In SB (env s \ Down SB 0) d) ∧
      fam SB (tcorrect SB (fun _ => true) 0 s.content s) =
        famWith SB s s.content {t | In SB (env s \ Down SB 0) t}
          {d | d ∈ Down SB 0 ∧ In SB (env s) d} := by
  refine ⟨⟨2, by rw [downB]; simp, by rw [downB, env_s, in_twoB]; simp⟩, ?_⟩
  rw [rederive_all_eq_fresh, downB, env_s]
  ext m
  rw [mem_famWith, mem_famWith]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or]
  constructor
  · rintro ⟨hb, h1, h2⟩
    refine ⟨hb, fun t ht c hc => ?_, h2⟩
    by_cases h2t : t = 2
    · subst h2t
      exact h2 2 ⟨Or.inr rfl, (in_twoB _).2 (by simp)⟩ c hc
    · by_cases h0t : t = 0
      · subst h0t
        exfalso
        rw [in_otherB _ 0 (by decide)] at ht
        simp at ht
      · exact h1 t ⟨⟨h0t, h2t⟩, ht.mono Set.diff_subset⟩ c hc
  · rintro ⟨hb, h1, h2⟩
    refine ⟨hb, fun t ht c hc => h1 t ?_ c hc, h2⟩
    obtain ⟨⟨h0t, h2t⟩, hin⟩ := ht
    have h1t : t = 1 := by fin_cases t <;> simp_all
    subst h1t
    rw [in_otherB _ 1 (by decide)]
    simp

end Cascade.Histories.Edits.Limits.Examples.FamilyConverse

/-! ## Survival through a withdrawn entry that is derived -/

namespace Cascade.Histories.Edits.Limits.Examples.NodeAvoidance
open Cascade.Histories.Edits Cascade.Histories.Edits.CorrectionReach Classical

/-- `0` rests on `1`; `2` rests on `0`. -/
def S : Setup Unit (Fin 3) := ⟨Set.univ, fun t => if t = 0 then {{1}} else if t = 2 then {{0}} else ∅⟩

theorem survives_through_withdrawn_node :
    In S ({0, 1} \ {0}) 2 ∧ (∀ B ∈ S.just 2, B ⊆ ({0} : Set (Fin 3))) ∧
      (2 : Fin 3) ∉ ({0, 1} \ {0} : Set (Fin 3)) := by
  refine ⟨?_, ?_, by simp⟩
  · refine .derived (A := {0}) (by simp [S]) fun u hu => ?_
    rw [Set.mem_singleton_iff] at hu; subst hu
    exact .derived (A := {1}) (by simp [S]) fun v hv => .asserted (by
      rw [Set.mem_singleton_iff] at hv; subst hv; simp)
  · intro B hB; simp [S] at hB; subst hB; exact le_rfl

end Cascade.Histories.Edits.Limits.Examples.NodeAvoidance

/-! ## An edit that changes the family through a dependent -/

namespace Cascade.Histories.Edits.Limits.Examples.DependencyEdit
open Cascade.Histories.Edits Cascade.Histories.Edits.CorrectionReach Classical

/-- `1` rests on `0`. -/
def S : Setup Bool (Fin 2) := ⟨Set.univ, fun t => if t = 1 then {{0}} else ∅⟩

/-- Entry `0` carries a content read through a trivial law; entry `1` says "the situation is `c`". -/
def s : St Bool (Fin 2) Bool :=
  ⟨fun _ => 1, fun _ => some true, fun t => if t = 0 then (fun _ _ => True) else (fun c m => m = c)⟩

/-- The policy: a direct dependent takes the corrected value. -/
def pol : Edits.Policy (Fin 2) Bool := fun _ c _ => c

noncomputable def s' : St Bool (Fin 2) Bool := step (A := Unit) S pol s (Ev.correct 0 false)

theorem fam_eq (t : St Bool (Fin 2) Bool) (hc : ∀ e, 0 < t.cnt e) (b : Bool)
    (h1 : t.content 1 = some b) (hl0 : t.law 0 = fun _ _ => True) (hl1 : t.law 1 = fun c m => m = c) :
    fam S t = {b} := by
  ext m
  rw [mem_fam]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have := h 1 (.asserted (hc 1)) b h1
    rw [hl1] at this; exact this
  · rintro rfl
    refine ⟨trivial, fun e _ c hc' => ?_⟩
    fin_cases e
    · simp only [Fin.zero_eta, Fin.isValue] at hc' ⊢; rw [hl0]; trivial
    · simp only [Fin.mk_one, Fin.isValue] at hc' ⊢; rw [hl1]; rw [h1] at hc'; cases hc'; rfl

theorem own_cond_unchanged_family_changes :
    Edits.cond s' 0 = Edits.cond s 0 ∧ fam S s = {true} ∧ fam S s' = {false} := by
  have hdep : S.Dep 1 0 := ⟨{0}, by simp [S], rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · funext m
    simp [Edits.cond, s', step, s]
  · exact fam_eq s (fun _ => by simp [s]) true (by simp [s]) (by simp [s]) (by funext; simp [s])
  · refine fam_eq s' (fun _ => by simp [s', step, s]) false ?_ (by simp [s', step, s])
      (by funext; simp [s', step, s])
    simp [s', step, s, hdep, pol]

end Cascade.Histories.Edits.Limits.Examples.DependencyEdit
