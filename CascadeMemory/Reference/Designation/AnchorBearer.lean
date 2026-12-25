import Cascade.Reference
import CascadeMemory.Reference.Identity.AnchorFlags

open Cascade.Reference.Identity.AnchorFlags (eA flag iff imp sA)

/-!
# Existence, intention and designation as flags of one anchor bearer

Claims of existence, intention and designation are carried as attribute flags of one existing anchor bearer, the only
candidate of description 0:

* `eA k`: candidate `k` exists, with the constraint `eA k ↔ exists_ k`;
* `sA k`: the plan calls for `k`, without a constraint (the coordinate `Case.spec`);
* `cA k`: the report concerns `k` (the coordinate `Case.desig`);
* `dAbs`: the item the report concerns is absent, with the constraint
  `dAbs ↔ (cA 1 ∧ ¬ exists_ 1) ∨ (cA 2 ∧ ¬ exists_ 2)`.

An existence report of either value has its intended effect under `strict` and under `ifDenotes`
(`one_policy_both_polarities`).  Which of two absent candidates a report concerns is an open question of the language
on one input (`designation_native`).  Fixing the designation to `k` makes `k` absent (`correction_native`), and fixing
it to 2 leaves candidate 1 open to exist (`correction_reopens`).  A plan and an observation that disagree about
candidate 1 are jointly admissible (`discrepancy_native`).
-/

namespace Cascade.Reference.Designation.AnchorBearer

open Cascade Cascade.Reference

def cA (k : Nat) : Nat := 300 + k
def dAbs : Nat := 400

/-- For each candidate, its existence flag is equivalent to its existence. -/
def couplings : List Fml := [iff (flag (eA 1)) (.exists_ 1), iff (flag (eA 2)) (.exists_ 2)]

/-- The report concerns exactly one of the candidates 1 and 2, and `dAbs` says that this one is absent. -/
def desigCons : List Fml :=
  [.or (flag (cA 1)) (flag (cA 2)), .not (.and (flag (cA 1)) (flag (cA 2))),
   iff (flag dAbs) (.or (.and (flag (cA 1)) (.not (.exists_ 1)))
                        (.and (flag (cA 2)) (.not (.exists_ 2))))]

/-- One anchor description whose only candidate is bearer 0. -/
def anchorIn (rs : List Report) (ps : List (Nat × Policy)) (extra : List Fml) : InputA :=
  ⟨1, [[some 0]], rs, ps, couplings ++ extra, []⟩

theorem anchor_ref {A rs ps extra W} (h : AdmissibleA A (anchorIn rs ps extra) W) :
    W.ref 0 = some 0 := by
  have := h.dom 0; simpa [anchorIn, InputA.candOf] using this

theorem anchor_flag {A rs ps extra W} (h : AdmissibleA A (anchorIn rs ps extra) W) (a : Nat) :
    fsemA A 1 W [] [] (flag a) ↔ W.val a 0 = «true» := by
  simp [flag, fsemA, Tm.eval, anchor_ref h]

theorem anchor_coupled {A rs ps extra W} (h : AdmissibleA A (anchorIn rs ps extra) W)
    (k : Nat) (hk : k = 1 ∨ k = 2) : W.val (eA k) 0 = W.ex k := by
  have hc := h.cons (iff (flag (eA k)) (.exists_ k)) (by
    rcases hk with rfl | rfl <;> simp [anchorIn, couplings])
  have hr := anchor_ref h
  simp only [anchorIn, iff, imp, flag, fsemA, Tm.eval, hr] at hc
  cases h1 : W.val (eA k) 0 <;> cases h2 : W.ex k <;> simp_all

theorem one_policy_both_polarities {A rs ps extra W} (h : AdmissibleA A (anchorIn rs ps extra) W)
    (s k : Nat) (hk : k = 1 ∨ k = 2) (v : Bool) :
    (reportHolds W ⟨s, 0, eA k, v⟩ .strict ↔ W.ex k = v) ∧
    (reportHolds W ⟨s, 0, eA k, v⟩ .ifDenotes ↔ W.ex k = v) := by
  have hr := anchor_ref h
  have hc := anchor_coupled h k hk
  simp [reportHolds, hr, hc]

/-! ### A report that concerns one of two absent candidates -/

/-- Source 5 (strict): "the item this report concerns is absent". -/
def siteIn : InputA := anchorIn [⟨5, 0, dAbs, true⟩] [(5, .strict)] desigCons

/-- World with both candidates absent; the report concerns `k`. -/
def siteW (k : Nat) : World :=
  ⟨fun d => if d = 0 then some 0 else none, fun b => b == 0,
   fun a b => b == 0 && (a == cA k || a == dAbs)⟩

theorem siteW_adm (A : Atoms) (k : Nat) (hk : k = 1 ∨ k = 2) : AdmissibleA A siteIn (siteW k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d; by_cases hd : d = 0 <;> simp [siteIn, anchorIn, InputA.candOf, siteW, hd]
  · intro d b hd h
    simp [siteIn, anchorIn] at hd; subst hd
    simp [siteW] at h; subst h; rfl
  · intro c hc
    simp only [siteIn, anchorIn, couplings, desigCons, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hk with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, siteW, eA, cA, dAbs]
  · intro r hr
    simp [siteIn, anchorIn] at hr; subst hr
    rcases hk with rfl | rfl <;>
      simp [InputA.policyOf, reportHolds, siteW, dAbs, siteIn, anchorIn]

theorem designation_native (A : Atoms) :
    let q : Question := ⟨.tt, flag (cA 1)⟩
    AdmissibleA A siteIn (siteW 1) ∧ AdmissibleA A siteIn (siteW 2) ∧
    (siteW 1).ex 1 = false ∧ (siteW 1).ex 2 = false ∧
    (siteW 2).ex 1 = false ∧ (siteW 2).ex 2 = false ∧
    answerOfA A siteIn q (siteW 1) = .yes ∧ answerOfA A siteIn q (siteW 2) = .no := by
  refine ⟨siteW_adm A 1 (.inl rfl), siteW_adm A 2 (.inr rfl), rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [answerOfA, fsemA, flag, Tm.eval, siteW, cA, dAbs, siteIn, anchorIn]

/-- `siteIn` with the designation fixed to candidate `k` by one more constraint. -/
def fixedIn (k : Nat) : InputA :=
  anchorIn [⟨5, 0, dAbs, true⟩] [(5, .strict)] (desigCons ++ [flag (cA k)])

theorem correction_native (A : Atoms) (k : Nat) (hk : k = 1 ∨ k = 2) (W : World)
    (h : AdmissibleA A (fixedIn k) W) : W.ex k = «false» := by
  have hr := anchor_ref h
  have hrep := h.rep ⟨5, 0, dAbs, true⟩ (by simp [fixedIn, anchorIn])
  simp [fixedIn, anchorIn, InputA.policyOf, reportHolds, hr] at hrep
  have hfix := h.cons (flag (cA k)) (by simp [fixedIn, anchorIn])
  have hx := h.cons (.not (.and (flag (cA 1)) (flag (cA 2))))
    (by simp [fixedIn, anchorIn, desigCons])
  have hd := h.cons (iff (flag dAbs) (.or (.and (flag (cA 1)) (.not (.exists_ 1)))
                        (.and (flag (cA 2)) (.not (.exists_ 2)))))
    (by simp [fixedIn, anchorIn, desigCons])
  simp only [iff, imp, flag, fsemA, Tm.eval, hr, fixedIn, anchorIn] at hfix hx hd
  rcases hk with rfl | rfl <;> simp_all [cA, dAbs]

theorem correction_reopens (A : Atoms) :
    ∃ W, AdmissibleA A (fixedIn 2) W ∧ W.ex 1 = «true» := by
  refine ⟨⟨fun d => if d = 0 then some 0 else none, fun b => b == 0 || b == 1,
    fun a b => b == 0 && (a == cA 2 || a == dAbs || a == eA 1)⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · intro d; by_cases hd : d = 0 <;> simp [fixedIn, anchorIn, InputA.candOf, hd]
  · intro d b hd h
    simp [fixedIn, anchorIn] at hd; subst hd
    simp at h; subst h; rfl
  · intro c hc
    simp only [fixedIn, anchorIn, couplings, desigCons, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [iff, imp, flag, fsemA, Tm.eval, eA, cA, dAbs]
  · intro r hr
    simp [fixedIn, anchorIn] at hr; subst hr
    simp [InputA.policyOf, reportHolds, dAbs, fixedIn, anchorIn]

/-! ### A plan and an observation that disagree -/

/-- Plan source 1 and observer source 2, both `strict`. -/
def discIn : InputA :=
  anchorIn [⟨1, 0, sA 1, true⟩, ⟨2, 0, eA 1, false⟩] [(1, .strict), (2, .strict)] []

theorem discrepancy_native (A : Atoms) :
    (∀ W, AdmissibleA A discIn W → W.ex 1 = false ∧ W.val (sA 1) 0 = true) ∧
    ∃ W, AdmissibleA A discIn W := by
  refine ⟨fun W h => ?_, ?_⟩
  · have hr := anchor_ref h
    have hc := anchor_coupled h 1 (.inl rfl)
    have h1 := h.rep ⟨1, 0, sA 1, true⟩ (by simp [discIn, anchorIn])
    have h2 := h.rep ⟨2, 0, eA 1, false⟩ (by simp [discIn, anchorIn])
    simp [discIn, anchorIn, InputA.policyOf, reportHolds, hr] at h1 h2
    exact ⟨by rw [← hc]; exact h2, h1⟩
  · refine ⟨⟨fun d => if d = 0 then some 0 else none, fun b => b == 0,
      fun a b => b == 0 && a == sA 1⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro d; by_cases hd : d = 0 <;> simp [discIn, anchorIn, InputA.candOf, hd]
    · intro d b hd h
      simp [discIn, anchorIn] at hd; subst hd
      simp at h; subst h; rfl
    · intro c hc
      simp only [discIn, anchorIn, couplings, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [iff, imp, flag, fsemA, Tm.eval, eA, sA]
    · intro r hr
      simp [discIn, anchorIn] at hr
      rcases hr with rfl | rfl <;>
        simp [InputA.policyOf, reportHolds, sA, eA, discIn, anchorIn]

end Cascade.Reference.Designation.AnchorBearer
