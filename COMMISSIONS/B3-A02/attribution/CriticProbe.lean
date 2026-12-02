import Cascade.Reference

/-!
# Critic probe for B3-A02: an anchor-bearer native rival

Independent critic's counter-encoding.  Nothing here is adopted; it only imports locked N-r2.

The candidate's result-4 rival carries an existence claim on a *per-candidate description*, so a
report about an absent candidate must ride on a description that fails to denote, and the
`ifDenotes`/`strict` polarity asymmetry follows.  This probe carries every existence, intention and
designation claim instead on **one existing anchor bearer** (the site, or the inquiry), as
attribute flags, coupled to native existence by one standing biconditional per candidate:

* `eA k`  — flag "candidate k exists", constraint `eA k ↔ exists_ k`;
* `sA k`  — flag "the plan calls for k" (no coupling: the candidate's `spec` coordinate);
* `cA k`  — flag "the report concerns k" (the candidate's `desig` coordinate);
* `dAbs`  — flag "the item the report concerns is absent", constraint
  `dAbs ↔ (cA 1 ∧ ¬ exists_ 1) ∨ (cA 2 ∧ ¬ exists_ 2)`.

All claims are ordinary N-r2 reports on description 0, each with its own source and policy.
-/

namespace CascadeResearch.AttributionCritic

open Cascade Cascade.Reference

def eA (k : Nat) : Nat := 100 + k
def sA (k : Nat) : Nat := 200 + k
def cA (k : Nat) : Nat := 300 + k
def dAbs : Nat := 400

def flag (a : Nat) : Fml := .attrIs a (.d 0) true
def iff (p q : Fml) : Fml := .and (.or (.not p) q) (.or (.not q) p)

/-- Standing per-candidate couplings (not per claim). -/
def couplings : List Fml := [iff (flag (eA 1)) (.exists_ 1), iff (flag (eA 2)) (.exists_ 2)]

/-- Designation among absent-or-present candidates, as flags on the anchor. -/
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
    fsemA A 1 W [] [] (flag a) ↔ W.val a 0 = true := by
  simp [flag, fsemA, Tm.eval, anchor_ref h]

theorem anchor_coupled {A rs ps extra W} (h : AdmissibleA A (anchorIn rs ps extra) W)
    (k : Nat) (hk : k = 1 ∨ k = 2) : W.val (eA k) 0 = W.ex k := by
  have hc := h.cons (iff (flag (eA k)) (.exists_ k)) (by
    rcases hk with rfl | rfl <;> simp [anchorIn, couplings])
  have hr := anchor_ref h
  simp only [anchorIn, iff, flag, fsemA, Tm.eval, hr] at hc
  cases h1 : W.val (eA k) 0 <;> cases h2 : W.ex k <;> simp_all

/-- **Mixed polarity under one policy.**  On every admitted world of the anchor encoding, an
existence report of either value has exactly its intended effect under `strict` (and equally
under `ifDenotes`).  No source splitting and no polarity translation are needed. -/
theorem one_policy_both_polarities {A rs ps extra W} (h : AdmissibleA A (anchorIn rs ps extra) W)
    (s k : Nat) (hk : k = 1 ∨ k = 2) (v : Bool) :
    (reportHolds W ⟨s, 0, eA k, v⟩ .strict ↔ W.ex k = v) ∧
    (reportHolds W ⟨s, 0, eA k, v⟩ .ifDenotes ↔ W.ex k = v) := by
  have hr := anchor_ref h
  have hc := anchor_coupled h k hk
  simp [reportHolds, hr, hc]

/-! ### The site example, natively: uncertain designation among absent candidates -/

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
      simp [iff, flag, fsemA, Tm.eval, siteW, eA, cA, dAbs]
  · intro r hr
    simp [siteIn, anchorIn] at hr; subst hr
    rcases hk with rfl | rfl <;>
      simp [InputA.policyOf, reportHolds, siteW, dAbs, siteIn, anchorIn]

/-- **Designation is natively answerable.**  On one N-r2 input, two admitted worlds have both
candidates absent and give opposite *native* answers to "does the report concern candidate 1?".
This is the content of the candidate's `designation_separates`, but inside N-r2's own
admissibility and `answerOfA`, not as a coordinate the native projection forgets. -/
theorem designation_native (A : Atoms) :
    let q : Question := ⟨.tt, flag (cA 1)⟩
    AdmissibleA A siteIn (siteW 1) ∧ AdmissibleA A siteIn (siteW 2) ∧
    (siteW 1).ex 1 = false ∧ (siteW 1).ex 2 = false ∧
    (siteW 2).ex 1 = false ∧ (siteW 2).ex 2 = false ∧
    answerOfA A siteIn q (siteW 1) = .yes ∧ answerOfA A siteIn q (siteW 2) = .no := by
  refine ⟨siteW_adm A 1 (.inl rfl), siteW_adm A 2 (.inr rfl), rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp [answerOfA, fsemA, flag, Tm.eval, siteW, cA, dAbs, siteIn, anchorIn]

/-- **Reference correction is one constraint edit.**  Fix designation to `k` by one constraint;
the strict absence report then forces candidate `k` absent on every admitted world.  Correcting
from 1 to 2 replaces only the designation constraint `flag (cA 1)` by `flag (cA 2)`; reports,
sources, policies and the per-candidate couplings are untouched, so nothing is stale. -/
def fixedIn (k : Nat) : InputA :=
  anchorIn [⟨5, 0, dAbs, true⟩] [(5, .strict)] (desigCons ++ [flag (cA k)])

theorem correction_native (A : Atoms) (k : Nat) (hk : k = 1 ∨ k = 2) (W : World)
    (h : AdmissibleA A (fixedIn k) W) : W.ex k = false := by
  have hr := anchor_ref h
  have hrep := h.rep ⟨5, 0, dAbs, true⟩ (by simp [fixedIn, anchorIn])
  simp [fixedIn, anchorIn, InputA.policyOf, reportHolds, hr] at hrep
  have hfix := h.cons (flag (cA k)) (by simp [fixedIn, anchorIn])
  have hx := h.cons (.not (.and (flag (cA 1)) (flag (cA 2))))
    (by simp [fixedIn, anchorIn, desigCons])
  have hd := h.cons (iff (flag dAbs) (.or (.and (flag (cA 1)) (.not (.exists_ 1)))
                        (.and (flag (cA 2)) (.not (.exists_ 2)))))
    (by simp [fixedIn, anchorIn, desigCons])
  simp only [iff, flag, fsemA, Tm.eval, hr, fixedIn, anchorIn] at hfix hx hd
  rcases hk with rfl | rfl <;> simp_all [cA, dAbs]

/-- The other candidate stays open after correction (witness for k = 2: candidate 1 present). -/
theorem correction_reopens (A : Atoms) :
    ∃ W, AdmissibleA A (fixedIn 2) W ∧ W.ex 1 = true := by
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
      simp [iff, flag, fsemA, Tm.eval, eA, cA, dAbs]
  · intro r hr
    simp [fixedIn, anchorIn] at hr; subst hr
    simp [InputA.policyOf, reportHolds, dAbs, fixedIn, anchorIn]

/-! ### The coherent discrepancy, natively and nonempty -/

/-- Plan source 1 and observer source 2, both `strict`. -/
def discIn : InputA :=
  anchorIn [⟨1, 0, sA 1, true⟩, ⟨2, 0, eA 1, false⟩] [(1, .strict), (2, .strict)] []

/-- **Intended content about an absent candidate is native and answerable.**  Every admitted
world makes candidate 1 absent and "called for", and some world is admitted.  The plan's source
need not be demoted to `record`. -/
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
      rcases hc with rfl | rfl <;> simp [iff, flag, fsemA, Tm.eval, eA, sA]
    · intro r hr
      simp [discIn, anchorIn] at hr
      rcases hr with rfl | rfl <;>
        simp [InputA.policyOf, reportHolds, sA, eA, discIn, anchorIn]

end CascadeResearch.AttributionCritic
