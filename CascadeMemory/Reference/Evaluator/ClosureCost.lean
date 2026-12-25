import Cascade.EndToEndCost
import Inquiry.Closure
import CascadeMemory.Inquiry.Wanted

/-!
# Counted work of the closure procedure

A verdict of `Inquiry.closureRunW` is reached with at most `closureBound I q` counted operations
(`closureRunW_ops_le`), the counterpart of `Cascade.Reference.runPolar_ops_le`.  The bound is computed from the input
and the question alone and depends on the variable orders used.  Neither procedure counts its grounding, nor the
closure its fixing of variables, so the bound is about the searches only.
-/

set_option autoImplicit false

namespace Cascade.Reference.ClosureCost
open Cascade G Frontier Frontier.Problem _root_.Inquiry

/-- `Cascade.Frontier.Problem.costBound` for the order in which `Inquiry.solveBlock` searches a block. -/
def blockBound (dom : GV → List ℕ) (cs : List G) (need pref : List GV) (keep out : GV → Bool) : ℕ :=
  let vs := nubFast pref
  let pb := blockProblem dom cs vs out
  let pmap := posMap vs
  let pos : GV → ℕ := fun u => pmap.getD u 0
  let lmap := lastMap (pb.annotate pos)
  let last : GV → ℕ := fun u => lmap.getD u 0
  if fastOK pb need pos last && vs.all keep then pb.costBound last 0 (pb.sortedAnnot pos) pb.vars []
  else
    let vs' := need.dedup
    let pb' := blockProblem dom cs vs' out
    pb'.costBound (slowLast pb' (slowPos vs')) 0 (pb'.sortedAnnot (slowPos vs')) pb'.vars []

theorem solveBlock_ops_le {dom : GV → List ℕ} {cs : List G} {need pref : List GV} {keep out : GV → Bool}
    {b : Option ℕ} (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ need) {F S ops mx}
    (h : solveBlock dom cs need pref keep out b = .done F S ops mx) : ops ≤ blockBound dom cs need pref keep out := by
  unfold solveBlock at h
  unfold blockBound
  simp only at h ⊢
  split at h <;> rename_i hf
  · rw [if_pos hf]
    exact run_ops_le _ (posOK_of_fastOK (Bool.and_eq_true_iff.1 hf).1 hcov) h
  · rw [if_neg hf]
    exact run_ops_le _ (posOK_slow _ (List.nodup_dedup _) _ _ _ fun c hc u hu => List.mem_dedup.2 (hcov c hc u hu)) h

/-- The bounds of the two searches of the closure, of the answer block and of the rest, added. -/
def closureBound (I : Input) (q : Question) : ℕ :=
  let σ := (certifiedFixing (I.constraintsG2 q)).1
  let cs := reduceG σ (I.constraintsG2 q)
  let P := partOf cs
  let block (Q : GV → Bool) (cs' : List G) (start : List GV) :=
    let need := (varsOf I cs).filter Q
    blockBound (fastDom I) cs' need (blockOrder cs' start need) fun u => Q u && (σ u).isNone
  block P (cs.filter (inside P)) [.ans] (· == .ans) + block (!P ·) (cs.filter (!inside P ·)) [] fun _ => false

theorem closureRunW_ops_le {I : Input} {q : Question} {b w : Option ℕ} {v : Verdict}
    (h : (closureRunW I q b w).1 = .verdict v) : (closureRunW I q b w).2 ≤ closureBound I q := by
  unfold closureRunW at h ⊢
  rw [constraintsFast_eq] at h ⊢
  unfold closureBound
  set σ := (certifiedFixing (I.constraintsG2 q)).1
  set cs := reduceG σ (I.constraintsG2 q)
  change (closureCoreW σ cs (partOf cs) (varsOf I cs) (fastDom I) b w).1 = _ at h
  change (closureCoreW σ cs (partOf cs) (varsOf I cs) (fastDom I) b w).2.1 +
    (closureCoreW σ cs (partOf cs) (varsOf I cs) (fastDom I) b w).2.2.1 ≤ _
  have hV c (hc : c ∈ cs) u (hu : u ∈ c.vars) : u ∈ varsOf I cs :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hu⟩))
  have hA : ∀ c ∈ cs.filter (inside (partOf cs)), ∀ u ∈ c.vars, u ∈ (varsOf I cs).filter (partOf cs) := by
    intro c hc u hu
    obtain ⟨hc, hi⟩ := List.mem_filter.1 hc
    exact List.mem_filter.2 ⟨hV c hc u hu, List.all_eq_true.1 hi u hu⟩
  have hR : ∀ c ∈ cs.filter (!inside (partOf cs) ·), ∀ u ∈ c.vars, u ∈ (varsOf I cs).filter (!partOf cs ·) := by
    intro c hc u hu
    obtain ⟨hc, hi⟩ := List.mem_filter.1 hc
    rcases (partOf_sep cs).1 c hc with h | h
    · simp [inside, List.all_eq_true.2 h] at hi
    · exact List.mem_filter.2 ⟨hV c hc u hu, by simp [h u hu]⟩
  unfold closureCoreW at h ⊢
  simp only at h ⊢
  split at h
  · simp at h
  · rename_i eA
    have h1 := solveBlock_ops_le hA (solveBlockW_done eA)
    split
    · exact (Nat.add_zero _).trans_le (h1.trans (Nat.le_add_right _ _))
    · rename_i hn
      rw [if_neg hn] at h
      split at h
      · simp at h
      · rename_i eR
        have h2 := solveBlock_ops_le hR (solveBlockW_done eR)
        split <;> exact Nat.add_le_add h1 h2

def closure_not_polynomial_in_reference : Cascade.Wanted :=
  ⟨¬ ∃ c : ℕ, ∀ (I : Input) (q : Question), I.checkWF = true → I.checkQ q = true → (∃ W, Admissible I W) →
    (closureRunW I q none none).2 ≤ ((runPolar I q none).2.ops + 2) ^ c⟩

end Cascade.Reference.ClosureCost
