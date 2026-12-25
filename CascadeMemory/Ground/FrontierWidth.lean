import Cascade.Cost
import Cascade.Reference.Search
import Mathlib

/-!
# The frontier search in terms of the width of an order

The width of an order of the variables is the largest number of variables a prefix must keep, because a constraint
outside the prefix still reads them or they are the output (`Cascade.Frontier.Problem.Needed`).  In an order of width
at most `w` the exact search counts at most `D ^ (w + 1)` operations, up to a factor linear in the problem, whether or
not the constraints form a cycle (`run_ops_le_width`).  Constraints around one cycle have an order of width at most
two besides the output (`needed_cycle`).
-/

set_option autoImplicit false

namespace Cascade.Frontier.Problem
open Cascade G

variable {pb : Problem} {D w : ℕ}

theorem mem_nextF_needed {pos : GV → ℕ} (hp : pb.PosOK pos (slowLast pb pos)) {P rest F : List GV} {v u : GV}
    (hs : pb.vars = (P ++ [v]) ++ rest) (hF : ∀ u ∈ F, u ∈ P) (hu : u ∈ pb.nextF (slowLast pb pos) P.length v F) :
    pb.Needed (P ++ [v]) u := by
  simp only [nextF, List.mem_filter, List.mem_append, List.mem_singleton, Bool.or_eq_true, decide_eq_true_eq] at hu
  obtain ⟨h, hu⟩ := hu
  refine ⟨by simpa using h.imp_left (hF u), hu.imp_right fun hu => ?_⟩
  have hne : ((pb.cs.filter fun c => c.vars.contains u).map (maxPos pos)) ≠ [] := fun e => by
    rw [slowLast, e, maxL] at hu
    omega
  obtain ⟨c, hc, e⟩ := List.mem_map.1 (maxL_mem hne)
  simp only [List.mem_filter, List.contains_iff_mem] at hc
  obtain ⟨u', hu', e'⟩ := List.mem_map.1 (maxL_mem (l := c.vars.map pos) (by
    simpa using List.ne_nil_of_mem hc.2))
  refine ⟨c, hc.1, hc.2, u', hu', fun hm => ?_⟩
  have := (hp.mem_prefix_iff hs (hp.cover c hc.1 u' hu')).1 hm
  rw [slowLast, ← e, maxPos, ← e'] at hu
  simp at this
  omega

theorem costBound_le {pos : GV → ℕ} (hp : pb.PosOK pos (slowLast pb pos)) (hD : 1 ≤ D)
    (hdom : ∀ u ∈ pb.vars, (pb.dom u).length ≤ D) (hw : ∀ i, {u | pb.Needed (pb.vars.take i) u}.ncard ≤ w) :
    ∀ (rest P F : List GV) (pend : List (G × ℕ)), pb.vars = P ++ rest → F.Nodup → (∀ u ∈ F, pb.Needed P u) →
      pb.costBound (slowLast pb pos) P.length pend rest F ≤
        D ^ (w + 1) * ((w + 2) * rest.length + (pend.map fun p => p.1.size).sum) + rest.length + pend.length
  | [], P, F, pend, _, _, _ => by simp [costBound]
  | v :: rest, P, F, pend, hs, hnd, hF => by
    have len {P rest F : List GV} (hs : pb.vars = P ++ rest) (hnd : F.Nodup) (hF : ∀ u ∈ F, pb.Needed P u) :
        F.length ≤ w := by
      classical
      have := hw P.length
      rw [hs, List.take_left] at this
      rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
      have fin : {u | pb.Needed P u}.Finite := (List.finite_toSet P).subset fun u hu => hu.1
      exact (Set.ncard_le_ncard (fun u hu => hF u (by simpa using hu)) fin).trans this
    have hs' : pb.vars = (P ++ [v]) ++ rest := by simp [hs]
    have hv : v ∉ F := fun h => by
      have := hs ▸ hp.nodup
      exact (List.nodup_append.1 this).2.2 v (hF v h).1 v List.mem_cons_self rfl
    have hF' u (hu : u ∈ pb.nextF (slowLast pb pos) P.length v F) := mem_nextF_needed hp hs' (fun u h => (hF u h).1) hu
    have hnd' : (pb.nextF (slowLast pb pos) P.length v F).Nodup :=
      (List.nodup_append.2 ⟨hnd, List.nodup_singleton v, by simpa using fun a h (e : a = v) => hv (e ▸ h)⟩).filter _
    have ih := costBound_le hp hD hdom hw rest (P ++ [v]) _ (dueLater P.length pend) hs' hnd' hF'
    rw [List.length_append, List.length_singleton] at ih
    have h1 : pb.prodDom F * (pb.dom v).length ≤ D ^ (w + 1) := by
      rw [pow_succ]
      refine Nat.mul_le_mul ?_ (hdom v (by simp [hs]))
      calc pb.prodDom F ≤ D ^ F.length := by
            simpa [prodDom] using List.prod_le_pow_card (F.map fun u => (pb.dom u).length) D (by
              simpa using fun u hu => hdom u (by simp [hs, (hF u hu).1]))
        _ ≤ _ := Nat.pow_le_pow_right hD (len hs hnd hF)
    have h2 := len hs' hnd' hF'
    have e : dueNow P.length pend ++ dueLater P.length pend = pend := List.takeWhile_append_dropWhile
    have h3 : ((dueG P.length pend).map size).sum ≤ ((dueNow P.length pend).map fun p => p.1.size).sum := by
      rw [dueG, List.map_map]
      exact ((List.filter_sublist).map _).sum_le_sum (by simp)
    have e1 := congrArg (fun l => (l.map fun p : G × ℕ => p.1.size).sum) e
    have e2 := congrArg List.length e
    simp only [List.map_append, List.sum_append, List.length_append] at e1 e2
    simp only [costBound, List.length_cons]
    have h4 := Nat.mul_le_mul h1 (show 2 + ((dueG P.length pend).map size).sum +
      (pb.nextF (slowLast pb pos) P.length v F).length ≤
        w + 2 + ((dueNow P.length pend).map fun p => p.1.size).sum by omega)
    rw [← e1, ← e2]
    nlinarith

theorem run_ops_le_width (hnd : pb.vars.Nodup) (hcov : ∀ c ∈ pb.cs, ∀ u ∈ c.vars, u ∈ pb.vars) (hD : 1 ≤ D)
    (hdom : ∀ u ∈ pb.vars, (pb.dom u).length ≤ D) (hw : ∀ i, {u | pb.Needed (pb.vars.take i) u}.ncard ≤ w) :
    ∃ F S ops mx, pb.run (slowPos pb.vars) (slowLast pb (slowPos pb.vars)) none = .done F S ops mx ∧
      ops ≤ D ^ (w + 1) * ((w + 2) * pb.vars.length + (pb.cs.map size).sum) + pb.vars.length + pb.cs.length := by
  have hp : pb.PosOK (slowPos pb.vars) (slowLast pb (slowPos pb.vars)) :=
    posOK_slow pb.vars hnd pb.cs pb.dom pb.out hcov
  obtain ⟨F, S, ops, mx, h⟩ := pb.loop_done (slowLast pb (slowPos pb.vars)) 0
    (pb.sortedAnnot (slowPos pb.vars)) pb.vars [] (if pb.closedOK then [[]] else []) 0 1
  refine ⟨F, S, ops, mx, h, (pb.run_ops_le hp h).trans ?_⟩
  have := costBound_le hp hD hdom hw pb.vars [] [] (pb.sortedAnnot (slowPos pb.vars)) rfl List.nodup_nil (by simp)
  have perm : (pb.sortedAnnot (slowPos pb.vars)).Perm (pb.annotate (slowPos pb.vars)) := List.mergeSort_perm _ _
  rw [(perm.map _).sum_eq, perm.length_eq] at this
  simpa [annotate, Function.comp_def] using this

theorem needed_cycle {n : ℕ} {v : ℕ → GV} (hnd : pb.vars.Nodup) (hv : pb.vars = (List.range n).map v)
    (hc : ∀ c ∈ pb.cs, ∃ j < n, ∀ u ∈ c.vars, u = v j ∨ u = v ((j + 1) % n)) {i : ℕ} {u : GV}
    (hu : pb.Needed (pb.vars.take i) u) : pb.out u = true ∨ u = v 0 ∨ u = v (i - 1) := by
  obtain ⟨hm, h | ⟨c, hcs, huc, u', hu', hn⟩⟩ := hu
  · exact .inl h
  right
  have mem {j} (hj : j < n) : v j ∈ pb.vars.take i ↔ j < i := by
    rw [hv, ← List.map_take, List.take_range, List.mem_map]
    constructor
    · rintro ⟨j', h, e⟩
      rw [List.mem_range, lt_min_iff] at h
      rw [hv, List.nodup_map_iff_inj_on List.nodup_range] at hnd
      exact hnd _ (by simp [h.2]) _ (by simp [hj]) e ▸ h.1
    · exact fun h => ⟨j, by simp [h, hj], rfl⟩
  obtain ⟨j, hj, h⟩ := hc c hcs
  have hj' : (j + 1) % n < n := Nat.mod_lt _ (by omega)
  have hlast : (j + 1) % n = j + 1 ∨ (j + 1) % n = 0 := by
    rcases Nat.lt_or_ge (j + 1) n with h | h
    · exact .inl (Nat.mod_eq_of_lt h)
    · exact .inr (by rw [show j + 1 = n by omega, Nat.mod_self])
  rcases h u huc with rfl | rfl <;> rcases h u' hu' with rfl | rfl <;> simp only [mem hj, mem hj'] at hm hn
  · omega
  · exact .inr (by congr 1; omega)
  · exact .inl (by congr 1; omega)
  · omega

end Cascade.Frontier.Problem
