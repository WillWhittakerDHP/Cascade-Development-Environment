import CascadeMemory.Standin.SummaryRounds
import Combined.Counted

/-!
# The work of building a port summary

Counted constructions of the two port summaries: of a known interior (`summaryC`, equal to `Combined.summary`) and of
an unknown one (`summarizeGC`, equal to `summarizeG`).  For each pair, each tests only bounds up to `min ℓ n`, for `n`
slots, computing the layers or the cone afresh for each bound, so its work is bounded by a polynomial in the slots,
ports and declared edges that does not mention the bound `ℓ` (`summaryC_work_le`, `summarizeGC_work_le`).  Charges are
those of `Ops.Costed`: a membership test in a list is charged its length, or a bound on it.
-/

set_option autoImplicit false

namespace Cascade.Standin.Summary
open Prep Reduce Combined Ops Costed

variable {n : ℕ}

/-- `Combined.firstIdx` with a counted predicate, which is not evaluated after the first success. -/
def firstIdxC (p : ℕ → Costed Bool) : ℕ → Costed (Option ℕ)
  | 0 => ⟨none, 1⟩
  | N + 1 =>
    let r := firstIdxC p N
    match r.val with
    | some k => ⟨some k, r.work + 1⟩
    | none => ⟨if (p N).val then some N else none, r.work + (p N).work + 1⟩

theorem firstIdxC_val (p : ℕ → Costed Bool) (N : ℕ) : (firstIdxC p N).val = firstIdx (fun k => (p k).val) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [firstIdxC, firstIdx, ← ih]; cases (firstIdxC p N).val <;> rfl

theorem firstIdxC_work_le {p : ℕ → Costed Bool} {c N : ℕ} (h : ∀ k < N, (p k).work ≤ c) :
    (firstIdxC p N).work ≤ N * (c + 1) + 1 := by
  induction N with
  | zero => simp [firstIdxC]
  | succ N ih =>
    have := ih fun k hk => h k (by omega)
    have := h N (by omega)
    simp only [firstIdxC, Nat.succ_mul]
    split <;> dsimp only <;> omega

/-! ## A known interior -/

section Known
variable (n) (es : List GEdge) (hid : ℕ → Bool)

/-- The slots one edge away from a slot of `X`. -/
def succsC (X : List ℕ) : Costed (List ℕ) :=
  filterC (fun b => anyC (fun e => ⟨e.dst == b && X.contains e.src, X.length + 1⟩) es) (List.range n)

/-- The slots `k` edges away from `p` by a walk whose intermediate slots are hidden. -/
def hlayC (p : ℕ) : ℕ → Costed (List ℕ)
  | 0 => ⟨[], 1⟩
  | 1 => succsC n es [p]
  | k + 2 =>
    let r := hlayC p (k + 1)
    let f := filterC (fun b => ⟨hid b, 1⟩) r.val
    let s := succsC n es f.val
    ⟨s.val, r.work + f.work + s.work⟩

/-- The entry of one pair of slots, empty unless both are visible. -/
def pairC (ℓ : ℕ) (x : ℕ × ℕ) : Costed (List (ℕ × ℕ × ℕ)) :=
  if hid x.1 = false ∧ hid x.2 = false then
    let d := firstIdxC (fun k => let r := hlayC n es hid x.1 k
      ⟨decide (1 ≤ k) && r.val.contains x.2, r.work + n + 1⟩) (min ℓ n + 1)
    ⟨(d.val.map fun w => (x.1, x.2, w)).toList, d.work + 1⟩
  else ⟨[], 1⟩

/-- The summary of a known interior. -/
def summaryC (ℓ : ℕ) : Costed (List (ℕ × ℕ × ℕ)) :=
  let r := mapC (pairC n es hid ℓ) (List.range n ×ˢ List.range n)
  ⟨r.val.flatten, r.work + n * n⟩

theorem succsC_val (X : List ℕ) : (succsC n es X).val = succs n es X := by simp [succsC, succs]

theorem hlayC_val (p : ℕ) : ∀ k, (hlayC n es hid p k).val = hlay n es hid p k
  | 0 => rfl
  | 1 => succsC_val n es _
  | k + 2 => by simp [hlayC, hlay, succsC_val, hlayC_val p (k + 1)]

theorem summaryC_val (ℓ : ℕ) : (summaryC n es hid ℓ).val = summary n es hid ℓ := by
  rw [← summary_min]
  simp only [summaryC, mapC_val, summary, hdist, ← List.flatMap_def, SProd.sprod, List.product, List.flatMap_assoc,
    List.flatMap_map]
  congr! 4 with p q
  simp only [pairC, firstIdxC_val, hlayC_val]
  split_ifs
  · dsimp only; split <;> rename_i h <;> rw [h] <;> rfl
  · rfl

theorem succsC_work_le {X : List ℕ} (hX : X.length ≤ n + 1) :
    (succsC n es X).work ≤ n * (es.length * (n + 3) + 2) + 1 := by
  refine (filterC_work_le _ (es.length * (n + 3) + 1) _ fun b _ => ?_).trans (by simp)
  exact anyC_work_le _ (n + 2) _ fun e _ => by simpa using hX

theorem hlayC_work_le (p k : ℕ) :
    (hlayC n es hid p k).work ≤ k * (n * (es.length * (n + 3) + 4) + 2) + 1 := by
  have hl k : (hlay n es hid p k).length ≤ n := by
    rcases k with _ | _ | k
    · simp [hlay]
    all_goals exact (List.length_filter_le _ _).trans (by simp)
  induction k using Nat.twoStepInduction with
  | zero => simp [hlayC]
  | one => exact (succsC_work_le n es (by simp)).trans (by nlinarith)
  | more k _ ih =>
    have hf : (filterC (fun b => (⟨hid b, 1⟩ : Costed Bool)) (hlayC n es hid p (k + 1)).val).work ≤ n * 2 + 1 :=
      (filterC_work_le _ 1 _ fun _ _ => le_rfl).trans (by rw [hlayC_val]; have := hl (k + 1); omega)
    have hs := succsC_work_le n es
      (X := (filterC (fun b => (⟨hid b, 1⟩ : Costed Bool)) (hlayC n es hid p (k + 1)).val).val)
      (by rw [filterC_val, hlayC_val]; exact (List.length_filter_le _ _).trans ((hl _).trans (by omega)))
    simp only [hlayC, work_mk]
    nlinarith

theorem summaryC_work_le (ℓ : ℕ) : (summaryC n es hid ℓ).work ≤
    n * n * ((n + 1) * (n * (n * (es.length * (n + 3) + 4) + 2) + n + 3) + 4) + 1 := by
  have := mapC_work_le (pairC n es hid ℓ) ((n + 1) * (n * (n * (es.length * (n + 3) + 4) + 2) + n + 3) + 2)
    (List.range n ×ˢ List.range n) fun x _ => by
      rw [pairC]
      split_ifs
      · refine Nat.succ_le_succ ((firstIdxC_work_le (c := n * (n * (es.length * (n + 3) + 4) + 2) + n + 2)
          fun k hk => ?_).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))))
        have := hlayC_work_le n es hid x.1 k
        have : k * (n * (es.length * (n + 3) + 4) + 2) ≤ n * (n * (es.length * (n + 3) + 4) + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only; omega
      · simp
  simp only [List.length_product, List.length_range] at this
  simp only [summaryC, work_mk]
  nlinarith

end Known

/-! ## An unknown interior -/

/-- The least bound with a route, by counted cones. -/
def thrC (es : List GEdge) (s t : Fin n) (ℓ : ℕ) : Costed (Option ℕ) :=
  firstIdxC (fun k => let r := tconeLC n es [s] [t] k; ⟨!r.val.isEmpty, r.work + 1⟩) (min ℓ n + 1)

theorem thrC_val (es : List GEdge) (s t : Fin n) (ℓ : ℕ) : (thrC es s t ℓ).val = thr es s t ℓ := by
  rw [← thr_min]; simp only [thrC, firstIdxC_val, tconeLC_eq]; rfl

/-- A bound on the work of one threshold over `n` slots and `m` edges. -/
def thrWork (n m : ℕ) : ℕ := (n + 1) * (2 * n * (3 * n + 4 * m + 5) + 4 * n + 7 * m + 14) + 1

theorem thrC_work_le {es : List GEdge} {m : ℕ} (hm : es.length ≤ m) (s t : Fin n) (ℓ : ℕ) :
    (thrC es s t ℓ).work ≤ thrWork n m := by
  refine (firstIdxC_work_le (c := 2 * n * (3 * n + 4 * m + 5) + 4 * n + 7 * m + 13) fun k _ => ?_).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega)))
  have h := tconeLC_work_le n es [s] [t] k
  have : min (k - 1) n * (3 * n + 4 * es.length + 5) ≤ n * (3 * n + 4 * m + 5) := Nat.mul_le_mul (by omega) (by omega)
  simp only [List.length_singleton] at h
  simp only [mul_assoc]
  omega

/-- The guarded entry of one pair of ports, from the known edges and the upper edge list `hi`. -/
def gentryC (p : Standin n) (hi : List GEdge) (ℓ : ℕ) (x : Fin n × Fin n) : Costed ((Fin n × Fin n) × GEntry) :=
  if p.endpointsPresent [x.1] [x.2] then
    let lo := thrC p.known x.1 x.2 ℓ
    let up := thrC hi x.1 x.2 ℓ
    ⟨(x, .thresholds lo.val up.val), 2 * p.presentLo.length + lo.work + up.work⟩
  else ⟨(x, .declined), 2 * p.presentLo.length⟩

/-- The guarded summary of an unknown interior, with its two checks and its upper edge list counted. -/
def summarizeGC (p : Standin n) (ℓ : ℕ) : Costed (GSummary n) :=
  let c := 2 * p.upSlots.length + p.excluded.length + 1
  let g := anyC (fun e : GEdge => ⟨!decide (e.gate = .always), 1⟩) (p.known ++ p.possible)
  let o := anyC (fun e => ⟨!p.edgeOK e, c⟩) p.known
  let hi := filterC (fun e => ⟨p.edgeOK e, c⟩) (p.known ++ p.possible)
  let r := mapC (gentryC p hi.val ℓ) (p.ports ×ˢ p.ports)
  if g.val then ⟨.gated, g.work⟩
  else if o.val then ⟨.inconsistent, g.work + o.work⟩
  else ⟨.ok r.val, g.work + o.work + hi.work + r.work + p.ports.length ^ 2⟩

theorem summarizeGC_val (p : Standin n) (ℓ : ℕ) : (summarizeGC p ℓ).val = summarizeG p ℓ := by
  have h1 : (p.known ++ p.possible).any (fun e => !decide (e.gate = .always)) = !p.ungated := by
    simp [Standin.ungated, List.any_eq_not_all_not]
  have h2 : p.known.any (fun e => !p.edgeOK e) = !p.loOK := by simp [Standin.loOK, List.any_eq_not_all_not]
  have h3 x : (gentryC p p.hiN ℓ x).val = (x, gentry p x.1 x.2 ℓ) := by
    simp only [gentryC, gentry, entry]; split_ifs <;> simp only [thrC_val]
  simp only [summarizeGC, summarizeG, anyC_val, filterC_val, mapC_val, h1, h2]
  split_ifs
  · rfl
  · rfl
  · refine congrArg GSummary.ok ((List.map_congr_left fun x _ => h3 x).trans ?_)
    simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]

theorem summarizeGC_work_le (p : Standin n) (ℓ : ℕ) : (summarizeGC p ℓ).work ≤
    2 * (p.known.length + p.possible.length) * (2 * p.upSlots.length + p.excluded.length + 3) + 4 +
      p.ports.length ^ 2 * (2 * thrWork n (p.known.length + p.possible.length) + 2 * p.presentLo.length + 2) := by
  generalize hm : p.known.length + p.possible.length = m
  generalize hc : 2 * p.upSlots.length + p.excluded.length + 1 = c
  have hk : p.known.length ≤ m := by omega
  have hl : (p.known ++ p.possible).length = m := List.length_append.trans hm
  have hg := anyC_work_le (fun e : GEdge => (⟨!decide (e.gate = .always), 1⟩ : Costed Bool)) 1
    (p.known ++ p.possible) fun _ _ => le_rfl
  have ho := (anyC_work_le (fun e => (⟨!p.edgeOK e, c⟩ : Costed Bool)) c p.known fun _ _ => le_rfl).trans
    (Nat.succ_le_succ (Nat.mul_le_mul_right _ hk))
  have hh := filterC_work_le (fun e => (⟨p.edgeOK e, c⟩ : Costed Bool)) c (p.known ++ p.possible) fun _ _ => le_rfl
  have hr := mapC_work_le (gentryC p p.hiN ℓ) (2 * thrWork n m + 2 * p.presentLo.length) (p.ports ×ˢ p.ports)
    fun x _ => by
      have h1 := thrC_work_le hk x.1 x.2 ℓ
      have h2 := thrC_work_le (es := p.hiN) (hl ▸ List.length_filter_le _ _) x.1 x.2 ℓ
      rw [gentryC]; split_ifs <;> dsimp only <;> omega
  rw [List.length_product, ← sq] at hr
  rw [hl] at hg hh
  have hhi : (filterC (fun e => (⟨p.edgeOK e, c⟩ : Costed Bool)) (p.known ++ p.possible)).val = p.hiN := filterC_val _ _
  simp only [summarizeGC, hc, hhi]
  rw [show 2 * p.upSlots.length + p.excluded.length + 3 = c + 2 by omega]
  split_ifs <;> dsimp only <;> nlinarith

end Cascade.Standin.Summary
