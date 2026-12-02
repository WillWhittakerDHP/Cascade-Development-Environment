import Combined.Request

/-!
# Combined.Reach — capped positive-length gated reach

The reach stage `reachWithinC n src dst on es ℓ S` of the `Ops` evaluator marks every blob reachable
from a marked blob by a walk of `1 … ℓ` active edges (`reachWithinC_get`).  Its counted work is
linear in `ℓ`.  Under one fixed activity predicate (one fixed mask) the active-edge relation is an
ordinary finite relation whose targets lie below `n` (`StepRel`), so:

* `posReach_cap` — positive reach within `ℓ` steps equals positive reach within `min ℓ n` steps.
  The proof is the counting argument `stab_generic` applied to the **positive** layers
  `P k = {j | reached by a walk of 1 … k steps}`, whose successor is
  `P (k+1) = step(S) ∪ step(P k)` — not the reflexive closure.  Overlapping sources and targets,
  loops, `ℓ = 0`, `n = 0` and out-of-range endpoints keep the meaning `1 ≤ k ≤ ℓ`.
* `reachWithinC_cap` — the two **bitmaps are equal** (`reachWithinC_size`, `bm_ext`).
* `route_cap`, `routeG_cap` — `Ops.route` and the combined-cone route are unchanged when
  the reach stage runs `min ℓ n` rounds; hence `linkSem_iff_routeG_cap` (original request).
* `reachCapC_work_le`, `reachCapC_work_le_n` — work `≤ n + 3 + min ℓ n · (2n + 4 + |E|(c+3))`,
  with the uniform envelope `n + 3 + n · (…)` that does not mention `ℓ`.

This caps the **existential** positive-route computation.  It is not the support criterion of
`tcone`, whose combined threshold can reach `2n − 1` (`chainBack4_threshold`) and is not capped.
-/

namespace Combined
open Cascade Prep Reduce Ops Costed Inquiry Cascade.FinHigraph
open Classical

/-! ## Bitmap extensionality and size -/

theorem bm_ext {a b : BM} (hs : a.size = b.size) (h : ∀ j, bget a j = bget b j) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i
  simp only [bget, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

section Cap
variable (n : Nat) {α : Type} (src dst : α → Nat) (on : α → Costed Bool) (es : List α)

theorem iter_acc_size : ∀ (r : Nat) (p : BM × BM), p.2.size = n →
    (iterC (accStep n src dst on es) r p).val.2.size = n
  | 0, p, h => by rw [iterC_val_zero]; exact h
  | r + 1, p, h => by
    rw [iterC_val_succ]
    apply iter_acc_size r
    simp [accStep, bOrC_size]

theorem reachWithinC_size (ℓ : Nat) (S : BM) : (reachWithinC n src dst on es ℓ S).val.size = n := by
  simp only [reachWithinC, bEmptyC, val_mk]
  exact iter_acc_size n src dst on es ℓ _ (by simp)

/-! ## Positive layers -/

/-- Reached from a marked blob by a walk of `1 … k` active steps. -/
def PosReach (S : BM) (k j : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ k ∧ ∃ s, bget S s = true ∧ CWalk (StepRel n src dst on es) i s j

theorem posReach_lt {S : BM} {k j : Nat} (h : PosReach n src dst on es S k j) : j < n := by
  obtain ⟨i, hi, _, s, _, hw⟩ := h
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, _, hr⟩ := CWalk.unsnoc i' hw
  exact hr.1

theorem posReach_succ (S : BM) (k j : Nat) :
    PosReach n src dst on es S (k + 1) j ↔
      (∃ s, bget S s = true ∧ StepRel n src dst on es s j) ∨
        ∃ x, PosReach n src dst on es S k x ∧ StepRel n src dst on es x j := by
  constructor
  · rintro ⟨i, hi1, hi2, s, hs, hw⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, hw', hr⟩ := CWalk.unsnoc i' hw
    cases i' with
    | zero => cases hw'; exact Or.inl ⟨s, hs, hr⟩
    | succ i'' => exact Or.inr ⟨m, ⟨i'' + 1, by omega, by omega, s, hs, hw'⟩, hr⟩
  · rintro (⟨s, hs, hr⟩ | ⟨x, ⟨i, hi1, hi2, s, hs, hw⟩, hr⟩)
    · exact ⟨1, le_refl _, by omega, s, hs, CWalk.cons hr (CWalk.nil j)⟩
    · exact ⟨i + 1, by omega, by omega, s, hs, CWalk.snoc hr hw⟩

theorem posReach_mono {S : BM} {k k' j : Nat} (hk : k ≤ k') (h : PosReach n src dst on es S k j) :
    PosReach n src dst on es S k' j := by
  obtain ⟨i, h1, h2, rest⟩ := h
  exact ⟨i, h1, by omega, rest⟩

noncomputable def posLayer (S : BM) (k : Nat) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide (PosReach n src dst on es S k j.val))

noncomputable def posNext (S : BM) (X : List (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun j => decide ((∃ s, bget S s = true ∧ StepRel n src dst on es s j.val) ∨
    ∃ x ∈ X, StepRel n src dst on es x.val j.val))

theorem mem_posLayer (S : BM) (k : Nat) (j : Fin n) :
    j ∈ posLayer n src dst on es S k ↔ PosReach n src dst on es S k j.val := by
  simp [posLayer]

theorem posLayer_succ (S : BM) (k : Nat) :
    posLayer n src dst on es S (k + 1) = posNext n src dst on es S (posLayer n src dst on es S k) := by
  unfold posLayer posNext
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [posReach_succ]
  constructor
  · rintro (h | ⟨x, hx, hr⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨x, posReach_lt n src dst on es hx⟩, ?_, hr⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact hx
  · rintro (h | ⟨x, hx, hr⟩)
    · exact Or.inl h
    · simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
      exact Or.inr ⟨x.val, hx, hr⟩

theorem posNext_congr (S : BM) (A B : List (Fin n)) (h : ∀ a, a ∈ A ↔ a ∈ B) (a : Fin n) :
    a ∈ posNext n src dst on es S A ↔ a ∈ posNext n src dst on es S B := by
  unfold posNext
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro (h1 | ⟨x, hx, hr⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨x, (h x).mp hx, hr⟩
  · rintro (h1 | ⟨x, hx, hr⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨x, (h x).mpr hx, hr⟩

/-- **Positive reach is capped at `n` steps.** -/
theorem posReach_le_n {S : BM} {k j : Nat} (h : PosReach n src dst on es S k j) :
    PosReach n src dst on es S n j := by
  have hj := posReach_lt n src dst on es h
  have hm : (⟨j, hj⟩ : Fin n) ∈ posLayer n src dst on es S k := (mem_posLayer _ _ _ _ _ _ _ _).mpr h
  have := stab_generic (posLayer n src dst on es S) (posNext n src dst on es S)
    (posLayer_succ n src dst on es S) (posNext_congr n src dst on es S)
    (fun k a ha => (mem_posLayer _ _ _ _ _ _ _ _).mpr
      (posReach_mono n src dst on es (Nat.le_succ k) ((mem_posLayer _ _ _ _ _ _ _ _).mp ha)))
    k ⟨j, hj⟩ hm
  exact (mem_posLayer _ _ _ _ _ _ _ _).mp this

theorem posReach_cap (S : BM) (ℓ j : Nat) :
    PosReach n src dst on es S ℓ j ↔ PosReach n src dst on es S (min ℓ n) j := by
  constructor
  · intro h
    rcases Nat.le_total ℓ n with hl | hl
    · rwa [Nat.min_eq_left hl]
    · rw [Nat.min_eq_right hl]; exact posReach_le_n n src dst on es h
  · exact posReach_mono n src dst on es (Nat.min_le_left _ _)

/-- **The capped reach bitmap equals the uncapped one.** -/
theorem reachWithinC_cap (ℓ : Nat) (S : BM) :
    (reachWithinC n src dst on es ℓ S).val = (reachWithinC n src dst on es (min ℓ n) S).val := by
  apply bm_ext
  · rw [reachWithinC_size, reachWithinC_size]
  · intro j
    apply Bool.eq_iff_iff.mpr
    rw [reachWithinC_get, reachWithinC_get]
    exact posReach_cap n src dst on es S ℓ j

/-- Capped reach, with the cap computed (one unit). -/
def reachCapC (ℓ : Nat) (S : BM) : Costed BM :=
  let r := reachWithinC n src dst on es (min ℓ n) S
  ⟨r.val, r.work + 1⟩

theorem reachCapC_val (ℓ : Nat) (S : BM) :
    (reachCapC n src dst on es ℓ S).val = (reachWithinC n src dst on es ℓ S).val :=
  (reachWithinC_cap n src dst on es ℓ S).symm

theorem reachCapC_work_le (c : Nat) (hc : ∀ e ∈ es, (on e).work ≤ c) (ℓ : Nat) (S : BM) :
    (reachCapC n src dst on es ℓ S).work ≤ n + 3 + min ℓ n * (2 * n + 4 + es.length * (c + 3)) := by
  have := reachWithinC_work_le n src dst on es c hc (min ℓ n) S
  simp only [reachCapC, work_mk]; omega

theorem reachCapC_work_le_n (c : Nat) (hc : ∀ e ∈ es, (on e).work ≤ c) (ℓ : Nat) (S : BM) :
    (reachCapC n src dst on es ℓ S).work ≤ n + 3 + n * (2 * n + 4 + es.length * (c + 3)) := by
  have h := reachCapC_work_le n src dst on es c hc ℓ S
  have : min ℓ n * (2 * n + 4 + es.length * (c + 3)) ≤ n * (2 * n + 4 + es.length * (c + 3)) :=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  omega

end Cap

/-! ## The evaluator's route stage -/

section Route
variable (I : Input) (sh : Shape)

/-- `routeG` with the reach stage capped at `min ℓ n` rounds. -/
def routeGCap (es : List GEdge) (cg : Gate → CGate) (b c m : Nat) : Bool :=
  (bMeetC I.org.n
    ((reachWithinC I.org.n (fun p : GEdge × CGate => p.1.src) (fun p => p.1.dst) (onM m)
      (es.map (fun e => (e, cg e.gate))) (min sh.ℓ I.org.n) (Reg I sh b)).val) (Reg I sh c)).val

theorem routeG_cap (es : List GEdge) (cg : Gate → CGate) (b c m : Nat) :
    routeG I sh es cg b c m = routeGCap I sh es cg b c m := by
  unfold routeG routeGCap
  rw [reachWithinC_cap]

/-- `Ops.route` itself is unchanged by the cap. -/
theorem route_cap (b c m : Nat) :
    route I sh b c m = routeGCap I sh (es2 I sh) (cgOf I sh) b c m := by
  rw [route_eq_routeG, routeG_cap]

end Route

/-- **Original request, combined cone, capped reach.** -/
theorem linkSem_iff_routeG_cap {I : Input} {sh : Shape} {h : Array Nat} {W : World}
    (hW : Admissible I W)
    (hr1 : ∀ p ∈ subPairs I.org, h.getD p.2 0 < h.getD p.1 0)
    (hr2 : ∀ a, a < I.org.n → h.getD a 0 ≤ I.org.n) (m : Nat) (cg : Gate → CGate)
    (hg : ∀ e ∈ es2T I sh, (e.gate.Holds W ↔ cgEval m (cg e.gate) = true)) :
    LinkSem sh.edges sh.ℓ sh.dm I W sh.x sh.y ↔
      ∃ b c, W.ref sh.x = some b ∧ W.ref sh.y = some c ∧
        routeGCap I sh (es2T I sh) cg b c m = true := by
  rw [linkSem_iff_routeG hW hr1 hr2 m cg hg]
  simp only [routeG_cap]

/-! ## Controls: positive length at the edges of the domain -/

def reachPlain (n : Nat) (es : List GEdge) (ℓ : Nat) (S : List Nat) : List Nat :=
  let Sb := Array.ofFn (n := n) (fun i => S.contains i.val)
  (List.range n).filter (fun j => bget (reachWithinC n GEdge.src GEdge.dst Ops.onTrue es ℓ Sb).val j)

/-- Overlapping endpoints: blob 0 does not reach itself without a walk; the 2-cycle reaches it in
two steps; capping at `n = 2` keeps both answers; a loop reaches in one step. -/
theorem cap_controls :
    reachPlain 2 [ge 0 1] 5 [0] = [1] ∧
    reachPlain 2 [ge 0 1, ge 1 0] 1 [0] = [1] ∧
    reachPlain 2 [ge 0 1, ge 1 0] 2 [0] = [0, 1] ∧
    reachPlain 2 [ge 0 1, ge 1 0] (min 100 2) [0] = [0, 1] ∧
    reachPlain 1 [ge 0 0] 1 [0] = [0] ∧
    reachPlain 1 [ge 0 0] 0 [0] = [] ∧
    reachPlain 0 [ge 0 0] 3 [0] = [] ∧
    reachPlain 2 [ge 0 5, ge 5 1] 4 [0] = [] := by decide

end Combined
