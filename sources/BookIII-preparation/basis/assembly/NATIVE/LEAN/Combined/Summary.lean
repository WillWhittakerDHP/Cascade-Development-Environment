import Combined.Question

/-!
# Combined.Summary — a weighted port summary of a known finite ungated interior

**Supported question class.** Ungated bounded **positive-length** route questions
`∃ k, 1 ≤ k ≤ ℓ ∧ walk of k edges from s to t` between **visible** blobs `s`, `t`, on a known
finite edge list over blobs `< n` with a known hidden set `hid`.  Gates are ignored (every edge
active): the summary is for an ungated interior, or for a question where all interior gates are
`always`.  Separately feasible gated segments need not share a world
(`gated_support_not_feasible`); no gated extension is claimed.

**Constructor.** `summary n es hid ℓ` lists weighted connections `(p, q, w)` between visible
blobs, `w` the least length (`1 ≤ w ≤ ℓ`) of a walk from `p` to `q` whose **intermediate** blobs
are all hidden.  A direct visible edge is the case `w = 1`.  A cycle through the interior back to a
port `p` gives `(p, p, w ≥ 1)`; there is no zero diagonal.

**Contract** (`summary_exact`): for visible `s`, `t`,
`(∃ k, 1 ≤ k ≤ ℓ, walk s → t of k edges) ↔ (∃ w, 1 ≤ w ≤ ℓ, weighted summary walk s → t of total w)`.
Projection (→) cuts a walk at its visible blobs; lifting (←) replaces each summary connection by
a witness walk of exactly its weight.  Summary connections are **not** edges of the original
list: a weighted connection is a summarised route, not contact or adjacency
(`summary_not_adjacency`).

Built with `N = ℓ` rounds per pair, so exactness needs no cap lemma; capping at `min ℓ n` (as for
reach) is plausible and not proved here.  Construction work is not formally counted.
-/

namespace Combined
open Cascade Prep Reduce Ops

section Summary
variable (n : Nat) (es : List GEdge) (hid : Nat → Bool)

/-- One ungated step `a → b` (target in range). -/
def ER (a b : Nat) : Prop := b < n ∧ ∃ e ∈ es, e.src = a ∧ e.dst = b

/-- A walk of `k ≥ 1` steps whose intermediate blobs are all hidden. -/
inductive HW : Nat → Nat → Nat → Prop
  | edge {p q : Nat} : ER n es p q → HW 1 p q
  | step {k p m q : Nat} : ER n es p m → hid m = true → HW k m q → HW (k + 1) p q

variable {n es hid}

theorem HW.pos {k p q : Nat} (h : HW n es hid k p q) : 1 ≤ k := by
  cases h <;> omega

theorem HW.toCWalk {k p q : Nat} (h : HW n es hid k p q) : CWalk (ER n es) k p q := by
  induction h with
  | edge hr => exact CWalk.cons hr (CWalk.nil _)
  | step hr _ _ ih => exact CWalk.cons hr ih

theorem HW.snoc {k p m q : Nat} (h : HW n es hid k p m) (hm : hid m = true) (hr : ER n es m q) :
    HW n es hid (k + 1) p q := by
  induction h with
  | edge h1 => exact HW.step h1 hm (HW.edge hr)
  | step h1 h2 _ ih => exact HW.step h1 h2 (ih hm hr)

theorem HW.unsnoc {k p q : Nat} (h : HW n es hid (k + 1) p q) (hk : 1 ≤ k) :
    ∃ m, HW n es hid k p m ∧ hid m = true ∧ ER n es m q := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    cases h with
    | step h1 h2 h3 =>
      by_cases hk0 : k = 0
      · subst hk0
        cases h3 with
        | edge hr => exact ⟨_, HW.edge h1, h2, hr⟩
        | step _ _ h4 => exact absurd h4.pos (by omega)
      · obtain ⟨m', hw, hm', hr⟩ := ih h3 (by omega)
        exact ⟨m', HW.step h1 h2 hw, hm', hr⟩

theorem CWalk.append' {R : Nat → Nat → Prop} :
    ∀ {k k' a b c : Nat}, CWalk R k a b → CWalk R k' b c → CWalk R (k + k') a c := by
  intro k k' a b c h1 h2
  induction h1 with
  | nil a => simpa using h2
  | @cons k0 a0 m0 b0 hr _ ih =>
    have := CWalk.cons hr (ih h2)
    rwa [show k0 + 1 + k' = k0 + k' + 1 by omega]

/-- Weighted walks over a list of summary connections. -/
inductive SW (L : List (Nat × Nat × Nat)) : Nat → Nat → Nat → Prop
  | nil (p : Nat) : SW L 0 p p
  | cons {w s p m q : Nat} : (p, m, w) ∈ L → SW L s m q → SW L (w + s) p q

end Summary

/-! ## Computing hidden-interior lengths -/

section Compute
variable (n : Nat) (es : List GEdge) (hid : Nat → Bool)

def succs (X : List Nat) : List Nat :=
  (List.range n).filter (fun b => es.any (fun e => e.dst == b && X.contains e.src))

/-- `hlay p k`: blobs `q` with a `k`-step walk from `p` whose intermediates are hidden (`k ≥ 1`). -/
def hlay (p : Nat) : Nat → List Nat
  | 0 => []
  | 1 => succs n es [p]
  | k + 2 => succs n es ((hlay p (k + 1)).filter hid)

theorem mem_succs (X : List Nat) (b : Nat) :
    b ∈ succs n es X ↔ ∃ a ∈ X, ER n es a b := by
  simp only [succs, List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.contains_iff_mem, ER]
  constructor
  · rintro ⟨hb, e, he, hd, hs⟩; exact ⟨e.src, hs, hb, e, he, rfl, hd⟩
  · rintro ⟨a, ha, hb, e, he, hs, hd⟩; exact ⟨hb, e, he, hd, hs ▸ ha⟩

theorem mem_hlay (p : Nat) : ∀ k q, 1 ≤ k → (q ∈ hlay n es hid p k ↔ HW n es hid k p q)
  | 0, q, h => by omega
  | 1, q, _ => by
    simp only [hlay, mem_succs, List.mem_singleton]
    constructor
    · rintro ⟨a, rfl, hr⟩; exact HW.edge hr
    · intro h; cases h with
      | edge hr => exact ⟨p, rfl, hr⟩
      | step _ _ h3 => exact absurd h3.pos (by omega)
  | k + 2, q, _ => by
    simp only [hlay, mem_succs, List.mem_filter]
    constructor
    · rintro ⟨m, ⟨hm, hhm⟩, hr⟩
      exact HW.snoc ((mem_hlay p (k + 1) m (by omega)).mp hm) hhm hr
    · intro h
      obtain ⟨m, hw, hm, hr⟩ := HW.unsnoc h (by omega)
      exact ⟨m, ⟨(mem_hlay p (k + 1) m (by omega)).mpr hw, hm⟩, hr⟩

/-- Least hidden-interior length from `p` to `q` among `1 … N`. -/
def hdist (N p q : Nat) : Option Nat :=
  firstIdx (fun k => decide (1 ≤ k) && (hlay n es hid p k).contains q) (N + 1)

/-- **The summary constructor.** -/
def summary (ℓ : Nat) : List (Nat × Nat × Nat) :=
  (List.range n).flatMap (fun p => (List.range n).flatMap (fun q =>
    if hid p = false ∧ hid q = false then
      match hdist n es hid ℓ p q with
      | some w => [(p, q, w)]
      | none => []
    else []))

theorem hdist_spec (N p q w : Nat) :
    hdist n es hid N p q = some w ↔
      w ≤ N ∧ HW n es hid w p q ∧ ∀ j, j < w → ¬ HW n es hid j p q := by
  unfold hdist
  rw [firstIdx_spec]
  constructor
  · rintro ⟨hw, hp, hmin⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hp
    refine ⟨by omega, (mem_hlay n es hid p w q hp.1).mp hp.2, fun j hj hj' => ?_⟩
    have := hmin j hj
    have hj1 := hj'.pos
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.contains_iff_mem] at this
    rcases this with h | h
    · exact h hj1
    · exact absurd ((mem_hlay n es hid p j q hj1).mpr hj') (by simpa using h)
  · rintro ⟨hwN, hw, hmin⟩
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
      exact ⟨hw.pos, (mem_hlay n es hid p w q hw.pos).mpr hw⟩
    · cases hc : (hlay n es hid p j).contains q
      · simp
      · exfalso
        have hm : q ∈ hlay n es hid p j := by simpa using hc
        have hj1 : 1 ≤ j := by
          by_contra h0
          have : j = 0 := by omega
          subst this; simp [hlay] at hm
        exact hmin j hj ((mem_hlay n es hid p j q hj1).mp hm)

theorem mem_summary (ℓ p q w : Nat) :
    (p, q, w) ∈ summary n es hid ℓ ↔
      p < n ∧ q < n ∧ hid p = false ∧ hid q = false ∧ hdist n es hid ℓ p q = some w := by
  simp only [summary, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p', hp', q', hq', h⟩
    split at h
    · rename_i hv
      split at h
      · rename_i w' hd
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hp', hq', hv.1, hv.2, hd⟩
      · simp at h
    · simp at h
  · rintro ⟨hp, hq, hvp, hvq, hd⟩
    refine ⟨p, hp, q, hq, ?_⟩
    rw [if_pos (show hid p = false ∧ hid q = false from ⟨hvp, hvq⟩), hd]
    simp

end Compute

/-! ## The substitution contract -/

section Contract
variable {n : Nat} {es : List GEdge} {hid : Nat → Bool}

theorem HW.min_exists {k p q : Nat} (h : HW n es hid k p q) :
    ∃ w, w ≤ k ∧ HW n es hid w p q ∧ ∀ j, j < w → ¬ HW n es hid j p q := by
  classical
  have H : ∃ j, HW n es hid j p q := ⟨k, h⟩
  exact ⟨Nat.find H, Nat.find_min' H h, Nat.find_spec H,
    fun j hj hj' => absurd (Nat.find_min' H hj') (by omega)⟩

/-- Projection: cut a walk at its visible blobs.  The accumulator is an open hidden-interior
segment from the last visible blob `p` to the current blob `m`. -/
theorem project {ℓ : Nat} :
    ∀ {k m t : Nat}, CWalk (ER n es) k m t → hid t = false → ∀ (p j : Nat), p < n → hid p = false →
      ((j = 0 ∧ m = p) ∨ (HW n es hid j p m ∧ hid m = true)) → j + k ≤ ℓ →
      ∃ w, w ≤ j + k ∧ (0 < j + k → 0 < w) ∧ SW (summary n es hid ℓ) w p t := by
  intro k m t hw
  induction hw with
  | nil a =>
    intro ht p j _ _ hacc _
    rcases hacc with ⟨rfl, rfl⟩ | ⟨_, hm⟩
    · exact ⟨0, le_refl _, fun h => absurd h (by omega), SW.nil _⟩
    · rw [hm] at ht; cases ht
  | @cons k a m' b hr rest ih =>
    intro ht p j hp hvp hacc hb
    have hseg : HW n es hid (j + 1) p m' := by
      rcases hacc with ⟨rfl, rfl⟩ | ⟨hj, hm⟩
      · exact HW.edge hr
      · exact HW.snoc hj hm hr
    cases hm' : hid m' with
    | true =>
      obtain ⟨w, hw1, hw2, hw3⟩ := ih ht p (j + 1) hp hvp (Or.inr ⟨hseg, hm'⟩) (by omega)
      exact ⟨w, by omega, fun _ => hw2 (by omega), hw3⟩
    | false =>
      obtain ⟨w0, hw0, hmin0, hmn⟩ := HW.min_exists hseg
      have hm'n : m' < n := hr.1
      obtain ⟨w1, hw1, _, hsw⟩ := ih ht m' 0 hm'n hm' (Or.inl ⟨rfl, rfl⟩) (by omega)
      have hmem : (p, m', w0) ∈ summary n es hid ℓ :=
        (mem_summary n es hid ℓ p m' w0).mpr ⟨hp, hm'n, hvp, hm',
          (hdist_spec n es hid ℓ p m' w0).mpr ⟨by omega, hmin0, hmn⟩⟩
      exact ⟨w0 + w1, by omega, fun _ => by have := hmin0.pos; omega, SW.cons hmem hsw⟩

/-- Lifting: every summary walk is realised by an original walk of exactly its weight. -/
theorem lift {ℓ : Nat} : ∀ {w p q : Nat}, SW (summary n es hid ℓ) w p q → CWalk (ER n es) w p q := by
  intro w p q h
  induction h with
  | nil p => exact CWalk.nil p
  | cons hm _ ih =>
    obtain ⟨_, _, _, _, hd⟩ := (mem_summary n es hid ℓ _ _ _).mp hm
    exact CWalk.append' ((hdist_spec n es hid ℓ _ _ _).mp hd).2.1.toCWalk ih

/-- **Exact substitution for bounded positive-length ungated route questions between visible
blobs.** -/
theorem summary_exact (ℓ s t : Nat) (hs : s < n) (hvs : hid s = false) (hvt : hid t = false) :
    (∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ CWalk (ER n es) k s t) ↔
      (∃ w, 1 ≤ w ∧ w ≤ ℓ ∧ SW (summary n es hid ℓ) w s t) := by
  constructor
  · rintro ⟨k, hk1, hkl, hw⟩
    obtain ⟨w, hwk, hpos, hsw⟩ := project (ℓ := ℓ) hw hvt s 0 hs hvs (Or.inl ⟨rfl, rfl⟩) (by omega)
    exact ⟨w, hpos (by omega), by omega, hsw⟩
  · rintro ⟨w, hw1, hwl, hsw⟩
    exact ⟨w, hw1, hwl, lift hsw⟩

end Contract

/-! ## Controls -/

def hid12 : Nat → Bool := fun v => v == 1 || v == 2

/-- The chain `0→1→2→3` with `{1,2}` hidden: one connection `0 ⇒ 3` of weight 3, present only
when the bound admits it.  Contrast `quotient_hidden_length` (unit-length stand-in). -/
theorem summary_chain :
    summary 4 chain4 hid12 2 = [] ∧ summary 4 chain4 hid12 3 = [(0, 3, 3)] := by decide

/-- A port used as entry and exit: `0 → 1 → 0` with `1` hidden gives `(0, 0, 2)`; no zero
diagonal, so the positive-length question at bound 1 has no summary walk of weight `≥ 1`. -/
theorem summary_port_cycle :
    summary 2 cyc (fun v => v == 1) 1 = [] ∧ summary 2 cyc (fun v => v == 1) 2 = [(0, 0, 2)] := by
  decide

/-- A direct visible edge is weight 1; a loop at a port is `(p, p, 1)`. -/
theorem summary_direct_and_loop :
    summary 2 [ge 0 1, ge 1 1] (fun _ => false) 3 = [(0, 1, 1), (1, 1, 1)] := by decide

/-- **Summarised passage is not adjacency**: the connection `0 ⇒ 3` is not an edge `0 → 3`. -/
theorem summary_not_adjacency :
    (0, 3, 3) ∈ summary 4 chain4 hid12 3 ∧ ∀ e ∈ chain4, ¬ (e.src = 0 ∧ e.dst = 3) := by decide

end Combined
