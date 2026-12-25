import CascadeMemory.Inquiry.DisturbingTests.BoundedDisturbance

/-!
# Probing before a request is named

A family of requests is known in advance. The input consists of freely variable Boolean readings, and each request asks
whether every reading in its checklist passes. A first decision tree probes the readings and returns at each leaf a
continuation for each possible request, which may make more probes of the same unchanged readings once the request is
named. Both stages are adaptive, and probes are counted with multiplicity. The trees are those of
`BoundedDisturbance.Tree`, asked of an input that is its own reading.

The budgets `p` before and `b` after the request are feasible iff some set of at most `p` readings leaves at most `b`
entries of each checklist unread (`feasible_iff`); reading that set and then the missing entries suffices
(`sufficient`).
-/

namespace Cascade.Inquiry.DecisionTrees.AdvanceRequests

open DisturbingTests.BoundedDisturbance (Tree)
open DisturbingTests.BoundedDisturbance.Tree

variable {V A Q : Type}

abbrev Plan (V Q : Type) := Tree V Bool (Q → Tree V Bool Bool)

/-- On every input the plan makes at most `p` probes before the request and at most `b` after it,
and answers rightly. -/
def Works (S : Q → Finset V) (p b : ℕ) (t : Plan V Q) : Prop :=
  ∀ x : V → Bool, (t.path id x).length ≤ p ∧
    ∀ q : Q, ((t.run id x q).path id x).length ≤ b ∧
      ((t.run id x q).run id x = true ↔ ∀ v ∈ S q, x v = true)

variable [DecidableEq V]

theorem necessary {S : Q → Finset V} {p b : ℕ} {t : Plan V Q} (h : Works S p b t) :
    ∃ P : Finset V, P.card ≤ p ∧ ∀ q, (S q \ P).card ≤ b := by
  let x : V → Bool := fun _ => true
  let P := (t.path id x).toFinset
  refine ⟨P, (List.toFinset_card_le _).trans (h x).1, ?_⟩
  intro q
  let u := t.run id x q
  have sub : S q \ P ⊆ (u.path id x).toFinset := by
    intro v hv
    obtain ⟨hvS, hvP⟩ := Finset.mem_sdiff.mp hv
    by_contra hvU
    let y : V → Bool := fun i => if i = v then false else true
    have same : ∀ (l : List V), v ∉ l.toFinset → ∀ i ∈ l, x i = y i := by
      intro l miss i hi
      have ne : i ≠ v := fun e => miss (List.mem_toFinset.mpr (e ▸ hi))
      simp [x, y, ne]
    have first := (run_eq_of_agree id t fun i hi => (same _ hvP i hi).symm).1.symm
    have second := (run_eq_of_agree id u fun i hi => (same _ hvU i hi).symm).1.symm
    have pass : (t.run id y q).run id y = true := by
      rw [show run id t y = run id t x from first.symm]
      exact second.symm.trans (((h x).2 q).2.mpr (fun _ _ => rfl))
    have bad := ((h y).2 q).2.mp pass v hvS
    simp [y] at bad
  exact (Finset.card_le_card sub).trans
    ((List.toFinset_card_le _).trans ((h x).2 q).1)

/-- A fixed list of probes, followed by a function of the observed values, with `false` at unobserved positions. -/
def scan : List V → ((V → Bool) → A) → Tree V Bool A
  | [], k => .done (k (fun _ => false))
  | i :: rest, k =>
      .ask i (fun b => scan rest (fun z => k (fun j => if j = i then b else z j)))

theorem scan_length (l : List V) (k : (V → Bool) → A) (x : V → Bool) :
    ((scan l k).path id x).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih => simp [scan, path, ih]

theorem scan_run (l : List V) (k : (V → Bool) → A) (x : V → Bool) :
    (scan l k).run id x = k (fun i => if i ∈ l then x i else false) := by
  induction l generalizing k with
  | nil => simp [scan, run]
  | cons i l ih =>
    simp only [scan, run, id_eq, ih]
    apply congrArg k
    funext j
    by_cases e : j = i <;> simp [e]

/-- Read `P` in advance and, once `q` is named, exactly the missing entries of `S q`. -/
def prepare (enumerate : Finset V → List V) (S : Q → Finset V) (P : Finset V) : Plan V Q :=
  scan (enumerate P) fun y q =>
    scan (enumerate (S q \ P)) fun z =>
      decide (∀ v ∈ S q, (if v ∈ P then y v else z v) = true)

theorem sufficient (enumerate : Finset V → List V)
    (size : ∀ F, (enumerate F).length = F.card)
    (mem : ∀ F v, v ∈ enumerate F ↔ v ∈ F)
    {S : Q → Finset V} {p b : ℕ} {P : Finset V}
    (hp : P.card ≤ p) (hb : ∀ q, (S q \ P).card ≤ b) :
    Works S p b (prepare enumerate S P) := by
  intro x
  constructor
  · simpa only [prepare, scan_length, size] using hp
  intro q
  constructor
  · simpa only [prepare, scan_run, scan_length, size] using hb q
  simp only [prepare, scan_run, decide_eq_true_eq, mem, Finset.mem_sdiff]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  by_cases e : v ∈ P <;> simp [hv, e]

theorem feasible_iff (S : Q → Finset V) (p b : ℕ) :
    (∃ t : Plan V Q, Works S p b t) ↔
      ∃ P : Finset V, P.card ≤ p ∧ ∀ q, (S q \ P).card ≤ b := by
  constructor
  · rintro ⟨t, ht⟩
    exact necessary ht
  · rintro ⟨P, hp, hb⟩
    -- any enumeration of the finite sets serves
    exact ⟨prepare Finset.toList S P, sufficient Finset.toList
      (by intro F; simp) (by intro F v; simp) hp hb⟩

end Cascade.Inquiry.DecisionTrees.AdvanceRequests
