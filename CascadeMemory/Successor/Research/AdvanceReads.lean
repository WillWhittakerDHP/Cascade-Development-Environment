import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-!
A family of requests is known in advance. The input consists of freely variable
Boolean readings. Each request asks whether every reading in its checklist passes.

A first decision tree sees the readings through individual probes. At a leaf it
returns a continuation for each possible request. After the request is named,
that continuation may make more probes of the same unchanged readings. Both
stages can adapt to what they have seen. We count probes with multiplicity,
allow unrestricted memory, and charge nothing for choosing or storing a tree.

The theorem 'feasible_iff' is a sharp characterization of this pair of budgets.
-/

namespace AdvanceReads

inductive Tree (V A : Type) where
  | done (a : A)
  | ask (v : V) (next : Bool → Tree V A)

variable {V A Q : Type}

def Tree.run (x : V → Bool) : Tree V A → A
  | .done a => a
  | .ask v next => (next (x v)).run x

def Tree.trace (x : V → Bool) : Tree V A → List V
  | .done _ => []
  | .ask v next => v :: (next (x v)).trace x

theorem Tree.replay (t : Tree V A) (x y : V → Bool)
    (h : ∀ v ∈ t.trace x, x v = y v) : t.run x = t.run y := by
  induction t with
  | done => rfl
  | ask v next ih =>
    have e : x v = y v := h v (by simp [trace])
    simp only [run, ← e]
    exact ih (x v) (fun u hu => h u (by simp [trace, hu]))

abbrev Plan (V Q : Type) := Tree V (Q → Tree V Bool)

def Works (S : Q → Finset V) (p b : ℕ) (t : Plan V Q) : Prop :=
  ∀ x : V → Bool, (t.trace x).length ≤ p ∧
    ∀ q : Q, ((t.run x q).trace x).length ≤ b ∧
      ((t.run x q).run x = true ↔ ∀ v ∈ S q, x v = true)

variable [DecidableEq V]

/-- Missing even one required reading on the all-pass run allows an
indistinguishable input with a different answer. -/
theorem necessary {S : Q → Finset V} {p b : ℕ} {t : Plan V Q} (h : Works S p b t) :
    ∃ P : Finset V, P.card ≤ p ∧ ∀ q, (S q \ P).card ≤ b := by
  let x : V → Bool := fun _ => true
  let P := (t.trace x).toFinset
  refine ⟨P, (List.toFinset_card_le _).trans (h x).1, ?_⟩
  intro q
  let u := t.run x q
  have sub : S q \ P ⊆ (u.trace x).toFinset := by
    intro v hv
    obtain ⟨hvS, hvP⟩ := Finset.mem_sdiff.mp hv
    by_contra hvU
    let y : V → Bool := fun i => if i = v then false else true
    have same : ∀ (l : List V), v ∉ l.toFinset → ∀ i ∈ l, x i = y i := by
      intro l miss i hi
      have ne : i ≠ v := fun e => miss (List.mem_toFinset.mpr (e ▸ hi))
      simp [x, y, ne]
    have first := t.replay x y (same _ hvP)
    have second := u.replay x y (same _ hvU)
    have pass : (t.run y q).run y = true := by
      rw [← first]
      exact second.symm.trans (((h x).2 q).2.mpr (fun _ _ => rfl))
    have bad := ((h y).2 q).2.mp pass v hvS
    simp [y] at bad
  exact (Finset.card_le_card sub).trans
    ((List.toFinset_card_le _).trans ((h x).2 q).1)

/-- A fixed list of probes, followed by a function of the observed values.
Unobserved positions are filled with false. -/
def scan : List V → ((V → Bool) → A) → Tree V A
  | [], k => .done (k (fun _ => false))
  | i :: rest, k =>
      .ask i (fun b => scan rest (fun z => k (fun j => if j = i then b else z j)))

theorem scan_length (l : List V) (k : (V → Bool) → A) (x : V → Bool) :
    ((scan l k).trace x).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih => simp [scan, Tree.trace, ih]

theorem scan_run (l : List V) (k : (V → Bool) → A) (x : V → Bool) :
    (scan l k).run x = k (fun i => if i ∈ l then x i else false) := by
  induction l generalizing k with
  | nil => simp [scan, Tree.run]
  | cons i l ih =>
    simp only [scan, Tree.run, ih]
    apply congrArg k
    funext j
    by_cases e : j = i <;> simp [e]

/-- Read P in advance. After q arrives, read exactly the missing entries. -/
def prepare (enumerate : Finset V → List V) (S : Q → Finset V) (P : Finset V) : Plan V Q :=
  scan (enumerate P) fun y q =>
    scan (enumerate (S q \ P)) fun z =>
      decide (∀ v ∈ S q, (if v ∈ P then y v else z v) = true)

/-- Any enumeration that lists precisely the members once suffices. -/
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

/-- Adaptive deterministic strategies and fixed advance sets have the
same feasible worst-case budgets for this entire class of requests. -/
theorem feasible_iff (S : Q → Finset V) (p b : ℕ) :
    (∃ t : Plan V Q, Works S p b t) ↔
      ∃ P : Finset V, P.card ≤ p ∧ ∀ q, (S q \ P).card ≤ b := by
  constructor
  · rintro ⟨t, ht⟩
    exact necessary ht
  · rintro ⟨P, hp, hb⟩
    -- Existence needs no preferred ordering. Execution can use any supplied one.
    exact ⟨prepare Finset.toList S P, sufficient Finset.toList
      (by intro F; simp) (by intro F v; simp) hp hb⟩

end AdvanceReads
