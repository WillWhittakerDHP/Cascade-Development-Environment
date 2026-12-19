import Mathlib

/-!
# Correcting a past step (B051, Setting D)

A history is a list of operations `Q → Q`, run left to right from `q0`.
Correcting position `k` to `o` is `ops.set k o`.
-/

namespace WithdrawalRecords.Revision

variable {Q : Type*}

/-- Run a list of operations left to right. -/
def run (ops : List (Q → Q)) (q : Q) : Q := ops.foldl (fun q f => f q) q

/-- D1: replacing position `k < length` by `o` gives
`(later ops) ∘ o` applied to the state before `k`. -/
theorem run_set (ops : List (Q → Q)) {k : ℕ} (hk : k < ops.length) (o : Q → Q) (q : Q) :
    run (ops.set k o) q = run (ops.drop (k + 1)) (o (run (ops.take k) q)) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hk]
  simp [run, List.foldl_append]

/-- The fixed-position record: state before `k` and composition of the later operations. -/
def fixedRecord (ops : List (Q → Q)) (k : ℕ) (q0 : Q) : Q × (Q → Q) :=
  (run (ops.take k) q0, run (ops.drop (k + 1)))

/-- D1: the fixed-position record answers every correction at `k`. -/
theorem fixedRecord_suffices (ops : List (Q → Q)) {k : ℕ} (hk : k < ops.length) (q0 : Q)
    (o : Q → Q) :
    run (ops.set k o) q0 = (fixedRecord ops k q0).2 (o (fixedRecord ops k q0).1) :=
  run_set ops hk o q0

/-- D1: the record space has `card Q * card Q ^ card Q` elements, independent of the length. -/
theorem fixedRecord_card [Fintype Q] [DecidableEq Q] :
    Fintype.card (Q × (Q → Q)) = Fintype.card Q * Fintype.card Q ^ Fintype.card Q := by
  simp [Fintype.card_prod]

/-! ## D2: any position may be named, `Q = Bool`, operations `id` / `not`. -/

/-- Flag `true` encodes `not`, `false` encodes `id`. -/
def opOf (b : Bool) : Bool → Bool := if b then (fun x => !x) else id

def opsOf {n : ℕ} (h : Fin n → Bool) : List (Bool → Bool) := List.ofFn (fun i => opOf (h i))

/-- The final result of the uncorrected history. -/
def final {n : ℕ} (q0 : Bool) (h : Fin n → Bool) : Bool := run (opsOf h) q0

/-- The correction table: position `k`, replacement `opOf b` ↦ final result. -/
def table {n : ℕ} (q0 : Bool) (h : Fin n → Bool) (k : Fin n) (b : Bool) : Bool :=
  run ((opsOf h).set k (opOf b)) q0

lemma opOf_not (b x : Bool) : opOf b (!x) = !(opOf b x) := by
  cases b <;> simp [opOf]

lemma run_not_of_flags (L : List Bool) (x : Bool) :
    run (L.map opOf) (!x) = !(run (L.map opOf) x) := by
  induction L generalizing x with
  | nil => simp [run]
  | cons b L ih =>
    simp only [List.map_cons, run, List.foldl_cons] at ih ⊢
    rw [opOf_not]; exact ih _

lemma drop_opsOf {n : ℕ} (h : Fin n → Bool) (m : ℕ) :
    ∃ L : List Bool, (opsOf h).drop m = L.map opOf :=
  ⟨(List.ofFn h).drop m, by simp [opsOf, List.map_drop, List.map_ofFn]; rfl⟩

lemma table_true {n : ℕ} (q0 : Bool) (h : Fin n → Bool) (k : Fin n) :
    table q0 h k true = !(table q0 h k false) := by
  have hk : (k : ℕ) < (opsOf h).length := by simp [opsOf]
  obtain ⟨L, hL⟩ := drop_opsOf h (k + 1)
  simp only [table, run_set _ hk, hL]
  rw [← run_not_of_flags]
  simp [opOf]

lemma table_self {n : ℕ} (q0 : Bool) (h : Fin n → Bool) (k : Fin n) :
    table q0 h k (h k) = final q0 h := by
  have hk : (k : ℕ) < (opsOf h).length := by simp [opsOf]
  have : opOf (h k) = (opsOf h)[(k : ℕ)] := by simp [opsOf]
  rw [table, this, List.set_getElem_self]; rfl

/-- Every entry of the table: `final ⊕ h k ⊕ b`. -/
theorem table_eq {n : ℕ} (q0 : Bool) (h : Fin n → Bool) (k : Fin n) (b : Bool) :
    table q0 h k b = (final q0 h ^^ h k ^^ b) := by
  have h1 := table_self q0 h k
  have h2 := table_true q0 h k
  cases hb : b <;> cases hk : h k <;> rw [hk] at h1 <;> simp_all

/-- The table alone determines the history up to complementing every flag. -/
theorem table_eq_table {n : ℕ} (q0 : Bool) {h h' : Fin n → Bool}
    (he : table q0 h = table q0 h') : h = h' ∨ h' = fun i => !h i := by
  have key : ∀ k, (final q0 h ^^ h k) = (final q0 h' ^^ h' k) := by
    intro k
    have := congrFun (congrFun he k) false
    simpa [table_eq] using this
  by_cases hf : final q0 h = final q0 h'
  · left; funext k; have := key k; rw [hf] at this; simpa using this
  · right; funext k; have := key k
    cases a : final q0 h <;> cases b : final q0 h' <;> simp_all

/-- D2 (extended table, including the uncorrected result): injective in the history. -/
theorem tableExt_injective {n : ℕ} (q0 : Bool) :
    Function.Injective (fun h : Fin n → Bool => (final q0 h, table q0 h)) := by
  intro h h' he
  simp only [Prod.mk.injEq] at he
  funext k
  have := congrFun (congrFun he.2 k) false
  simpa [table_eq, he.1] using this

/-- D2, record bound: any record answering the uncorrected result and every correction
`(k, o)` has at least `2 ^ n` states. -/
theorem record_card_ge_ext {n : ℕ} (q0 : Bool) {σ : Type*} [Fintype σ]
    (rec : (Fin n → Bool) → σ) (read : σ → Bool × (Fin n → Bool → Bool))
    (hread : ∀ h, read (rec h) = (final q0 h, table q0 h)) :
    2 ^ n ≤ Fintype.card σ := by
  have hinj : Function.Injective rec := by
    intro h h' he
    apply tableExt_injective q0
    simp only
    rw [← hread, ← hread, he]
  simpa using Fintype.card_le_of_injective _ hinj

/-- D2 boundary: the correction table alone is NOT injective in general (n = 1). -/
theorem table_not_injective_one :
    table true (fun _ : Fin 1 => false) = table true (fun _ : Fin 1 => true) := by decide

/-- D2, record bound for the correction table alone: `2 ^ n` states for histories of
length `n + 1` (the table pins the history down once its first flag is fixed). -/
theorem record_card_ge_table {n : ℕ} (q0 : Bool) {σ : Type*} [Fintype σ]
    (rec : (Fin (n + 1) → Bool) → σ) (read : σ → Fin (n + 1) → Bool → Bool)
    (hread : ∀ h, read (rec h) = table q0 h) :
    2 ^ n ≤ Fintype.card σ := by
  have hinj : Function.Injective (fun t : Fin n → Bool => rec (Fin.cons false t)) := by
    intro t t' he
    simp only at he
    have htab : table q0 (Fin.cons false t) = table q0 (Fin.cons false t') := by
      rw [← hread, ← hread, he]
    rcases table_eq_table q0 htab with h | h
    · exact (Fin.cons_injective2 h).2
    · have := congrFun h 0; simp at this
  simpa using Fintype.card_le_of_injective _ hinj

lemma run_map_not (L : List Bool) (x : Bool) :
    run ((L.map (fun b => !b)).map opOf) x = (run (L.map opOf) x ^^ decide (Odd L.length)) := by
  induction L generalizing x with
  | nil => simp [run]
  | cons b L ih =>
    have e1 : opOf (!b) x = !(opOf b x) := by cases b <;> cases x <;> rfl
    have step1 : run (((b :: L).map (fun b => !b)).map opOf) x
        = run ((L.map (fun b => !b)).map opOf) (opOf (!b) x) := rfl
    have step2 : run ((b :: L).map opOf) x = run (L.map opOf) (opOf b x) := rfl
    rw [step1, step2, ih, e1, run_not_of_flags, List.length_cons]
    have hodd : decide (Odd (L.length + 1)) = !decide (Odd L.length) := by
      by_cases hO : Odd L.length
      · have : ¬ Odd (L.length + 1) := by rw [Nat.odd_add_one]; exact not_not.2 hO
        simp [hO, this]
      · have : Odd (L.length + 1) := by rw [Nat.odd_add_one]; exact hO
        simp [hO, this]
    rw [hodd]
    generalize run (L.map opOf) (opOf b x) = y
    generalize decide (Odd L.length) = z
    cases y <;> cases z <;> rfl

lemma opsOf_eq {n : ℕ} (h : Fin n → Bool) : opsOf h = (List.ofFn h).map opOf := by
  simp [opsOf, List.map_ofFn]; rfl

/-- Complementing every flag changes the final result exactly when `n` is odd. -/
theorem final_compl {n : ℕ} (q0 : Bool) (h : Fin n → Bool) :
    final q0 (fun i => !h i) = (final q0 h ^^ decide (Odd n)) := by
  have : List.ofFn (fun i => !h i) = (List.ofFn h).map (fun b => !b) := by
    simp [List.map_ofFn]; rfl
  simp only [final, opsOf_eq, this, run_map_not, List.length_ofFn]

/-- D2 exact: the correction table alone is injective in the history iff `n` is even. -/
theorem table_injective_iff_even {n : ℕ} (q0 : Bool) :
    Function.Injective (table (n := n) q0) ↔ Even n := by
  constructor
  · intro hinj
    by_contra hn
    rw [Nat.not_even_iff_odd] at hn
    have hpos : 0 < n := hn.pos
    have heq : table q0 (fun _ : Fin n => false) = table q0 (fun i => !(fun _ : Fin n => false) i) := by
      funext k b
      rw [table_eq, table_eq, final_compl]
      simp [hn]
    have := congrFun (hinj heq) ⟨0, hpos⟩
    simp at this
  · intro hn h h' he
    rcases table_eq_table q0 he with e | e
    · exact e
    · subst e
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; funext k; exact k.elim0
      · have := congrFun (congrFun he ⟨0, hpos⟩) false
        rw [table_eq, table_eq, final_compl] at this
        have hno : ¬ Odd n := Nat.not_odd_iff_even.2 hn
        simp [hno] at this

end WithdrawalRecords.Revision
