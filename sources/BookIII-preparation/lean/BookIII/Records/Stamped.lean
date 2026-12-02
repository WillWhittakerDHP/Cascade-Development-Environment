import BookIII.Records.Constraint
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.IntervalCases

/-!
# BookIII.Records.Stamped — the old stamped recorder as a special case of the constraint recorder

A stamped record is a list of claims `(valid time, operation)`.  The first return read such a list in three
ways (`BookIII.Records.Recorder`): `Sound` (each claim is a member of the history's log),
`CompleteWithMultiplicity` (the claims are a permutation of the log) and `Exact` (ordered equality).  Each is the
satisfaction of a report built from the same claims, with the occurrence names `0, 1, 2, …` standing for the
entries in written order:

| old reading | report | clauses added to the stamps |
|---|---|---|
| `Sound` | `soundReport` | none |
| (a conjecture, never an old reading) | `distinctReport` | `distinct i j` for all `i ≠ j` |
| `CompleteWithMultiplicity` | `completeReport` | `distinct i j`, and `covers univ [0..k)` |
| `Exact` | `exactReport` | `precedes i (i+1)`, and `covers univ [0..k)` |

* `sat_soundReport_iff`, `sat_completeReport_iff`, `sat_exactReport_iff` — the translation is exact, for every
  history of every model (the agreed class is: all `HistCase D Ev a c` over real time).
* `field_sound_eq`, `field_complete_eq`, `field_exact_eq` — hence the answer field of EVERY question on EVERY
  lawful family is the same under the old reading and under the translated report.
* The list facts behind them: `perm_iff_bij` (a permutation is a bijection of positions) and `eq_iff_chain`
  (ordered equality is an order-preserving surjection of positions).
* `sat_distinctReport_of_complete`, `sat_soundReport_of_distinct` — the three readings are ordered; the middle
  one, **"every repeated sound claim needs its own occurrence"**, is a stricter interpretation that the old
  `Sound` does not make.  Its failing control is `Furnace.sound_not_distinct`.

**The furnace, replayed through the constraint recorder** (namespace `Furnace`):
* `delayed_complete_field` — the delayed record read as complete with multiplicity: firing time `{11, 0}`.
* `delayed_exact_field` — read as exact: `{0}`.
* `one_precedence_settles_zero`, `one_precedence_settles_eleven` — **the ordered case**: the complete reading
  plus ONE tie-order clause (ignite before callOff, or callOn before attempt) determines the firing time.  The
  stamps are all `4`; a precedence between occurrences is the only thing that can say this.
* `omitted_field_open` — the two-entry record read as sound: both `0` and `11` remain.
* `sound_not_distinct` — the failing control: a record that repeats one claim is `Sound` for a history with one
  such occurrence, and is not satisfiable under the distinct-witness reading.
* `held_at_six_open`, `held_at_eight_exact_settles` — admission-time cuts: the same dated report leaves the
  firing time open as of admission time `6` and, read with its tie order, settles it as of `8`.
* `untimely_not_local` (with `timely_stamps_before`) — a timely stamped account held at `τ` speaks only about
  the history before any later `τ'`; an account that admits an entry before its valid time does not.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Record

open ASIMath ASIMath.Inquiry Cascade.Answer Cascade.Family Cascade.History

/-! ## Two facts about lists -/

section Lists
variable {α : Type}

/-- Shift a permutation of positions past a new head. -/
def liftPerm (σ : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun
    | 0 => 0
    | i + 1 => σ i + 1
  invFun
    | 0 => 0
    | i + 1 => σ.symm i + 1
  left_inv := by intro i; cases i <;> simp
  right_inv := by intro i; cases i <;> simp

/-- A permutation of a list is realized by a permutation of positions. -/
theorem perm_exists_equiv {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    ∃ σ : Equiv.Perm ℕ, ∀ i, l₂[σ i]? = l₁[i]? := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | cons x _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨liftPerm σ, fun i => ?_⟩
    cases i with
    | zero => rfl
    | succ i =>
      show (x :: _)[σ i + 1]? = (x :: _)[i + 1]?
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact hσ i
  | swap x y l =>
    refine ⟨Equiv.swap 0 1, fun i => ?_⟩
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i => (h₂ (σ₁ i)).trans (h₁ i)⟩

/-- **A permutation is a bijection of positions.**  `l₁` is a permutation of `l₂` exactly when some assignment
of the positions of `l₁` to positions of `l₂` carries each entry to an equal entry, is injective and reaches
every position of `l₂`. -/
theorem perm_iff_bij (l₁ l₂ : List α) :
    l₁.Perm l₂ ↔ ∃ w : ℕ → ℕ, (∀ i < l₁.length, l₂[w i]? = l₁[i]?) ∧
      (∀ i < l₁.length, ∀ j < l₁.length, i ≠ j → w i ≠ w j) ∧ (∀ j < l₂.length, ∃ i < l₁.length, w i = j) := by
  constructor
  · intro hp
    obtain ⟨σ, hσ⟩ := perm_exists_equiv hp
    refine ⟨σ, fun i _ => hσ i, fun i _ j _ hij e => hij (σ.injective e), fun j hj => ?_⟩
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    by_contra hge
    have h1 : l₁[σ.symm j]? = none := List.getElem?_eq_none_iff.2 (not_lt.1 hge)
    have h2 := hσ (σ.symm j)
    rw [σ.apply_symm_apply, h1] at h2
    exact absurd (List.getElem?_eq_none_iff.1 h2) (not_le.2 hj)
  · rintro ⟨w, hst, hinj, hsur⟩
    have hlt : ∀ i (hi : i < l₁.length), w i < l₂.length := fun i hi => by
      by_contra hge
      have h1 : l₂[w i]? = none := List.getElem?_eq_none_iff.2 (not_lt.1 hge)
      rw [hst i hi] at h1
      exact absurd (List.getElem?_eq_none_iff.1 h1) (not_le.2 hi)
    have hval : ∀ i (hi : i < l₁.length), l₂[w i]'(hlt i hi) = l₁[i] := fun i hi => by
      have h1 := hst i hi
      rw [List.getElem?_eq_getElem (hlt i hi), List.getElem?_eq_getElem hi] at h1
      exact Option.some.inj h1
    let f : Fin l₁.length → Fin l₂.length := fun i => ⟨w i.1, hlt i.1 i.2⟩
    have hf : Function.Bijective f := by
      constructor
      · intro i j hij
        have e : w i.1 = w j.1 := congrArg Fin.val hij
        by_contra hne
        exact hinj i.1 i.2 j.1 j.2 (fun h => hne (Fin.ext h)) e
      · intro j
        obtain ⟨i, hi, hw⟩ := hsur j.1 j.2
        exact ⟨⟨i, hi⟩, Fin.ext hw⟩
    have e2 : (Finset.univ : Finset (Fin l₂.length)).val =
        ((Finset.univ : Finset (Fin l₁.length)).val).map f :=
      (Multiset.map_univ_val_equiv (Equiv.ofBijective f hf)).symm
    have h1 : (l₁ : Multiset α) = ((Finset.univ : Finset (Fin l₁.length)).val).map fun i => l₁[i.1] := by
      rw [Fin.univ_val_map, List.ofFn_getElem]
    have h2 : (l₂ : Multiset α) = ((Finset.univ : Finset (Fin l₂.length)).val).map fun j => l₂[j.1] := by
      rw [Fin.univ_val_map, List.ofFn_getElem]
    refine Multiset.coe_eq_coe.1 ?_
    rw [h1, h2, e2, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    exact (hval i.1 i.2).symm

/-- **Ordered equality is an order-preserving surjection of positions.** -/
theorem eq_iff_chain (l₁ l₂ : List α) :
    l₁ = l₂ ↔ ∃ w : ℕ → ℕ, (∀ i < l₁.length, l₂[w i]? = l₁[i]?) ∧
      (∀ i, i + 1 < l₁.length → w i < w (i + 1)) ∧ (∀ j < l₂.length, ∃ i < l₁.length, w i = j) := by
  constructor
  · rintro rfl
    exact ⟨id, fun _ _ => rfl, fun i _ => Nat.lt_succ_self i, fun j hj => ⟨j, hj, rfl⟩⟩
  · rintro ⟨w, hst, hch, hsur⟩
    have hlt : ∀ i, i < l₁.length → w i < l₂.length := fun i hi => by
      by_contra hge
      have h1 : l₂[w i]? = none := List.getElem?_eq_none_iff.2 (not_lt.1 hge)
      rw [hst i hi] at h1
      exact absurd (List.getElem?_eq_none_iff.1 h1) (not_le.2 hi)
    have hmono : ∀ j, j < l₁.length → ∀ i, i < j → w i < w j := by
      intro j
      induction j with
      | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
      | succ j ih =>
        intro hj i hi
        have hstep := hch j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · exact lt_trans (ih (Nat.lt_of_succ_lt hj) i h) hstep
        · rw [h]; exact hstep
    have hge : ∀ i, i < l₁.length → i ≤ w i := by
      intro i
      induction i with
      | zero => intro _; exact Nat.zero_le _
      | succ i ih =>
        intro hi
        have := ih (Nat.lt_of_succ_lt hi)
        have := hch i hi
        omega
    have hid : ∀ i, i < l₁.length → w i = i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        have h1 := hge i hi
        have h2 := hlt i hi
        obtain ⟨i', hi', hw'⟩ := hsur i (by omega)
        rcases Nat.lt_trichotomy i' i with h | h | h
        · have := ih i' h hi'
          omega
        · rw [← h]; rw [h] at hw'; rw [h]; exact hw'
        · have := hmono i' hi' i h
          omega
    have hkm : l₁.length = l₂.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · obtain ⟨i, hi, hw⟩ := hsur l₁.length h
        have := hid i hi
        omega
      · have h1 := hlt (l₁.length - 1) (by omega)
        have h2 := hid (l₁.length - 1) (by omega)
        omega
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i < l₁.length
    · rw [← hst i hi, hid i hi]
    · rw [List.getElem?_eq_none_iff.2 (not_lt.1 hi), List.getElem?_eq_none_iff.2 (by omega)]

end Lists

/-! ## The four reports of a stamped record -/

section Reports
variable {O V : Type}

/-- One exact dated entry per claim: the occurrence named `i` is the `i`-th claim. -/
def stampClauses (l : List (ℝ × O)) : Report ℕ O V :=
  (List.range l.length).map fun i => Clause.occ i {e | l[i]? = some e}

/-- Every two entries are different occurrences. -/
def distinctClauses (k : ℕ) : Report ℕ O V :=
  (List.range k).flatMap fun i => ((List.range k).filter fun j => decide (i ≠ j)).map fun j => Clause.distinct i j

/-- Each entry comes before the next in the history's own order. -/
def chainClauses (k : ℕ) : Report ℕ O V := (List.range (k - 1)).map fun i => Clause.precedes i (i + 1)

/-- The record is complete over all time. -/
def coverAll (k : ℕ) : Report ℕ O V := [Clause.covers Set.univ (List.range k)]

/-- `Sound`: the stamps. -/
def soundReport (l : List (ℝ × O)) : Report ℕ O V := stampClauses l

/-- The conjectured stricter reading: every entry its own occurrence, nothing about completeness. -/
def distinctReport (l : List (ℝ × O)) : Report ℕ O V := stampClauses l ++ distinctClauses l.length

/-- `CompleteWithMultiplicity`: the stamps, pairwise different, and nothing else occurred. -/
def completeReport (l : List (ℝ × O)) : Report ℕ O V :=
  stampClauses l ++ distinctClauses l.length ++ coverAll l.length

/-- `Exact`: the stamps, in the history's order, and nothing else occurred. -/
def exactReport (l : List (ℝ × O)) : Report ℕ O V := stampClauses l ++ chainClauses l.length ++ coverAll l.length

variable {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ}

theorem holds_stamps_iff (l : List (ℝ × O)) (h : HistCase D Ev a c) (w : ℕ → ℕ) :
    (∀ cl ∈ (stampClauses l : Report ℕ O V), cl.Holds h w) ↔ ∀ i < l.length, h.ops[w i]? = l[i]? := by
  simp only [stampClauses, List.mem_map, List.mem_range]
  constructor
  · intro hc i hi
    obtain ⟨e, he, hE⟩ := hc _ ⟨i, hi, rfl⟩
    have hE' : l[i]? = some e := hE
    rw [he, hE']
  · rintro hc cl ⟨i, hi, rfl⟩
    refine ⟨l[i], ?_, ?_⟩
    · rw [hc i hi, List.getElem?_eq_getElem hi]
    · show l[i]? = some l[i]
      exact List.getElem?_eq_getElem hi

theorem holds_distinct_iff (k : ℕ) (h : HistCase D Ev a c) (w : ℕ → ℕ) :
    (∀ cl ∈ (distinctClauses k : Report ℕ O V), cl.Holds h w) ↔ ∀ i < k, ∀ j < k, i ≠ j → w i ≠ w j := by
  simp only [distinctClauses, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · intro hc i hi j hj hij
    exact hc _ ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
  · rintro hc cl ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩
    exact hc i hi j hj hij

theorem holds_chain_iff (k : ℕ) (h : HistCase D Ev a c) (w : ℕ → ℕ) :
    (∀ cl ∈ (chainClauses k : Report ℕ O V), cl.Holds h w) ↔
      ∀ i, i + 1 < k → w i < w (i + 1) ∧ w (i + 1) < h.ops.length := by
  simp only [chainClauses, List.mem_map, List.mem_range]
  constructor
  · intro hc i hi
    exact hc _ ⟨i, by omega, rfl⟩
  · rintro hc cl ⟨i, hi, rfl⟩
    exact hc i (by omega)

theorem holds_cover_iff (k : ℕ) (h : HistCase D Ev a c) (w : ℕ → ℕ) :
    (∀ cl ∈ (coverAll k : Report ℕ O V), cl.Holds h w) ↔ ∀ j < h.ops.length, ∃ i < k, w i = j := by
  simp only [coverAll, List.mem_singleton, forall_eq, Clause.Holds, Set.mem_univ, forall_true_left,
    List.mem_range]
  constructor
  · intro hc j hj
    exact hc j h.ops[j] (List.getElem?_eq_getElem hj)
  · intro hc j e he
    exact hc j (List.getElem?_eq_some_iff.1 he).1

theorem forall_mem_append {α : Type} {p : α → Prop} {l₁ l₂ : List α} :
    (∀ x ∈ l₁ ++ l₂, p x) ↔ (∀ x ∈ l₁, p x) ∧ ∀ x ∈ l₂, p x := by
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

/-- **`Sound` is the stamps.** -/
theorem sat_soundReport_iff (l : List (ℝ × O)) (h : HistCase D Ev a c) :
    Sat (soundReport l : Report ℕ O V) h ↔ ∀ e ∈ l, e ∈ h.ops := by
  unfold Sat soundReport
  constructor
  · rintro ⟨w, hw⟩ e he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    have hlt : i < l.length := (List.getElem?_eq_some_iff.1 hi).1
    have := (holds_stamps_iff l h w).1 hw i hlt
    rw [hi] at this
    exact List.mem_of_getElem? this
  · intro hs
    have : ∀ i, ∃ j, i < l.length → h.ops[j]? = l[i]? := fun i => by
      by_cases hi : i < l.length
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hs l[i] (List.getElem_mem hi))
        exact ⟨j, fun _ => by rw [hj, List.getElem?_eq_getElem hi]⟩
      · exact ⟨0, fun h' => absurd h' hi⟩
    choose w hw using this
    exact ⟨w, (holds_stamps_iff l h w).2 fun i hi => hw i hi⟩

/-- **`CompleteWithMultiplicity` is the stamps, pairwise distinct, covering everything.** -/
theorem sat_completeReport_iff (l : List (ℝ × O)) (h : HistCase D Ev a c) :
    Sat (completeReport l : Report ℕ O V) h ↔ l.Perm h.ops := by
  unfold Sat completeReport
  rw [perm_iff_bij]
  refine exists_congr fun w => ?_
  rw [forall_mem_append, forall_mem_append, holds_stamps_iff, holds_distinct_iff, holds_cover_iff, and_assoc]

/-- **`Exact` is the stamps, in order, covering everything.** -/
theorem sat_exactReport_iff (l : List (ℝ × O)) (h : HistCase D Ev a c) :
    Sat (exactReport l : Report ℕ O V) h ↔ l = h.ops := by
  unfold Sat exactReport
  rw [eq_iff_chain]
  refine exists_congr fun w => ?_
  rw [forall_mem_append, forall_mem_append, holds_stamps_iff, holds_chain_iff, holds_cover_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i hi => (h2 i hi).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i hi => ⟨h2 i hi, ?_⟩, h3⟩
    have := h1 (i + 1) hi
    by_contra hge
    rw [List.getElem?_eq_none_iff.2 (not_lt.1 hge)] at this
    exact absurd (List.getElem?_eq_none_iff.1 this.symm) (not_le.2 hi)

/-- The readings are ordered: complete gives distinct-witness sound ... -/
theorem sat_distinctReport_of_complete {l : List (ℝ × O)} {h : HistCase D Ev a c}
    (hs : Sat (completeReport l : Report ℕ O V) h) : Sat (distinctReport l : Report ℕ O V) h :=
  sat_mono (fun _ hcl => List.mem_append_left _ hcl) hs

/-- ... and distinct-witness sound gives sound. -/
theorem sat_soundReport_of_distinct {l : List (ℝ × O)} {h : HistCase D Ev a c}
    (hs : Sat (distinctReport l : Report ℕ O V) h) : Sat (soundReport l : Report ℕ O V) h :=
  sat_mono (fun _ hcl => List.mem_append_left _ hcl) hs

/-- Under the distinct-witness reading a claim made twice needs two positions of the log. -/
theorem distinct_pair_needs_two {e : ℝ × O} {h : HistCase D Ev a c}
    (hs : Sat (distinctReport [e, e] : Report ℕ O V) h) :
    ∃ i j : ℕ, i ≠ j ∧ h.ops[i]? = some e ∧ h.ops[j]? = some e := by
  obtain ⟨w, hw⟩ := hs
  rw [distinctReport, forall_mem_append, holds_stamps_iff, holds_distinct_iff] at hw
  refine ⟨w 0, w 1, hw.2 0 (by simp) 1 (by simp) (by omega), ?_, ?_⟩
  · have := hw.1 0 (by simp)
    simpa using this
  · have := hw.1 1 (by simp)
    simpa using this

/-! ## Equality of answer fields, for every question and every lawful family -/

/-- **Sound.**  The translated report and the old reading admit the same histories of any family, so every
question has the same answer field. -/
theorem field_sound_eq {A : Type} (Γ : Set (HistCase D Ev a c)) (l : List (ℝ × O))
    (q : HistCase D Ev a c → A) :
    Field (Admits Γ (soundReport l : Report ℕ O V)) q = Field (restrict Γ fun h => ∀ e ∈ l, e ∈ h.ops) q := by
  have : Admits Γ (soundReport l : Report ℕ O V) = restrict Γ fun h => ∀ e ∈ l, e ∈ h.ops := by
    ext h; exact and_congr_right fun _ => sat_soundReport_iff l h
  rw [this]

/-- **Complete with multiplicity.** -/
theorem field_complete_eq {A : Type} (Γ : Set (HistCase D Ev a c)) (l : List (ℝ × O))
    (q : HistCase D Ev a c → A) :
    Field (Admits Γ (completeReport l : Report ℕ O V)) q = Field (restrict Γ fun h => l.Perm h.ops) q := by
  have : Admits Γ (completeReport l : Report ℕ O V) = restrict Γ fun h => l.Perm h.ops := by
    ext h; exact and_congr_right fun _ => sat_completeReport_iff l h
  rw [this]

/-- **Exact.** -/
theorem field_exact_eq {A : Type} (Γ : Set (HistCase D Ev a c)) (l : List (ℝ × O))
    (q : HistCase D Ev a c → A) :
    Field (Admits Γ (exactReport l : Report ℕ O V)) q = Field (restrict Γ fun h => l = h.ops) q := by
  have : Admits Γ (exactReport l : Report ℕ O V) = restrict Γ fun h => l = h.ops := by
    ext h; exact and_congr_right fun _ => sat_exactReport_iff l h
  rw [this]

end Reports

/-! ## Timeliness of a stamped account -/

section Timely
variable {O V : Type}

/-- The dated stamps of a list of (valid time, operation, admission time) entries. -/
def datedStamps (l : List (ℝ × O × ℝ)) : DatedReport ℕ O V :=
  (List.range l.length).map fun i =>
    ⟨Clause.occ i {e | (l[i]?).map (fun x => (x.1, x.2.1)) = some e}, ((l[i]?).map fun x => x.2.2).getD 0⟩

/-- **A timely stamped account held at `τ` speaks only about the history before any later time.**  Timely: no
entry is admitted before the valid time it reports. -/
theorem timely_stamps_before {l : List (ℝ × O × ℝ)} (ht : ∀ x ∈ l, x.1 ≤ x.2.2) {τ τ' : ℝ} (hτ : τ < τ') :
    ∀ cl ∈ heldBy τ (datedStamps l : DatedReport ℕ O V),
      cl.Before (heldBy τ (datedStamps l : DatedReport ℕ O V)) τ' := by
  intro cl hcl
  obtain ⟨d, hd, hadm, rfl⟩ := mem_heldBy.1 hcl
  simp only [datedStamps, List.mem_map, List.mem_range] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  intro e he
  have he' : (l[i]?).map (fun x => (x.1, x.2.1)) = some e := he
  rw [List.getElem?_eq_getElem hi] at he' hadm
  simp only [Option.map_some, Option.some.injEq, Option.getD_some] at he' hadm
  rw [← he']
  exact lt_of_le_of_lt (le_trans (ht _ (List.getElem_mem hi)) hadm) hτ

/-- **What a stamped account holds at admission time `τ`, read as sound**: every entry admitted by `τ` reports
an occurrence of the history. -/
theorem sat_heldBy_datedStamps_iff {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ} (l : List (ℝ × O × ℝ)) (τ : ℝ)
    (h : HistCase D Ev a c) :
    Sat (heldBy τ (datedStamps l : DatedReport ℕ O V)) h ↔ ∀ x ∈ l, x.2.2 ≤ τ → (x.1, x.2.1) ∈ h.ops := by
  constructor
  · rintro ⟨w, hw⟩ x hx hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hmem : (⟨Clause.occ i {e | (l[i]?).map (fun x => (x.1, x.2.1)) = some e},
        ((l[i]?).map fun x => x.2.2).getD 0⟩ : Dated ℕ O V) ∈ (datedStamps l : DatedReport ℕ O V) :=
      List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    have hadm : ((l[i]?).map fun x => x.2.2).getD 0 ≤ τ := by
      rw [List.getElem?_eq_getElem hi]; exact hτ
    obtain ⟨e, he, hE⟩ := hw _ (mem_heldBy.2 ⟨_, hmem, hadm, rfl⟩)
    have hE' : (l[i]?).map (fun x => (x.1, x.2.1)) = some e := hE
    rw [List.getElem?_eq_getElem hi] at hE'
    have : (l[i].1, l[i].2.1) = e := Option.some.inj hE'
    rw [this]
    exact List.mem_of_getElem? he
  · intro hs
    have : ∀ i : ℕ, ∃ j : ℕ, ∀ x : ℝ × O × ℝ, l[i]? = some x → x.2.2 ≤ τ → h.ops[j]? = some (x.1, x.2.1) := fun i => by
      by_cases hx : ∃ x, l[i]? = some x ∧ x.2.2 ≤ τ
      · obtain ⟨x, hx1, hx2⟩ := hx
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hs x (List.mem_of_getElem? hx1) hx2)
        refine ⟨j, fun y hy _ => ?_⟩
        have : x = y := Option.some.inj (hx1.symm.trans hy)
        rw [← this]; exact hj
      · exact ⟨0, fun y hy hy2 => absurd ⟨y, hy, hy2⟩ hx⟩
    choose w hw using this
    refine ⟨w, fun cl hcl => ?_⟩
    obtain ⟨d, hd, hadm, rfl⟩ := mem_heldBy.1 hcl
    simp only [datedStamps, List.mem_map, List.mem_range] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    have hadm' : ((l[i]?).map fun x => x.2.2).getD 0 ≤ τ := hadm
    rw [List.getElem?_eq_getElem hi] at hadm'
    refine ⟨(l[i].1, l[i].2.1), hw i l[i] (List.getElem?_eq_getElem hi) hadm', ?_⟩
    show (l[i]?).map (fun x => (x.1, x.2.1)) = some (l[i].1, l[i].2.1)
    rw [List.getElem?_eq_getElem hi]; rfl

end Timely

/-! ## The furnace, replayed through the constraint recorder -/

namespace Furnace

open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open Cascade.History.Furnace Cascade.Record.Furnace ASIMath.Duration

/-- The old readings are the satisfaction of the translated reports (definitionally the general statements). -/
theorem sound_iff (ρ : Rec) (h : RCase) : Sat (soundReport (claims ρ) : Report ℕ Op Pres) h ↔ Sound ρ h :=
  sat_soundReport_iff (claims ρ) h

theorem complete_iff (ρ : Rec) (h : RCase) :
    Sat (completeReport (claims ρ) : Report ℕ Op Pres) h ↔ CompleteWithMultiplicity ρ h :=
  sat_completeReport_iff (claims ρ) h

theorem exact_iff (ρ : Rec) (h : RCase) : Sat (exactReport (claims ρ) : Report ℕ Op Pres) h ↔ Exact ρ h :=
  sat_exactReport_iff (claims ρ) h

/-- **The delayed record, read as complete with multiplicity: the firing time is `11` or `0`.** -/
theorem delayed_complete_field :
    Field (Admits family (completeReport (claims delayed) : Report ℕ Op Pres)) firingTime = {11, 0} := by
  have : Admits family (completeReport (claims delayed) : Report ℕ Op Pres) =
      restrict family fun h => Sound delayed h ∧ CompleteWithMultiplicity delayed h := by
    ext h
    refine and_congr_right fun _ => ?_
    rw [complete_iff]
    exact ⟨fun hc => ⟨fun e he => hc.subset he, hc⟩, fun hc => hc.2⟩
  rw [this, delayed_record_field]

/-- **Read as exact: the firing time is `0`.** -/
theorem delayed_exact_field :
    Field (Admits family (exactReport (claims delayed) : Report ℕ Op Pres)) firingTime = {0} := by
  ext d
  constructor
  · rintro ⟨h, ⟨hf, hs⟩, rfl⟩
    exact known_at_eight_exact.2 h hf ((exact_iff delayed h).1 hs)
  · intro hd
    have hd' : d = 0 := hd
    subst hd'
    exact ⟨fireThenRel, ⟨rfl, (exact_iff delayed fireThenRel).2 rfl⟩, dur_eq fireThenRel_firing⟩

/-- The complete reading admits exactly the histories of `atFour`. -/
theorem admits_complete_eq_atFour :
    Admits family (completeReport (claims delayed) : Report ℕ Op Pres) = atFour := by
  ext h
  constructor
  · rintro ⟨hf, hs⟩
    have hc : (claims delayed).Perm h.ops := (complete_iff delayed h).1 hs
    exact ⟨hf, Multiset.coe_eq_coe.2 (hc.symm.trans
      (List.perm_append_comm (l₁ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
        (l₂ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])))⟩
  · rintro ⟨hf, hrec⟩
    have hp : h.ops.Perm (bucketAt 4) := Multiset.coe_eq_coe.1 hrec
    refine ⟨hf, (complete_iff delayed h).2 ?_⟩
    exact (List.perm_append_comm (l₁ := [((4 : ℝ), Op.attempt), (4, Op.ignite)])
      (l₂ := [((4 : ℝ), Op.callOff), (4, Op.callOn)])).trans hp.symm

/-! ### The ordered case: one tie-order clause settles the firing time -/

theorem rel_pos {i : ℕ} {o : Op} (h : releaseThenFire[i]? = some o) :
    (i = 0 ∧ o = Op.callOff) ∨ (i = 1 ∧ o = Op.callOn) ∨ (i = 2 ∧ o = Op.attempt) ∨ (i = 3 ∧ o = Op.ignite) := by
  match i, h with
  | 0, h => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩))
  | n + 4, h => exact absurd h (by simp [releaseThenFire])

theorem fire_pos {i : ℕ} {o : Op} (h : fireThenRelease[i]? = some o) :
    (i = 0 ∧ o = Op.attempt) ∨ (i = 1 ∧ o = Op.ignite) ∨ (i = 2 ∧ o = Op.callOff) ∨ (i = 3 ∧ o = Op.callOn) := by
  match i, h with
  | 0, h => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h).symm⟩))
  | 3, h => exact Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩))
  | n + 4, h => exact absurd h (by simp [fireThenRelease])

/-- The position of an operation in a log whose stamps are all `4`. -/
theorem pos_of_map {l : List Op} {ops : List (ℝ × Op)} (hops : ops = l.map fun o => ((4 : ℝ), o)) {i : ℕ} {o : Op}
    (h : ops[i]? = some ((4 : ℝ), o)) : l[i]? = some o := by
  rw [hops, List.getElem?_map] at h
  cases hl : l[i]? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some o' =>
    rw [hl] at h
    have : ((4 : ℝ), o') = (4, o) := Option.some.inj h
    rw [(Prod.mk.inj this).2]

/-- The complete reading plus "ignite came before callOff". -/
def igniteFirst : Report ℕ Op Pres := completeReport (claims delayed) ++ [Clause.precedes 1 2]

/-- The complete reading plus "callOn came before attempt". -/
def restoreFirst : Report ℕ Op Pres := completeReport (claims delayed) ++ [Clause.precedes 3 0]

theorem stamps_of_complete {h : RCase} {w : ℕ → ℕ}
    (hw : ∀ cl ∈ (completeReport (claims delayed) : Report ℕ Op Pres), cl.Holds h w) :
    h.ops[w 0]? = some (4, Op.attempt) ∧ h.ops[w 1]? = some (4, Op.ignite) ∧
      h.ops[w 2]? = some (4, Op.callOff) ∧ h.ops[w 3]? = some (4, Op.callOn) := by
  rw [completeReport, forall_mem_append, forall_mem_append, holds_stamps_iff] at hw
  have h4 : (claims delayed).length = 4 := rfl
  exact ⟨hw.1.1 0 (by omega), hw.1.1 1 (by omega), hw.1.1 2 (by omega), hw.1.1 3 (by omega)⟩

/-- **Ignite before callOff: the firing time is `0`.**  All four stamps are `4`; the one clause about the order
of two occurrences decides between the two lawful histories. -/
theorem one_precedence_settles_zero : Field (Admits family igniteFirst) firingTime = {0} := by
  ext d
  constructor
  · rintro ⟨h, ⟨hf, w, hw⟩, rfl⟩
    rw [igniteFirst, forall_mem_append] at hw
    have hat : h ∈ atFour := by
      rw [← admits_complete_eq_atFour]; exact ⟨hf, w, hw.1⟩
    obtain ⟨-, h1, h2, -⟩ := stamps_of_complete hw.1
    have hpre : w 1 < w 2 := (hw.2 (Clause.precedes 1 2) (by simp)).1
    show firingTime h = 0
    rw [firingTime_eq_scan hf]
    rcases ops_atFour hat with ⟨e, -⟩ | ⟨e, -⟩
    · exfalso
      rcases rel_pos (pos_of_map e h1) with ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨hi1, _⟩ <;>
        try exact Op.noConfusion ho
      rcases rel_pos (pos_of_map e h2) with ⟨hi2, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;>
        try exact Op.noConfusion ho
      omega
    · rw [e]; norm_num [Hist.logScan, burnerStep, fireThenRelease]
  · intro hd
    have hd' : d = 0 := hd
    subst hd'
    refine ⟨fireThenRel, ⟨rfl, id, ?_⟩, dur_eq fireThenRel_firing⟩
    rw [igniteFirst, completeReport, forall_mem_append, forall_mem_append, forall_mem_append, holds_stamps_iff,
      holds_distinct_iff, holds_cover_iff]
    refine ⟨⟨⟨fun i _ => rfl, fun i _ j _ hij => hij⟩, fun j hj => ⟨j, hj, rfl⟩⟩, fun cl hcl => ?_⟩
    rw [List.mem_singleton.1 hcl]
    exact ⟨by decide, by show 2 < fireThenRel.ops.length; rw [fireThenRel_ops]; decide⟩

/-- **CallOn before attempt: the firing time is `11`.** -/
theorem one_precedence_settles_eleven : Field (Admits family restoreFirst) firingTime = {11} := by
  ext d
  constructor
  · rintro ⟨h, ⟨hf, w, hw⟩, rfl⟩
    rw [restoreFirst, forall_mem_append] at hw
    have hat : h ∈ atFour := by
      rw [← admits_complete_eq_atFour]; exact ⟨hf, w, hw.1⟩
    obtain ⟨h0, -, -, h3⟩ := stamps_of_complete hw.1
    have hpre : w 3 < w 0 := (hw.2 (Clause.precedes 3 0) (by simp)).1
    show firingTime h = 11
    rw [firingTime_eq_scan hf]
    rcases ops_atFour hat with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; norm_num [Hist.logScan, burnerStep, releaseThenFire]
    · exfalso
      rcases fire_pos (pos_of_map e h3) with ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨hi3, _⟩ <;>
        try exact Op.noConfusion ho
      rcases fire_pos (pos_of_map e h0) with ⟨hi0, _⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ | ⟨_, ho⟩ <;>
        try exact Op.noConfusion ho
      omega
  · intro hd
    have hd' : d = 11 := hd
    subst hd'
    refine ⟨relThenFire, ⟨rfl, fun i => (i + 2) % 4, ?_⟩, dur_eq relThenFire_firing⟩
    rw [restoreFirst, completeReport, forall_mem_append, forall_mem_append, forall_mem_append, holds_stamps_iff,
      holds_distinct_iff, holds_cover_iff]
    refine ⟨⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩, fun j hj => ?_⟩, fun cl hcl => ?_⟩
    · have hi' : i < 4 := hi
      interval_cases i <;> rfl
    · have hi' : i < 4 := hi
      have hj' : j < 4 := hj
      omega
    · have hj' : j < 4 := by rw [relThenFire_ops] at hj; exact hj
      exact ⟨(j + 2) % 4, by show (j + 2) % 4 < 4; omega, by show ((j + 2) % 4 + 2) % 4 = j; omega⟩
    · rw [List.mem_singleton.1 hcl]
      exact ⟨by decide, by show 2 < relThenFire.ops.length; rw [relThenFire_ops]; decide⟩

/-! ### Omission, and the distinct-witness conjecture -/

/-- **Omitted evidence leaves the firing time open**: the two-entry record, read as sound. -/
theorem omitted_field_open :
    Field.Underdetermined (Admits family (soundReport (claims partialRec) : Report ℕ Op Pres)) firingTime := by
  obtain ⟨h1, h2, h3, h4⟩ := omission_leaves_open
  refine ⟨fireThenRel, ⟨rfl, (sound_iff partialRec fireThenRel).2 h1⟩,
    igniteAt 4 (by norm_num) (by norm_num), ⟨rfl, (sound_iff partialRec _).2 fun e he => ?_⟩, ?_⟩
  · have h3' : claims partialRec = (igniteAt 4 (by norm_num) (by norm_num)).ops := h3
    rw [← h3']; exact he
  · rw [h2, h4]; norm_num

/-- A record that reports one attempt twice (two testimonies of one occurrence). -/
def twice : Rec := [⟨4, Op.attempt, 5⟩, ⟨4, Op.attempt, 6⟩]

/-- **The failing control for the distinct-witness reading.**  The record `twice` is `Sound` for the history
with ONE attempt at `4`: the old reading lets both entries report that occurrence.  Under the stricter reading
"every repeated claim has its own occurrence" it is not satisfiable there.  The stricter reading is therefore a
different claim about the recorder (no duplicate testimony), not a consequence of soundness. -/
theorem sound_not_distinct :
    Sound twice (igniteAt 4 (by norm_num) (by norm_num)) ∧
      ¬ Sat (distinctReport (claims twice) : Report ℕ Op Pres) (igniteAt 4 (by norm_num) (by norm_num)) := by
  constructor
  · intro e he
    have he' : e = (4, Op.attempt) := by simpa [claims, twice] using he
    rw [he']
    show ((4 : ℝ), Op.attempt) ∈ [((4 : ℝ), Op.attempt), (4, Op.ignite)]
    simp
  · intro hs
    obtain ⟨i, j, hij, hi, hj⟩ := distinct_pair_needs_two (e := ((4 : ℝ), Op.attempt)) hs
    have key : ∀ k : ℕ, [((4 : ℝ), Op.attempt), (4, Op.ignite)][k]? = some ((4 : ℝ), Op.attempt) → k = 0 := by
      intro k hk
      match k, hk with
      | 0, _ => rfl
      | 1, hk => exact absurd (Prod.mk.inj (Option.some.inj hk)).2 (by decide)
      | n + 2, hk => exact absurd hk (by simp)
    exact hij ((key i hi).trans (key j hj).symm)

/-! ### Admission-time cuts -/

/-- The delayed record with its admission times. -/
def delayedDated : DatedReport ℕ Op Pres :=
  datedStamps [(4, Op.attempt, 5), (4, Op.ignite, 6), (4, Op.callOff, 7), (4, Op.callOn, 8)]

/-- **As of admission time `6` the firing time is open**: the account holds two of the four entries, all about
valid time `4`. -/
theorem held_at_six_open : Field.Underdetermined (Admits family (heldBy 6 delayedDated)) firingTime := by
  have hsat : ∀ h : RCase, ((4 : ℝ), Op.attempt) ∈ h.ops → ((4 : ℝ), Op.ignite) ∈ h.ops →
      Sat (heldBy 6 delayedDated) h := by
    intro h ha hi
    refine (sat_heldBy_datedStamps_iff _ 6 h).2 fun x hx hτ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ha
    · exact hi
    · norm_num at hτ
    · norm_num at hτ
  refine ⟨fireThenRel, ⟨rfl, hsat _ ?_ ?_⟩, igniteAt 4 (by norm_num) (by norm_num), ⟨rfl, hsat _ ?_ ?_⟩, ?_⟩
  · rw [show fireThenRel.ops = _ from fireThenRel_ops]; simp
  · rw [show fireThenRel.ops = _ from fireThenRel_ops]; simp
  · show ((4 : ℝ), Op.attempt) ∈ [((4 : ℝ), Op.attempt), (4, Op.ignite)]; simp
  · show ((4 : ℝ), Op.ignite) ∈ [((4 : ℝ), Op.attempt), (4, Op.ignite)]; simp
  · have e1 : firingTime fireThenRel = 0 := dur_eq fireThenRel_firing
    rw [e1, igniteAt_firing]; norm_num

/-- **As of `8` all four entries are held, and read as sound they still leave it open**; what settles it is the
tie order (`delayed_exact_field`, `one_precedence_settles_zero`), which no admission time supplies. -/
theorem held_at_eight_sound_open :
    Field.Underdetermined (Admits family (heldBy 8 delayedDated)) firingTime := by
  have hsat : ∀ h : RCase, (∀ e ∈ claims delayed, e ∈ h.ops) → Sat (heldBy 8 delayedDated) h := by
    intro h hs
    refine (sat_heldBy_datedStamps_iff _ 8 h).2 fun x hx _ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hs _ (by simp [claims, delayed])
  obtain ⟨hE, hS, -, -⟩ := delayed_record_two_histories
  refine ⟨fireThenRel, ⟨rfl, hsat _ fun e he => ?_⟩, relThenFire, ⟨rfl, hsat _ hS⟩, ?_⟩
  · have hE' : claims delayed = fireThenRel.ops := hE
    rw [← hE']; exact he
  · have e1 : firingTime fireThenRel = 0 := dur_eq fireThenRel_firing
    have e2 : firingTime relThenFire = 11 := dur_eq relThenFire_firing
    rw [e1, e2]; norm_num

/-! ### Timeliness is what makes a held account local -/

/-- Idle over `[0, 2]`. -/
def idleToTwo : Hist fur Ev 0 2 s0 s0 := hold s0_formed (by norm_num) (Hist.done 2 s0 s0_formed)

/-- From `2`: attempt and ignite at `4`. -/
def thenFire : Hist fur Ev 2 15 s0 sR :=
  hold (b := 4) s0_formed (by norm_num) (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
    (hold (b := 15) sR_formed (by norm_num) (Hist.done 15 sR sR_formed))))

/-- From `2`: nothing. -/
def thenIdle : Hist fur Ev 2 15 s0 s0 := hold (b := 15) s0_formed (by norm_num) (Hist.done 15 s0 s0_formed)

/-- An account that, at admission time `1`, already holds an entry about valid time `4`. -/
def foreknown : DatedReport ℕ Op Pres := datedStamps [(4, Op.attempt, 1)]

/-- **An untimely account is not local.**  What `foreknown` holds at admission time `1` is satisfied by one
continuation of the history up to `2` and not by another: it constrains what has not yet happened.  For a timely
stamped account this cannot occur (`timely_stamps_before` with `sat_local`). -/
theorem untimely_not_local :
    Sat (heldBy 1 foreknown) (⟨s0, sR, idleToTwo.append thenFire⟩ : RCase) ∧
      ¬ Sat (heldBy 1 foreknown) (⟨s0, s0, idleToTwo.append thenIdle⟩ : RCase) := by
  constructor
  · refine (sat_heldBy_datedStamps_iff _ 1 _).2 fun x hx _ => ?_
    rw [List.mem_singleton.1 hx]
    show ((4 : ℝ), Op.attempt) ∈ [((4 : ℝ), Op.attempt), (4, Op.ignite)]
    simp
  · intro hs
    have := (sat_heldBy_datedStamps_iff _ 1 _).1 hs (4, Op.attempt, 1) (by simp) (le_refl _)
    exact absurd this (by show ((4 : ℝ), Op.attempt) ∉ ([] : List (ℝ × Op)); simp)

/-- The timely counterpart: the delayed account held at `6` is local to the history before `7`. -/
theorem delayed_held_local {x y z z' : Pres} (p : Hist fur Ev 0 7 x y) (r : Hist fur Ev 7 15 y z)
    (r' : Hist fur Ev 7 15 y z') :
    Sat (heldBy 6 delayedDated) (⟨x, z, p.append r⟩ : RCase) ↔
      Sat (heldBy 6 delayedDated) (⟨x, z', p.append r'⟩ : RCase) := by
  refine sat_local (timely_stamps_before (fun x hx => ?_) (by norm_num : (6 : ℝ) < 7)) p r r'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num

end Furnace

end Cascade.Record
