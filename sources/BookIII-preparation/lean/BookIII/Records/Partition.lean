import BookIII.Source.G47Partition
import Mathlib.Tactic.Linarith
import Mathlib.Order.Basic

/-!
# BookIII.Records.Partition — a bounded evaluation of a record, and what carries from Generalization 47

Generalization 47 (`Preservation.Attributed.G47.Part`, excerpted verbatim in `BookIII.Source.G47Partition`)
proved, for the attributed-record evaluator of the earlier corpus, that the evaluator reads a valid time only
through comparisons with finitely many breakpoints, so its result is constant on the order-type classes of the
breakpoints and one representative per class suffices.  Its evaluator and its record are not Book III's.  This
module says what carries to the constraint recorder, with the premise it needs, and gives a concrete bounded
evaluator with a correctness result.

**What carries, with its premise.**
* `ComparesOnly B f` — the premise: `f` reads its time argument only through comparisons with `B`.
  `eval_at_rep`, `finite_table`: then `f v = f (rep B v)`, and every value of `f` is one of the at most
  `2 |B| + 1` values at `reps B` (G47's `rep`, `reps`, `rep_sameSide`, `rep_mem_reps`, used unchanged).
  The premise is not automatic: `not_comparesOnly_parity` is a function of time no finite set of breakpoints
  tabulates.  And the representatives are those of DISCRETE time (`rep` uses `m + 1`); for real valid times the
  classes are the same, the representatives are not, and nothing here chooses them.
* **Record time and valid time are separate partitions here.**  `statusHeld_comparesOnly_admission`,
  `statusHeld_comparesOnly_valid`: what the account answers as of admission time `τ` about valid time `s` reads
  `τ` only through the admission times and `s` only through the valid times of what is held.  G47's DIAGONAL
  (an act performed at record time `r` serves only the valid time `v = r`, so `r` is a valid-time breakpoint)
  has no counterpart, because no clause of the constraint recorder refers to its own admission time.  A clause
  that did ("as observed now") would need its admission time added to the valid-time breakpoints.
* G47's `pRec_append_only` and `pRec_local` correspond to `Cascade.Record.heldBy_mono` and
  `Cascade.Record.heldBy_local`; its "row written from the strict pre-attempt log" to
  `Cascade.Record.sat_local` under timeliness (`Cascade.Record.timely_stamps_before`).
* NOT carried: the menu certificate (`classCert`, `coveredG_fixed_rep`) and the partition record (`pRec`,
  `proj_pRec`, `two_cut_part`).  They are about G35's menu record and G28's attempt keys, which Book III does not
  have.  `Partition.lean` itself was not rebuilt: its imports are outside the supplied tree
  (`CROSSWALK/G47_NOTE.md`).

**A bounded evaluator.**  Concrete record data: dated looks at one condition, in discrete time, read under the
single-onset law (`Compat`).  `status L s` answers "present at `s`?" with `some true`, `some false` or `none`.
* `status_true_sound`, `status_false_sound`, `status_none_open` — it is correct and complete: a definite answer
  holds for every compatible onset, and `none` means both answers occur (whenever the looks are consistent).
* `status_comparesOnly` — it satisfies the premise, so `status_at_rep` tabulates it on `reps`.
-/

set_option autoImplicit false

namespace Cascade.Record.Bounded

open Preservation.Attributed.G47.Part

/-- **The premise of the partition**: `f` reads a time only through comparisons with the breakpoints `B`. -/
def ComparesOnly {α : Type} (B : List ℕ) (f : ℕ → α) : Prop := ∀ w w', SameSide B w w' → f w = f w'

/-- Under the premise, the value at any time is the value at its class representative. -/
theorem eval_at_rep {α : Type} {B : List ℕ} {f : ℕ → α} (hf : ComparesOnly B f) (v : ℕ) : f v = f (rep B v) :=
  hf v _ (rep_sameSide B v)

/-- So `f` has at most the finitely many values it takes on `reps B`. -/
theorem finite_table {α : Type} {B : List ℕ} {f : ℕ → α} (hf : ComparesOnly B f) (v : ℕ) :
    f v ∈ (reps B).map f :=
  List.mem_map.2 ⟨rep B v, rep_mem_reps B v, (eval_at_rep hf v).symm⟩

theorem le_foldr_max : ∀ (B : List ℕ) (b : ℕ), b ∈ B → b ≤ B.foldr max 0
  | [], _, hb => absurd hb List.not_mem_nil
  | c :: B, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max B b hb) (Nat.le_max_right _ _)

/-- **The premise can fail.**  The parity of a time is constant on no finite order-type partition: beyond the
largest breakpoint all times are in one class. -/
theorem not_comparesOnly_parity (B : List ℕ) : ¬ ComparesOnly B (fun v => v % 2) := by
  intro h
  have hs : SameSide B (B.foldr max 0 + 1) (B.foldr max 0 + 2) := fun b hb => by
    have := le_foldr_max B b hb
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun e => by omega, fun e => by omega⟩⟩
  have := h _ _ hs
  simp only at this
  omega

/-! ## Dated looks under the single-onset law -/

/-- A look: a valid time and whether the condition was present. -/
abbrev Look := ℕ × Bool

/-- **The law and the evidence together**: the onset `o` (present from `o` on, never lost) agrees with every
look. -/
def Compat (L : List Look) (o : ℕ) : Prop := ∀ l ∈ L, (l.2 = true ↔ o ≤ l.1)

/-- The question: is the condition present at `s`, for onset `o`. -/
def presentAt (s o : ℕ) : Bool := decide (o ≤ s)

/-- **The bounded evaluator.**  Present at `s` if some look found it present no later than `s`; absent if some
look found it absent no earlier than `s`; otherwise no answer. -/
def status (L : List Look) (s : ℕ) : Option Bool :=
  if L.any (fun l => l.2 && decide (l.1 ≤ s)) then some true
  else if L.any (fun l => !l.2 && decide (s ≤ l.1)) then some false
  else none

theorem status_true_sound {L : List Look} {s : ℕ} (h : status L s = some true) {o : ℕ} (ho : Compat L o) :
    presentAt s o = true := by
  unfold status at h
  split at h
  · rename_i hany
    obtain ⟨l, hl, hc⟩ := List.any_eq_true.1 hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact decide_eq_true (Nat.le_trans ((ho l hl).1 hc.1) hc.2)
  · split at h <;> simp at h

theorem status_false_sound {L : List Look} {s : ℕ} (h : status L s = some false) {o : ℕ} (ho : Compat L o) :
    presentAt s o = false := by
  unfold status at h
  split at h
  · simp at h
  · split at h
    · rename_i hany
      obtain ⟨l, hl, hc⟩ := List.any_eq_true.1 hany
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      have hno : ¬ o ≤ l.1 := fun hle => by
        have := (ho l hl).2 hle
        rw [hc.1] at this
        exact Bool.noConfusion this
      exact decide_eq_false (by omega)
    · simp at h

/-- **Completeness.**  When the evaluator gives no answer and the looks are consistent, both answers occur among
the compatible onsets. -/
theorem status_none_open {L : List Look} {s : ℕ} (h : status L s = none) {o : ℕ} (ho : Compat L o) :
    ∃ o₁ o₂, Compat L o₁ ∧ Compat L o₂ ∧ presentAt s o₁ = true ∧ presentAt s o₂ = false := by
  unfold status at h
  split at h
  · simp at h
  · rename_i h1
    split at h
    · simp at h
    · rename_i h2
      have hpos : ∀ l ∈ L, l.2 = true → s < l.1 := fun l hl ht => by
        by_contra hle
        exact h1 (List.any_eq_true.2 ⟨l, hl, by simp [ht, Nat.le_of_not_lt hle]⟩)
      have hneg : ∀ l ∈ L, l.2 = false → l.1 < s := fun l hl hf => by
        by_contra hle
        exact h2 (List.any_eq_true.2 ⟨l, hl, by simp [hf, Nat.le_of_not_lt hle]⟩)
      refine ⟨min o s, max o (s + 1), fun l hl => ?_, fun l hl => ?_, decide_eq_true (Nat.min_le_right _ _),
        decide_eq_false (by omega)⟩
      · constructor
        · intro ht
          exact Nat.le_trans (Nat.min_le_left _ _) ((ho l hl).1 ht)
        · intro hle
          cases hb : l.2 with
          | true => rfl
          | false =>
            have h3 := hneg l hl hb
            have h4 : ¬ o ≤ l.1 := fun hh => by
              have := (ho l hl).2 hh
              rw [hb] at this
              exact Bool.noConfusion this
            omega
      · constructor
        · intro ht
          have := (ho l hl).1 ht
          have := hpos l hl ht
          omega
        · intro hle
          exact (ho l hl).2 (Nat.le_trans (Nat.le_max_left _ _) hle)

theorem any_congr_mem {α : Type} (f g : α → Bool) : ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.any_cons, List.any_cons, h a List.mem_cons_self,
      any_congr_mem f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **The evaluator reads the question's time only through comparisons with the look times.** -/
theorem status_comparesOnly (L : List Look) : ComparesOnly (L.map Prod.fst) (status L) := by
  intro w w' hs
  have h1 : L.any (fun l => l.2 && decide (l.1 ≤ w)) = L.any (fun l => l.2 && decide (l.1 ≤ w')) :=
    any_congr_mem _ _ L fun l hl => by rw [hs.dle (List.mem_map_of_mem hl)]
  have h2 : L.any (fun l => !l.2 && decide (w ≤ l.1)) = L.any (fun l => !l.2 && decide (w' ≤ l.1)) :=
    any_congr_mem _ _ L fun l hl => by
      have hb := (hs l.1 (List.mem_map_of_mem hl)).1
      have : decide (w ≤ l.1) = decide (w' ≤ l.1) := by
        rw [decide_eq_decide]
        constructor <;> intro h <;> omega
      rw [this]
  unfold status
  rw [h1, h2]

/-- So the answer at every valid time is the answer at its representative. -/
theorem status_at_rep (L : List Look) (s : ℕ) : status L s = status L (rep (L.map Prod.fst) s) :=
  eval_at_rep (status_comparesOnly L) s

/-! ## Admission time -/

/-- A look with the time the account admitted it. -/
abbrev DatedLook := Look × ℕ

/-- The looks held as of admission time `τ`. -/
def held (R : List DatedLook) (τ : ℕ) : List Look := (R.filter fun e => decide (e.2 ≤ τ)).map Prod.fst

/-- What the account answers, as of admission time `τ`, about valid time `s`. -/
def statusHeld (R : List DatedLook) (τ s : ℕ) : Option Bool := status (held R τ) s

theorem filter_congr_mem {α : Type} (f g : α → Bool) : ∀ (l : List α), (∀ a ∈ l, f a = g a) →
    l.filter f = l.filter g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons, List.filter_cons, h a List.mem_cons_self,
      filter_congr_mem f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- **The admission time is read only through the admission times of the entries.** -/
theorem statusHeld_comparesOnly_admission (R : List DatedLook) (s : ℕ) :
    ComparesOnly (R.map Prod.snd) (fun τ => statusHeld R τ s) := by
  intro τ τ' hs
  have : held R τ = held R τ' := by
    unfold held
    rw [filter_congr_mem _ _ R fun e he => hs.dle (List.mem_map_of_mem he)]
  show status (held R τ) s = status (held R τ') s
  rw [this]

/-- **The valid time is read only through the valid times of the entries**, whatever the admission cut. -/
theorem statusHeld_comparesOnly_valid (R : List DatedLook) (τ : ℕ) :
    ComparesOnly (R.map fun e => e.1.1) (statusHeld R τ) := by
  intro w w' hs
  refine status_comparesOnly (held R τ) w w' (hs.mono fun b hb => ?_)
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hb
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
  exact List.mem_map.2 ⟨e, (List.mem_filter.1 he).1, rfl⟩

/-- A worked record: absent at valid time `2` (admitted at `3`), present at valid time `7` (admitted at `9`). -/
def frost : List DatedLook := [((2, false), 3), ((7, true), 9)]

/-- **The whole table, from the representatives.**  As of admission time `5` only the first look is held: absent
up to `2`, no answer after.  As of `9` both are held: absent up to `2`, open from `3` to `6`, present from `7`. -/
theorem frost_table :
    (reps [2, 7]).map (statusHeld frost 5) = [some false, some false, none, none, none] ∧
      (reps [2, 7]).map (statusHeld frost 9) = [some false, some false, some true, none, some true] := by
  decide

end Cascade.Record.Bounded
