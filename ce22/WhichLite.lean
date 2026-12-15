import Inquiry.Closure

/-!
# CE22.WhichLite — a `which`-only entry that imports only `Inquiry.Closure`

For an application that asks only `which κ p` questions about inputs it builds itself.

* `status I κ p x` — the declarative status of description `x` (the same term as
  `Cascade.Answer.statusSem`; see `CE22.Bridge.status_eq_statusSem`).
* `statusOne` — one relevance-closure search (`Inquiry.closureRun`) on the `which` extension.
* `whichLite` — every declared description in index order; it **stops at the first description
  whose search stops** and reports it (no partial list, no further searches).

Theorems:
* `whichLite_sound` — under `I.checkWF = true` **only** (no `Inquiry.whichOK`), an answer is the
  exact list of declarative statuses.
* `whichLite_stop_exhausted` — a stop is always a resource stop (`exhausted`), never `unsupported`.
* `whichLite_complete` — with no state allowance, `whichLite` always answers, under `checkWF`.
* `CheckedIn` — the obligation `checkWF` carried once with the input, for many questions.
-/

namespace CE22
open Cascade

open Classical in
/-- The declarative status of description `x` (same term as `Cascade.Answer.statusSem`). -/
noncomputable def status (I : Input) (κ p : Fml) (x : Nat) : Verdict :=
  Verdict.ofPoss ⟨decide (∃ W, Admissible I W ∧ Inquiry.WhichHolds I κ p W x),
    decide (∃ W, Admissible I W ∧ ¬ Inquiry.WhichHolds I κ p W x), false⟩

/-- One description's status search by the relevance closure. -/
def statusOne (I : Input) (κ p : Fml) (b : Option Nat) (x : Nat) : Outcome :=
  Inquiry.closureRun (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) b

/-- **A verdict of one status search is the declarative status** — `checkWF` only. -/
theorem statusOne_sound (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    {b : Option Nat} {x : Nat} (hx : x < I.nDesc)
    {v : Verdict} (hv : statusOne I κ p b x = .verdict v) : v = status I κ p x := by
  have hac : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
    have e : (Inquiry.withWhich I κ p).org = I.org := rfl
    rw [e]; exact checkWF_acyclic hwf
  rw [Inquiry.closureRun_sound _ _ b hac hv, semanticAnswer, status, possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · exact decide_eq_decide.mpr (by rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp)
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rw [Inquiry.possible_whichQ_iff I κ p hwf hx]; simp

/-- Walk the descriptions in order; stop at the first search that does not return a verdict. -/
def go (f : Nat → Outcome) : List Nat → Except (Nat × Outcome) (List (Nat × Verdict))
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .verdict v =>
      match go f xs with
      | .ok st => .ok ((x, v) :: st)
      | .error e => .error e
    | o => .error (x, o)

/-- **The `which` entry**: the exact statuses, or the first description whose search stopped. -/
def whichLite (I : Input) (κ p : Fml) (b : Option Nat) : Except (Nat × Outcome) (List (Nat × Verdict)) :=
  go (statusOne I κ p b) (List.range I.nDesc)

theorem go_ok (f : Nat → Outcome) (g : Nat → Verdict) :
    ∀ (xs : List Nat), (∀ x ∈ xs, ∀ v, f x = .verdict v → v = g x) →
      ∀ st, go f xs = .ok st → st = xs.map (fun x => (x, g x))
  | [], _, st, h => by
    simp only [go] at h; cases h; rfl
  | x :: xs, hf, st, h => by
    unfold go at h
    split at h
    · rename_i v hv
      split at h
      · rename_i st' hgo
        cases h
        rw [hf x List.mem_cons_self v hv,
          go_ok f g xs (fun y hy => hf y (List.mem_cons_of_mem _ hy)) st' hgo]
        rfl
      · cases h
    · cases h

theorem go_error (f : Nat → Outcome) :
    ∀ (xs : List Nat) {x : Nat} {o : Outcome}, go f xs = .error (x, o) → x ∈ xs ∧ f x = o ∧ ∀ v, o ≠ .verdict v
  | [], _, _, h => by simp [go] at h
  | y :: ys, x, o, h => by
    unfold go at h
    split at h
    · split at h
      · cases h
      · rename_i e hgo
        cases h
        obtain ⟨hm, hfx, hnv⟩ := go_error f ys hgo
        exact ⟨List.mem_cons_of_mem _ hm, hfx, hnv⟩
    · rename_i o' hno
      cases h
      exact ⟨List.mem_cons_self, rfl, fun v hv => hno v hv⟩

theorem go_total (f : Nat → Outcome) (g : Nat → Verdict) :
    ∀ (xs : List Nat), (∀ x ∈ xs, f x = .verdict (g x)) → go f xs = .ok (xs.map fun x => (x, g x))
  | [], _ => rfl
  | x :: xs, h => by
    unfold go
    rw [h x List.mem_cons_self, go_total f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

/-- **Soundness, under `checkWF` alone.**  `Inquiry.whichOK` is not a hypothesis. -/
theorem whichLite_sound (I : Input) (κ p : Fml) (b : Option Nat) (hwf : I.checkWF = true)
    {st : List (Nat × Verdict)} (h : whichLite I κ p b = .ok st) :
    st = (List.range I.nDesc).map fun x => (x, status I κ p x) :=
  go_ok _ _ _ (fun x hx v hv => statusOne_sound I κ p hwf (List.mem_range.mp hx) hv) st h

/-- A stop is always a resource stop: the closure search never reports `unsupported`. -/
theorem whichLite_stop_exhausted (I : Input) (κ p : Fml) (b : Option Nat) {x : Nat} {o : Outcome}
    (h : whichLite I κ p b = .error (x, o)) : x < I.nDesc ∧ ∃ k i, o = .exhausted k i := by
  obtain ⟨hm, hfx, hnv⟩ := go_error _ _ h
  refine ⟨List.mem_range.mp hm, ?_⟩
  cases o with
  | verdict v => exact absurd rfl (hnv v)
  | unsupported r =>
    exfalso
    have : statusOne I κ p b x ≠ .unsupported r := by
      unfold statusOne
      rw [Inquiry.closureRun_eq]; exact Inquiry.closureCore_ne_unsupported _ _ _ _ _ _ r
    exact this hfx
  | exhausted k i => exact ⟨k, i, rfl⟩

/-- **Completeness**: with no state allowance `whichLite` always answers (under `checkWF`). -/
theorem whichLite_complete (I : Input) (κ p : Fml) (hwf : I.checkWF = true) :
    whichLite I κ p none = .ok ((List.range I.nDesc).map fun x => (x, status I κ p x)) := by
  unfold whichLite
  apply go_total
  intro x hx
  have hac : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := by
    have e : (Inquiry.withWhich I κ p).org = I.org := rfl
    rw [e]; exact checkWF_acyclic hwf
  have hrun := Inquiry.closureRun_complete (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) hac
  have hv : statusOne I κ p none x = .verdict _ := hrun
  rw [hv, statusOne_sound I κ p hwf (List.mem_range.mp hx) hv]

/-- An input built by the application, with the proof of its one obligation, carried once. -/
structure CheckedIn where
  input : Input
  wf : input.checkWF = true

/-- Check once (at runtime, for inputs built at runtime). -/
def check (I : Input) : Option CheckedIn :=
  if h : I.checkWF = true then some ⟨I, h⟩ else none

/-- Many questions about one checked input: no further validation at all. -/
def CheckedIn.which (C : CheckedIn) (κ p : Fml) (b : Option Nat) :
    Except (Nat × Outcome) (List (Nat × Verdict)) :=
  whichLite C.input κ p b

theorem CheckedIn.which_sound (C : CheckedIn) (κ p : Fml) (b : Option Nat)
    {st : List (Nat × Verdict)} (h : C.which κ p b = .ok st) :
    st = (List.range C.input.nDesc).map fun x => (x, status C.input κ p x) :=
  whichLite_sound _ _ _ _ C.wf h

end CE22
