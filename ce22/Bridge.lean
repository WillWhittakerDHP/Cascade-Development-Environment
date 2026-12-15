import Cascade.Ask
import WhichLite

/-!
# CE22.Bridge — the light entry against the library's `which` route and the public entry

This module is for the reader, not for the application: it imports `Cascade.Ask` (the heavy
public entry) to show that `CE22.whichLite` gives **the same answers under the same answering
condition** as the library's question-directed `which` route, and therefore as the public entry.

* `status_eq_statusSem` — `CE22.status` is `Cascade.Answer.statusSem` (definitionally).
* `whichLite_correct` — `whichLite` answers satisfy `Cascade.Answer.WhichCorrect`, under `checkWF` only.
* `whichLite_iff_whichExec` — **no hypotheses**: `whichLite I κ p (some n) = .ok st` iff the library's
  closure route `Cascade.Answer.whichExec n ⟨I, κ, p⟩ = .answer st`.
* `strict_iff` — the public entry under `AskPolicy.strict` answers a `which` question with `st` iff
  validation passes and `whichLite` at the strict policy's state allowance answers with `st`.
* `default_of_lite` — if `whichLite` answers at the default allowance and validation passes, the public
  entry `Cascade.ask` answers with the same list (through the `which/status` route).
* `ask_agrees` — any answer of `Cascade.ask` equals any answer of `whichLite` (at any allowance),
  given `checkWF`.
-/

namespace CE22
open Cascade Cascade.Answer

theorem status_eq_statusSem : status = statusSem := rfl

theorem whichLite_correct (a : WhichAsk) (b : Option Nat) (hwf : a.I.checkWF = true)
    {st : List (Nat × Verdict)} (h : whichLite a.I a.qual a.body b = .ok st) : WhichCorrect a st :=
  whichLite_sound a.I a.qual a.body b hwf h

theorem go_ok_iff (f : Nat → Outcome) :
    ∀ (xs : List Nat) (st : List (Nat × Verdict)),
      go f xs = .ok st ↔
        (∀ x ∈ xs, Inquiry.isVerdict (f x) = true) ∧ st = xs.map (fun x => (x, verdictOf (f x)))
  | [], st => by
    simp only [go, List.not_mem_nil, false_imp_iff, imp_true_iff, List.map_nil, true_and]
    constructor
    · intro h; cases h; rfl
    · intro h; rw [h]
  | x :: xs, st => by
    constructor
    · intro h
      unfold go at h
      cases hfx : f x with
      | verdict v =>
        rw [hfx] at h
        simp only at h
        cases hgo : go f xs with
        | ok st' =>
          rw [hgo] at h
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨hall, hst⟩ := (go_ok_iff f xs st').mp hgo
          refine ⟨?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · rw [hfx]; rfl
            · exact hall y hy
          · rw [List.map_cons, hst, hfx]; rfl
        | error e => rw [hgo] at h; cases h
      | unsupported r => rw [hfx] at h; cases h
      | exhausted k i => rw [hfx] at h; cases h
    · rintro ⟨hall, rfl⟩
      have hx := hall x List.mem_cons_self
      have ih := (go_ok_iff f xs _).mpr ⟨fun y hy => hall y (List.mem_cons_of_mem _ hy), rfl⟩
      unfold go
      cases hfx : f x with
      | verdict v => simp only [ih, List.map_cons, hfx]; rfl
      | unsupported r => rw [hfx] at hx; cases hx
      | exhausted k i => rw [hfx] at hx; cases hx

theorem statusExec_answer_iff (f : Nat → Outcome) (xs : List Nat) (st : List (Nat × Verdict)) :
    statusExec (xs.map fun x => (x, f x)) = .answer st ↔
      (∀ x ∈ xs, Inquiry.isVerdict (f x) = true) ∧ st = xs.map (fun x => (x, verdictOf (f x))) := by
  unfold statusExec
  split
  · rename_i hnone
    have hall := firstStop_none hnone
    simp only [RouteOut.answer.injEq, List.map_map]
    constructor
    · intro h
      refine ⟨fun x hx => hall _ (List.mem_map_of_mem (f := fun x => (x, f x)) hx), ?_⟩
      rw [← h]; rfl
    · rintro ⟨-, rfl⟩; rfl
  all_goals
    rename_i x o hs
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    have hm := List.mem_of_find?_eq_some hs
    have hn := List.find?_some hs
    simp only [List.mem_map] at hm
    obtain ⟨y, hy, hye⟩ := hm
    have := hall y hy
    rw [← hye] at hn
    simp [this] at hn

/-- **The light entry and the library's closure route answer alike** — no hypotheses. -/
theorem whichLite_iff_whichExec (n : Nat) (a : WhichAsk) (st : List (Nat × Verdict)) :
    whichLite a.I a.qual a.body (some n) = .ok st ↔ whichExec n a = .answer st := by
  unfold whichLite whichExec statusList
  rw [go_ok_iff, statusExec_answer_iff]
  rfl

theorem strict_toSearchPolicy :
    AskPolicy.strict.toSearchPolicy = { SearchPolicy.default with fallback := false } := rfl

/-- **The strict public entry is `whichLite` plus validation.** -/
theorem strict_iff (a : WhichAsk) (st : List (Nat × Verdict)) :
    (∃ r, askWith AskPolicy.strict (.which a) = .which (.answered st r)) ↔
      (a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true) ∧
        whichLite a.I a.qual a.body (some AskPolicy.strict.states) = .ok st := by
  rw [whichLite_iff_whichExec]
  simp only [askWith, AskSetting.which, AskSetting.ask, Setting.askWith, Setting.which, whichRoutes,
    strict_toSearchPolicy, dispatch, validateWhich, Reply.which.injEq]
  by_cases hwf : a.I.checkWF = true <;> by_cases hw : Inquiry.whichOK a.I a.qual a.body = true <;>
    simp [hwf, hw, tryRoutes, whichStatusRoute]
  constructor
  · rintro ⟨r, h⟩
    split at h
    · rename_i st' he; cases h; exact he
    · cases h
  · intro h; exact ⟨.status, by rw [h]⟩

/-- **If `whichLite` answers at the default allowance, so does `Cascade.ask`, with the same list.** -/
theorem default_of_lite (a : WhichAsk) (st : List (Nat × Verdict))
    (hv : a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true)
    (h : whichLite a.I a.qual a.body (some SearchPolicy.default.states) = .ok st) :
    ask (.which a) = .which (.answered st .status) := by
  rw [whichLite_iff_whichExec] at h
  have hf : AskPolicy.default.toSearchPolicy.fallback = true := rfl
  have e : AskPolicy.default.toSearchPolicy.states = SearchPolicy.default.states := rfl
  simp only [ask, askWith, AskSetting.which, AskSetting.ask, Setting.askWith, Setting.which, whichRoutes,
    dispatch, validateWhich, hv.1, hv.2, ite_true, hf, e, List.cons_append, List.nil_append, tryRoutes,
    whichStatusRoute, Bool.and_self, h]

/-- **Any answer of the public entry is the answer of `whichLite`**, at any allowance. -/
theorem ask_agrees (a : WhichAsk) (hwf : a.I.checkWF = true) {st st' : List (Nat × Verdict)} {r : WhichRoute}
    (b : Option Nat) (h : ask (.which a) = .which (.answered st r))
    (h' : whichLite a.I a.qual a.body b = .ok st') : st = st' :=
  whichCorrect_functional a _ _ (ask_sound_which h) (whichLite_correct a b hwf h')

end CE22
