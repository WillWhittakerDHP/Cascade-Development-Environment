import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Basic

/-!
# Cascade.Listed — guarded verdicts over an explicitly listed finite family

A *listed family* is a finite list `ws : List W` of admissible situations, and a *question* is
any total map `q : W → A` into an arbitrary answer type `A`.  The guarded verdict of `q` over
`ws` is computed from the set of answers that actually occur:

* `noAdmissible` — the family is empty.  This is a guard, never an answer: an empty family
  certifies neither `a` nor its negation;
* `determined a` — the family is nonempty and every member answers `a`;
* `underdetermined l` — at least two different answers occur (`l` lists them, without
  repetition).

Two layers are kept apart:

* `Verdict A` is what the family semantically settles;
* `Outcome A` is what an evaluating *procedure* returned: a verdict, a one-sided answer
  (`a` *if* anything is admissible), or a refusal (`unsupported`, `exhausted`).  A refusal
  carries no semantic information (`unsupported_uninformative`).

Everything here is executable (`List`, `DecidableEq A`), and the evaluator is proved equal to
the declarative guarded semantics (`eval_noAdmissible_iff`, `eval_determined_iff`,
`eval_underdetermined_iff`).  The set-level counterpart, for families that need not be finite or
listed, is the answer field `Cascade.Answer.Field`; `Cascade.Answer.Field.listedEval_determined_iff` and its companions
prove that the two agree on listed families.
-/

namespace Cascade.Listed

/-- Semantic guarded verdict for a question with answer type `A`. -/
inductive Verdict (A : Type) where
  | noAdmissible
  | determined (a : A)
  | underdetermined (possible : List A)
  deriving DecidableEq, Repr

variable {W A : Type} [DecidableEq A]

/-- The possible answers of `q` over the family `ws` (the deduplicated image). -/
def answers (ws : List W) (q : W → A) : List A := (ws.map q).dedup

/-- Executable guarded evaluator. -/
def eval (ws : List W) (q : W → A) : Verdict A :=
  match answers ws q with
  | [] => .noAdmissible
  | [a] => .determined a
  | l => .underdetermined l

theorem mem_answers {ws : List W} {q : W → A} {a : A} :
    a ∈ answers ws q ↔ ∃ w ∈ ws, q w = a := by
  simp [answers]

theorem answers_eq_nil {ws : List W} {q : W → A} : answers ws q = [] ↔ ws = [] := by
  simp [answers]

theorem eval_noAdmissible_iff (ws : List W) (q : W → A) :
    eval ws q = .noAdmissible ↔ ws = [] := by
  unfold eval
  constructor
  · intro h
    split at h
    · exact answers_eq_nil.mp (by assumption)
    · cases h
    · cases h
  · intro h
    have : answers ws q = [] := answers_eq_nil.mpr h
    simp [this]

/-- A determined answer over a listed family: the family is nonempty and every member answers
`a`.  (An empty family determines nothing.) -/
def Determined (ws : List W) (q : W → A) (a : A) : Prop := ws ≠ [] ∧ ∀ w ∈ ws, q w = a

theorem eval_determined_iff (ws : List W) (q : W → A) (a : A) :
    eval ws q = .determined a ↔ Determined ws q a := by
  unfold eval Determined
  constructor
  · intro h
    split at h
    · cases h
    · rename_i hl
      cases h
      have hne : ws ≠ [] := fun e => by simp [answers_eq_nil.mpr e] at hl
      refine ⟨hne, fun w hw => ?_⟩
      have : q w ∈ answers ws q := mem_answers.mpr ⟨w, hw, rfl⟩
      rw [hl] at this; simpa using this
    · cases h
  · rintro ⟨hne, hall⟩
    have hsub : ∀ b ∈ answers ws q, b = a := by
      intro b hb; obtain ⟨w, hw, rfl⟩ := mem_answers.mp hb; exact hall w hw
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil ws hne
    have ha : a ∈ answers ws q := mem_answers.mpr ⟨w0, hw0, hall w0 hw0⟩
    have hnd : (answers ws q).Nodup := List.nodup_dedup _
    have hl : answers ws q = [a] := by
      rcases h : answers ws q with _ | ⟨b, l⟩
      · simp [h] at ha
      · rw [h] at hsub hnd
        have hb := hsub b (by simp)
        subst hb
        cases l with
        | nil => rfl
        | cons c l =>
          have := hsub c (by simp)
          subst this
          simp at hnd
    simp [hl]

theorem eval_underdetermined_iff (ws : List W) (q : W → A) :
    (∃ l, eval ws q = .underdetermined l) ↔ ∃ w ∈ ws, ∃ v ∈ ws, q w ≠ q v := by
  constructor
  · rintro ⟨l, hl⟩
    have hne : ws ≠ [] := fun e => by
      rw [(eval_noAdmissible_iff ws q).mpr e] at hl; cases hl
    obtain ⟨w0, hw0⟩ := List.exists_mem_of_ne_nil ws hne
    by_contra hcon
    have hcon' : ∀ w ∈ ws, ∀ v ∈ ws, q w = q v := by
      intro w hw v hv
      by_contra hne'
      exact hcon ⟨w, hw, v, hv, hne'⟩
    have : eval ws q = .determined (q w0) :=
      (eval_determined_iff _ _ _).mpr ⟨hne, fun w hw => hcon' w hw w0 hw0⟩
    rw [this] at hl; cases hl
  · rintro ⟨w, hw, v, hv, hne⟩
    cases h : eval ws q with
    | noAdmissible => rw [eval_noAdmissible_iff] at h; subst h; simp at hw
    | determined a =>
      rw [eval_determined_iff] at h
      exact absurd ((h.2 w hw).trans (h.2 v hv).symm) hne
    | underdetermined l => exact ⟨l, rfl⟩

/-- The empty family is never answered, for any question and answer type. -/
theorem eval_nil (q : W → A) : eval ([] : List W) q = .noAdmissible := rfl

/-- Asking `q ∘ α` of a family equals asking `q` of the image family. -/
theorem answers_map {V : Type} (ws : List W) (α : W → V) (q : V → A) :
    answers (ws.map α) q = answers ws (q ∘ α) := by
  simp [answers, List.map_map]

theorem eval_map {V : Type} (ws : List W) (α : W → V) (q : V → A) :
    eval (ws.map α) q = eval ws (q ∘ α) := by
  simp [eval, answers_map]

/-- Determined verdicts depend only on which situations are listed, not on order or
multiplicity. -/
theorem determined_congr {ws vs : List W} (h : ∀ x, x ∈ ws ↔ x ∈ vs) (q : W → A) (a : A) :
    eval ws q = .determined a ↔ eval vs q = .determined a := by
  rw [eval_determined_iff, eval_determined_iff]
  unfold Determined
  have hnil : ws = [] ↔ vs = [] := by
    constructor <;> intro e <;> subst e <;> simp_all [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (hnil.mpr e), fun w hw => h2 w ((h w).mpr hw)⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun e => h1 (hnil.mp e), fun w hw => h2 w ((h w).mp hw)⟩

/-- Evaluation depends on the question only through its values on the listed members. -/
theorem eval_congr_question {vs : List W} {f g : W → A} (h : ∀ v ∈ vs, f v = g v) :
    eval vs f = eval vs g := by
  unfold eval answers
  rw [List.map_congr_left h]

/-! ## Agreement of verdicts up to the order of the listed possible answers -/

/-- Two verdicts *agree* when they have the same kind, the same answer if determined, and the same
possible answers if underdetermined: the two lists are permutations of each other.  The list carried by
`underdetermined` records the possible answers in order of first occurrence, so two listings of the
same family can differ in that order, and in nothing else (`eval_agree_of_mem_iff`). -/
def Agree : Verdict A → Verdict A → Prop
  | .noAdmissible, .noAdmissible => True
  | .determined a, .determined b => a = b
  | .underdetermined l, .underdetermined l' => l.Perm l'
  | _, _ => False

instance Agree.decidable : (v w : Verdict A) → Decidable (Agree v w)
  | .noAdmissible, .noAdmissible => isTrue trivial
  | .noAdmissible, .determined _ => isFalse fun h => h
  | .noAdmissible, .underdetermined _ => isFalse fun h => h
  | .determined _, .noAdmissible => isFalse fun h => h
  | .determined a, .determined b => decEq a b
  | .determined _, .underdetermined _ => isFalse fun h => h
  | .underdetermined _, .noAdmissible => isFalse fun h => h
  | .underdetermined _, .determined _ => isFalse fun h => h
  | .underdetermined l, .underdetermined l' => List.decidablePerm l l'

omit [DecidableEq A] in
theorem Agree.refl : ∀ v : Verdict A, Agree v v
  | .noAdmissible => trivial
  | .determined _ => rfl
  | .underdetermined _ => List.Perm.refl _

omit [DecidableEq A] in
theorem Agree.symm : ∀ {v w : Verdict A}, Agree v w → Agree w v
  | .noAdmissible, .noAdmissible, _ => trivial
  | .determined _, .determined _, h => Eq.symm h
  | .underdetermined _, .underdetermined _, h => List.Perm.symm h

omit [DecidableEq A] in
theorem Agree.trans : ∀ {u v w : Verdict A}, Agree u v → Agree v w → Agree u w
  | .noAdmissible, .noAdmissible, .noAdmissible, _, _ => trivial
  | .determined _, .determined _, .determined _, h, h' => Eq.trans h h'
  | .underdetermined _, .underdetermined _, .underdetermined _, h, h' => List.Perm.trans h h'

omit [DecidableEq A] in
/-- Agreement with an underdetermined verdict: the same possible answers, in any order. -/
theorem agree_underdetermined_iff {l l' : List A} :
    Agree (.underdetermined l) (.underdetermined l') ↔ l.Perm l' := Iff.rfl

/-- The list of an underdetermined verdict is the list of possible answers. -/
theorem eval_underdetermined_eq {ws : List W} {q : W → A} {l : List A}
    (h : eval ws q = .underdetermined l) : l = answers ws q := by
  unfold eval at h
  split at h
  · cases h
  · cases h
  · cases h; rfl

/-- **Verdicts depend only on which situations are listed**: up to the order of the listed possible
answers, two listings of the same situations have the same verdict. -/
theorem eval_agree_of_mem_iff {ws vs : List W} (h : ∀ x, x ∈ ws ↔ x ∈ vs) (q : W → A) :
    Agree (eval ws q) (eval vs q) := by
  have hnil : ws = [] ↔ vs = [] := by
    constructor <;> intro e <;> subst e <;> simp_all [List.eq_nil_iff_forall_not_mem]
  have hdet := determined_congr h q
  cases h1 : eval ws q with
  | noAdmissible =>
    rw [eval_noAdmissible_iff] at h1
    have : eval vs q = .noAdmissible := (eval_noAdmissible_iff vs q).mpr (hnil.mp h1)
    rw [this]; trivial
  | determined a =>
    have : eval vs q = .determined a := (hdet a).mp h1
    rw [this]; rfl
  | underdetermined l =>
    have hu : ∃ l, eval ws q = .underdetermined l := ⟨l, h1⟩
    rw [eval_underdetermined_iff] at hu
    obtain ⟨w, hw, v, hv, hne⟩ := hu
    have : ∃ l, eval vs q = .underdetermined l :=
      (eval_underdetermined_iff vs q).mpr ⟨w, (h w).mp hw, v, (h v).mp hv, hne⟩
    obtain ⟨l', hl'⟩ := this
    rw [hl']
    rw [eval_underdetermined_eq h1, eval_underdetermined_eq hl']
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).2 fun a => ?_
    rw [← answers, ← answers, mem_answers, mem_answers]
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x, (h x).mp hx, e⟩, fun ⟨x, hx, e⟩ => ⟨x, (h x).mpr hx, e⟩⟩

/-! ## Procedure outcomes -/

/-- What an evaluating *procedure* returns.  `unsupported` and `exhausted` are not answers;
`oneSided a` means "`a`, *if* anything is admissible" — the honest result of evaluating on a
superset family without certifying that the true family is nonempty. -/
inductive Outcome (A : Type) where
  | verdict (v : Verdict A)
  | oneSided (a : A)
  | unsupported
  | exhausted
  deriving DecidableEq, Repr

/-- Soundness contract of a procedure relative to the semantic evaluator. -/
def Outcome.Sound : Outcome A → List W → (W → A) → Prop
  | .verdict v, ws, q => v = eval ws q
  | .oneSided a, ws, q => ws ≠ [] → eval ws q = .determined a
  | .unsupported, _, _ => True
  | .exhausted, _, _ => True

/-- `unsupported` is sound for *every* family and question: it asserts nothing. -/
theorem unsupported_sound (ws : List W) (q : W → A) :
    (Outcome.unsupported : Outcome A).Sound ws q := trivial

theorem exhausted_sound (ws : List W) (q : W → A) :
    (Outcome.exhausted : Outcome A).Sound ws q := trivial

/-- A refusal cannot be read as a verdict: the same `unsupported` outcome is sound for a
determined family and for an underdetermined one. -/
theorem unsupported_uninformative :
    (Outcome.unsupported : Outcome Bool).Sound [true] id ∧
    (Outcome.unsupported : Outcome Bool).Sound [true, false] id ∧
    eval [true] id = .determined true ∧
    (∃ l, eval [true, false] (id : Bool → Bool) = .underdetermined l) :=
  ⟨unsupported_sound _ _, unsupported_sound _ _, by decide, ⟨[true, false], by decide⟩⟩

/-- **One-sided soundness.**  A determined answer computed on a *superset* family is a sound
`oneSided` answer for the true family. -/
theorem oneSided_of_superset {ws L : List W} (hsub : ∀ w ∈ ws, w ∈ L) {q : W → A} {a : A}
    (h : eval L q = .determined a) : (Outcome.oneSided a : Outcome A).Sound ws q := by
  intro hne
  rw [eval_determined_iff] at h ⊢
  exact ⟨hne, fun w hw => h.2 w (hsub w hw)⟩

/-- … and it may not be upgraded to a verdict: on an empty true family the superset's answer
is wrong (emptiness must be certified separately). -/
theorem oneSided_not_verdict :
    eval [true] (fun _ => true) = .determined true ∧
    eval ([] : List Bool) (fun _ => true) = .noAdmissible := by decide

end Cascade.Listed
