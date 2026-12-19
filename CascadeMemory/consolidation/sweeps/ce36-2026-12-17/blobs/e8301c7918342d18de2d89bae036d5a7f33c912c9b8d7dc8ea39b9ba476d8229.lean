import Cascade.Semantics
import Cascade.Listed

/-!
# Cascade.Exact — the declarative answer from a finite list of interpretations

The admissible family of a core input is never finite (worlds are arbitrary functions), so the
declarative answer `semanticAnswer` is not computed by enumeration.  It *can* be computed from any
finite list of admissible interpretations that is **answer-exact**: every admissible
interpretation gives the answer of some listed one (`AnswerExact`, `semanticAnswer_of_exact`).
On such a list the declarative answer is the verdict of the generic listed evaluator
(`semanticAnswer_listedEval`).

A Boolean question over any listed model encodes a polar question when the encoded family is
answer-exact (`Translates`); then the model's verdicts are the core's
(`translate_determined`, `translate_underdetermined`).  `cover_tt` and `cover_tt_const` are the
usual ways to establish answer-exactness for presupposition-free questions.
-/

namespace Cascade

/-- Which answers occur in a finite list. -/
def possOfList (l : List Ans) : Poss := ⟨l.contains .yes, l.contains .no, l.contains .inapplicable⟩

theorem possOfList_has (l : List Ans) (a : Ans) : (possOfList l).has a = l.contains a := by
  cases a <;> rfl

theorem contains_iff (l : List Ans) (a : Ans) : l.contains a = true ↔ a ∈ l := by
  simp

/-- On any listed family and `Ans`-valued question, the generic listed evaluator and the
classification `Verdict.ofPoss` agree on emptiness … -/
theorem listedEval_noAdmissible_iff {V : Type} (ws : List V) (f : V → Ans) :
    Listed.eval ws f = .noAdmissible ↔
      Verdict.ofPoss (possOfList (ws.map f)) = .noAdmissible := by
  rw [Listed.eval_noAdmissible_iff, Verdict.ofPoss_noAdmissible_iff]
  constructor
  · rintro rfl; simp [possOfList]
  · rintro ⟨h1, h2, h3⟩
    cases ws with
    | nil => rfl
    | cons w ws' =>
      exfalso
      simp only [possOfList, List.map_cons] at h1 h2 h3
      cases hw : f w <;> simp_all

-- REUSE whole-goal probe: Cascade.listedEval_determined_iff
set_option maxHeartbeats 80000 in
#time example {V : Type} (ws : List V) (f : V → Ans) (a : Ans) :
    Listed.eval ws f = .determined a ↔
      Verdict.ofPoss (possOfList (ws.map f)) = .determined a := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.listedEval_determined_iff
/-- … and on determined answers. -/
theorem listedEval_determined_iff {V : Type} (ws : List V) (f : V → Ans) (a : Ans) :
    Listed.eval ws f = .determined a ↔
      Verdict.ofPoss (possOfList (ws.map f)) = .determined a := by
  rw [Listed.eval_determined_iff, Verdict.ofPoss_determined_iff]
  simp only [possOfList_has, Listed.Determined, contains_iff]
  constructor
  · rintro ⟨hne, hall⟩ b
    constructor
    · intro hb; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb; exact hall w hw
    · rintro rfl
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil ws hne
      exact List.mem_map.mpr ⟨w, hw, hall w hw⟩
  · intro h
    have ha : a ∈ ws.map f := (h a).mpr rfl
    refine ⟨fun e => by subst e; simp at ha, fun w hw => ?_⟩
    exact (h (f w)).mp (List.mem_map_of_mem hw)

/-- A finite list of interpretations is *answer-exact* for `q` on `I`: every listed one is
admissible and every admissible interpretation gives the answer of some listed one.  (The
admissible family is never finite — `val` and `ex` are arbitrary functions — so exactness is about
answers, not about the family.) -/
structure AnswerExact (I : Input) (q : Question) (ws : List World) : Prop where
  adm : ∀ W ∈ ws, Admissible I W
  cover : ∀ W, Admissible I W → ∃ W' ∈ ws, answerOf I q W' = answerOf I q W

theorem possible_iff_of_exact {I : Input} {q : Question} {ws : List World}
    (h : AnswerExact I q ws) (a : Ans) : PossibleAns I q a ↔ a ∈ ws.map (answerOf I q) := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨W', hW', e⟩ := h.cover W hW
    exact List.mem_map.mpr ⟨W', hW', e⟩
  · intro ha
    obtain ⟨W, hW, rfl⟩ := List.mem_map.mp ha
    exact ⟨W, h.adm W hW, rfl⟩

/-- **Finite computation of the declarative answer** from any answer-exact list. -/
theorem semanticAnswer_of_exact {I : Input} {q : Question} {ws : List World}
    (h : AnswerExact I q ws) :
    semanticAnswer I q = Verdict.ofPoss (possOfList (ws.map (answerOf I q))) := by
  have key : ∀ a, (possSem I q).has a = (possOfList (ws.map (answerOf I q))).has a := by
    intro a
    rw [Bool.eq_iff_iff, possSem_has, possOfList_has, contains_iff]
    exact possible_iff_of_exact h a
  have e : possSem I q = possOfList (ws.map (answerOf I q)) := by
    have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
    simp only [Poss.has] at k1 k2 k3
    cases h1 : possSem I q; cases h2 : possOfList (ws.map (answerOf I q))
    simp_all
  rw [semanticAnswer, e]

/-- On an answer-exact list the declarative answer is the listed evaluator's verdict. -/
theorem semanticAnswer_listedEval {I : Input} {q : Question} {ws : List World}
    (h : AnswerExact I q ws) (a : Ans) :
    semanticAnswer I q = .determined a ↔ Listed.eval ws (answerOf I q) = .determined a := by
  rw [semanticAnswer_of_exact h, listedEval_determined_iff]

theorem semanticAnswer_listedEval_noAdmissible {I : Input} {q : Question} {ws : List World}
    (h : AnswerExact I q ws) :
    semanticAnswer I q = .noAdmissible ↔ Listed.eval ws (answerOf I q) = .noAdmissible := by
  rw [semanticAnswer_of_exact h, listedEval_noAdmissible_iff]

/-! ### Boolean questions over a listed model, read in the core -/

/-- Polar answers of a Boolean question. -/
def boolAns (b : Bool) : Ans := if b then .yes else .no

theorem boolAns_injective : Function.Injective boolAns := by
  intro a b h; cases a <;> cases b <;> simp_all [boolAns]

theorem verdict_under_iff (v : Verdict) :
    (∃ p, v = .underdetermined p) ↔ v ≠ .noAdmissible ∧ ∀ a, v ≠ .determined a := by
  cases v <;> simp

theorem listedVerdict_under_iff {A : Type} (v : Listed.Verdict A) :
    (∃ l, v = .underdetermined l) ↔ v ≠ .noAdmissible ∧ ∀ a, v ≠ .determined a := by
  cases v <;> simp

/-- **Encoding contract.**  A Boolean question `f` over a listed model `vs` *encodes* the polar
question `q` on input `I` along a map `enc` of model elements to interpretations, when the encoded
family is answer-exact and each encoded element answers as `f` does.  Verdicts computed on the
listed model then transfer to the core (`translate_determined`, `translate_underdetermined`). -/
structure Translates {V : Type} (I : Input) (q : Question) (vs : List V) (enc : V → World)
    (f : V → Bool) : Prop where
  exact : AnswerExact I q (vs.map enc)
  ans : ∀ v ∈ vs, answerOf I q (enc v) = boolAns (f v)

theorem Translates.eval_eq {V : Type} {I : Input} {q : Question} {vs : List V} {enc : V → World}
    {f : V → Bool} (h : Translates I q vs enc f) :
    Listed.eval (vs.map enc) (answerOf I q) = Listed.eval vs (boolAns ∘ f) := by
  rw [Listed.eval_map]
  exact Listed.eval_congr_question (fun v hv => h.ans v hv)

/-- A determined verdict of the listed model is the core's determined answer. -/
theorem translate_determined {V : Type} {I : Input} {q : Question} {vs : List V}
    {enc : V → World} {f : V → Bool} (h : Translates I q vs enc f) (b : Bool) :
    Listed.eval vs f = .determined b ↔ semanticAnswer I q = .determined (boolAns b) := by
  rw [semanticAnswer_listedEval h.exact, h.eval_eq, Listed.eval_determined_iff,
    Listed.eval_determined_iff]
  unfold Listed.Determined
  constructor
  · rintro ⟨hne, hall⟩; exact ⟨hne, fun v hv => by simp [hall v hv]⟩
  · rintro ⟨hne, hall⟩; exact ⟨hne, fun v hv => boolAns_injective (hall v hv)⟩

-- REUSE whole-goal probe: Cascade.translate_underdetermined
set_option maxHeartbeats 80000 in
#time example {V : Type} {I : Input} {q : Question} {vs : List V}
    {enc : V → World} {f : V → Bool} (h : Translates I q vs enc f) :
    (∃ l, Listed.eval vs f = .underdetermined l) ↔ ∃ p, semanticAnswer I q = .underdetermined p := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.translate_underdetermined
/-- An underdetermined verdict of the listed model is the core's underdetermined answer. -/
theorem translate_underdetermined {V : Type} {I : Input} {q : Question} {vs : List V}
    {enc : V → World} {f : V → Bool} (h : Translates I q vs enc f) :
    (∃ l, Listed.eval vs f = .underdetermined l) ↔ ∃ p, semanticAnswer I q = .underdetermined p := by
  rw [Listed.eval_underdetermined_iff]
  have e1 : (∃ w ∈ vs, ∃ v ∈ vs, f w ≠ f v) ↔ ∃ w ∈ vs, ∃ v ∈ vs, (boolAns ∘ f) w ≠ (boolAns ∘ f) v := by
    simp only [Function.comp, ne_eq, boolAns_injective.eq_iff]
  rw [e1, ← Listed.eval_underdetermined_iff, listedVerdict_under_iff, verdict_under_iff,
    ← h.eval_eq]
  simp only [ne_eq, semanticAnswer_listedEval_noAdmissible h.exact, semanticAnswer_listedEval h.exact]

/-- Answer of a presupposition-free polar question. -/
theorem answerOf_tt_boolAns (I : Input) (φ : Fml) (W : World) :
    answerOf I ⟨.tt, φ⟩ W = boolAns (@decide (fsem I W I.laws [] φ) (Classical.propDecidable _)) := by
  unfold answerOf boolAns
  have : fsem I W I.laws [] Fml.tt := by rw [fsem]; trivial
  simp only [this, ite_true]
  by_cases h : fsem I W I.laws [] φ <;> simp [h]

theorem answerOf_tt_of (I : Input) (φ : Fml) (W : World) (b : Bool)
    (h : fsem I W I.laws [] φ ↔ b = true) : answerOf I ⟨.tt, φ⟩ W = boolAns b := by
  rw [answerOf_tt_boolAns]; congr 1; cases b <;> simp_all

-- REUSE whole-goal probe: Cascade.cover_tt
set_option maxHeartbeats 80000 in
#time example {I : Input} {φ : Fml} {ws : List World}
    (h1 : ∃ W ∈ ws, fsem I W I.laws [] φ) (h2 : ∃ W ∈ ws, ¬ fsem I W I.laws [] φ) :
    ∀ W, Admissible I W → ∃ W' ∈ ws, answerOf I ⟨.tt, φ⟩ W' = answerOf I ⟨.tt, φ⟩ W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.cover_tt
/-- Cover lemma for presupposition-free questions: one listed world each way suffices. -/
theorem cover_tt {I : Input} {φ : Fml} {ws : List World}
    (h1 : ∃ W ∈ ws, fsem I W I.laws [] φ) (h2 : ∃ W ∈ ws, ¬ fsem I W I.laws [] φ) :
    ∀ W, Admissible I W → ∃ W' ∈ ws, answerOf I ⟨.tt, φ⟩ W' = answerOf I ⟨.tt, φ⟩ W := by
  intro W _
  by_cases hW : fsem I W I.laws [] φ
  · obtain ⟨W', hW', h⟩ := h1
    exact ⟨W', hW', by rw [answerOf_tt_of I φ W' true (by simp [h]),
      answerOf_tt_of I φ W true (by simp [hW])]⟩
  · obtain ⟨W', hW', h⟩ := h2
    exact ⟨W', hW', by rw [answerOf_tt_of I φ W' false (by simp [h]),
      answerOf_tt_of I φ W false (by simp [hW])]⟩

/-- Cover lemma when the body is settled across the admissible family. -/
theorem cover_tt_const {I : Input} {φ : Fml} {ws : List World} (b : Bool)
    (hall : ∀ W, Admissible I W → (fsem I W I.laws [] φ ↔ b = true)) (hne : ∃ W ∈ ws, Admissible I W) :
    ∀ W, Admissible I W → ∃ W' ∈ ws, answerOf I ⟨.tt, φ⟩ W' = answerOf I ⟨.tt, φ⟩ W := by
  intro W hW
  obtain ⟨W', hW', hadm⟩ := hne
  exact ⟨W', hW', by rw [answerOf_tt_of I φ W' b (hall W' hadm), answerOf_tt_of I φ W b (hall W hW)]⟩

end Cascade
