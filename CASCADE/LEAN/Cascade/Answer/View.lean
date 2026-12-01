import Cascade.Core
import Inquiry.Basic
import Inquiry.Revision

/-!
# Cascade.Answer.View — the mention view: a sufficient view for polar questions

A question about where one description's bearer lies depends, in an interpretation, only on that
description's reference.  This module makes the observation precise for a fragment of the core
language and turns it into an **input-level sufficient view** — the technique of the
`polar/mentioned-descriptions` route and the basis of the `polar/one-description` and
`polar/unary-quantifier` routes.

* `qf φ` — the **mention fragment**: quantifier-free, law-free, `exists_`-free formulas whose
  terms are literal descriptions.  Every organizational atom (`constituent`, `member`,
  `inComponent`, bounded `reaches`), reference, co-reference and attribute atom is in it.
* `qsem` — the meaning of a fragment formula from the organization, the references and the
  attribute values alone; `fsem_qsem` proves it equal to `Cascade.fsem` on the fragment.
* `qsem_local` — a fragment formula reads references only at its mentioned descriptions (`men`).
* **Free family** (`freeFamily`): no constraints, and every report under the `record` policy.  On a
  free family descriptions are not coupled by evidence; they are still coupled by *existence*
  (`ref d = some b → ex b`), which is why `exists_` is outside the fragment.
* **Global guard** (`globalGuard`): every declared description has a nonempty candidate list.  On
  a free family the guard holds exactly when the admissible family is nonempty
  (`noAdmissible_of_globalGuard_false`, `freeFamily_admissible_of_guard`).
* `mentionView I q` keeps the organization and the candidate lists of the mentioned descriptions,
  replaces every other candidate list by `[none]`, and drops reports, constraints and laws.

**Theorem (`semanticAnswer_mentionView`).**  On a free family that passes the global guard, for a
question in the fragment, `semanticAnswer (mentionView I q) q = semanticAnswer I q`.

The view forgets every distinction the question cannot see.  It needs both hypotheses: without
the guard a view of an empty family answers `underdetermined` (`Cascade.Answer.Examples.view_needs_guard`);
on an input with a constraint about an unmentioned description it answers wrongly
(`Cascade.Answer.Examples.remote_inconsistent`).

**Reuse.**  `semanticAnswer_reuse` and the theorems after it state sufficient conditions under
which an answer of a fragment question survives a change of evidence (an unmentioned candidate
added, a description added, a source retracted).  No route of `Cascade.ask` caches answers or
views; these theorems are the conditions a cache would have to check, and nothing here is
presented as a general licence to reuse.
-/

namespace Cascade.Answer
open Cascade Cascade.FinHigraph

/-! ## The mention fragment -/

/-- A literal description term. -/
def tmLit : Tm → Bool
  | .d _ => true
  | .v _ => false

/-- The description named by a term (meaningful on literal terms). -/
def tmDesc : Tm → Nat
  | .d i => i
  | .v _ => 0

theorem tmLit_eval {t : Tm} (h : tmLit t = true) (env : List Nat) : t.eval env = tmDesc t := by
  cases t <;> simp_all [tmLit, tmDesc, Tm.eval]

/-- The mention fragment (executable). -/
def qf : Fml → Bool
  | .tt => true
  | .ff => true
  | .not p => qf p
  | .and p q => qf p && qf q
  | .or p q => qf p && qf q
  | .denotes t => tmLit t
  | .refIs t _ => tmLit t
  | .coref t u => tmLit t && tmLit u
  | .attrIs _ t _ => tmLit t
  | .constituent _ t => tmLit t
  | .member _ t => tmLit t
  | .inComponent _ _ t => tmLit t
  | .reaches t _ _ => tmLit t
  | .exists_ _ => false
  | .law _ _ => false
  | .allQ _ _ => false
  | .someQ _ _ => false

/-- The descriptions a formula mentions. -/
def men : Fml → List Nat
  | .tt => []
  | .ff => []
  | .not p => men p
  | .and p q => men p ++ men q
  | .or p q => men p ++ men q
  | .denotes t => [tmDesc t]
  | .refIs t _ => [tmDesc t]
  | .coref t u => [tmDesc t, tmDesc u]
  | .attrIs _ t _ => [tmDesc t]
  | .constituent _ t => [tmDesc t]
  | .member _ t => [tmDesc t]
  | .inComponent _ _ t => [tmDesc t]
  | .reaches t _ _ => [tmDesc t]
  | .exists_ _ => []
  | .law _ _ => []
  | .allQ _ _ => []
  | .someQ _ _ => []

/-- The meaning of a fragment formula from organization, references and attribute values. -/
def qsem (O : Org) (ρ : Nat → Option Nat) (val : Nat → Nat → Bool) : Fml → Prop
  | .tt => True
  | .ff => False
  | .not p => ¬ qsem O ρ val p
  | .and p q => qsem O ρ val p ∧ qsem O ρ val q
  | .or p q => qsem O ρ val p ∨ qsem O ρ val q
  | .denotes t => ρ (tmDesc t) ≠ none
  | .refIs t b => ρ (tmDesc t) = some b
  | .coref t u => ∃ b, ρ (tmDesc t) = some b ∧ ρ (tmDesc u) = some b
  | .attrIs a t v => ∃ b, ρ (tmDesc t) = some b ∧ val a b = v
  | .constituent X t => ∃ b, ρ (tmDesc t) = some b ∧ ∃ h : X < O.n, ConstituentOf O.H O.μ ⟨X, h⟩ b
  | .member X t => ∃ b, ρ (tmDesc t) = some b ∧ ∃ h : X < O.n, OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)
  | .inComponent X c t =>
      ∃ b, ρ (tmDesc t) = some b ∧ ∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧
        ∃ y ∈ O.H.component ⟨X, h⟩ c, ConstituentOf O.H O.μ y b
  | .reaches t Y ℓ =>
      ∃ b, ρ (tmDesc t) = some b ∧ ∃ hY : Y < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
        SubStar O.H a y ∧ ∃ k ≤ ℓ, O.H.Walk k a ⟨Y, hY⟩
  | .exists_ _ => False
  | .law _ _ => False
  | .allQ _ _ => False
  | .someQ _ _ => False

/-- **On the fragment, `fsem` is `qsem`** (any laws, any environment). -/
theorem fsem_qsem (I : Input) (W : World) (L : List Law) (env : List Nat) :
    ∀ φ : Fml, qf φ = true → (fsem I W L env φ ↔ qsem I.org W.ref W.val φ)
  | .tt, _ => by rw [fsem]; simp [qsem]
  | .ff, _ => by rw [fsem]; simp [qsem]
  | .not p, h => by
    rw [fsem]; simp only [qsem]; rw [fsem_qsem I W L env p (by simpa [qf] using h)]
  | .and p q, h => by
    simp only [qf, Bool.and_eq_true] at h
    rw [fsem]; simp only [qsem]
    rw [fsem_qsem I W L env p h.1, fsem_qsem I W L env q h.2]
  | .or p q, h => by
    simp only [qf, Bool.and_eq_true] at h
    rw [fsem]; simp only [qsem]
    rw [fsem_qsem I W L env p h.1, fsem_qsem I W L env q h.2]
  | .denotes t, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .refIs t b, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .coref t u, h => by
    simp only [qf, Bool.and_eq_true] at h
    rw [fsem]; simp only [qsem, tmLit_eval h.1, tmLit_eval h.2]
  | .attrIs a t v, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .constituent X t, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .member X t, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .inComponent X c t, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .reaches t Y l, h => by rw [fsem]; simp only [qsem, tmLit_eval (by simpa [qf] using h)]
  | .exists_ _, h => by simp [qf] at h
  | .law _ _, h => by simp [qf] at h
  | .allQ _ _, h => by simp [qf] at h
  | .someQ _ _, h => by simp [qf] at h

/-- **Mention locality.**  A fragment formula reads references only at its mentioned
descriptions. -/
theorem qsem_local (O : Org) (ρ ρ' : Nat → Option Nat) (val : Nat → Nat → Bool) :
    ∀ φ : Fml, (∀ d ∈ men φ, ρ' d = ρ d) → (qsem O ρ' val φ ↔ qsem O ρ val φ)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .not p, h => by simp only [qsem]; rw [qsem_local O ρ ρ' val p (by simpa [men] using h)]
  | .and p q, h => by
    simp only [men, List.mem_append] at h
    simp only [qsem]
    rw [qsem_local O ρ ρ' val p (fun d hd => h d (Or.inl hd)),
      qsem_local O ρ ρ' val q (fun d hd => h d (Or.inr hd))]
  | .or p q, h => by
    simp only [men, List.mem_append] at h
    simp only [qsem]
    rw [qsem_local O ρ ρ' val p (fun d hd => h d (Or.inl hd)),
      qsem_local O ρ ρ' val q (fun d hd => h d (Or.inr hd))]
  | .denotes t, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .refIs t b, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .coref t u, h => by
    simp only [qsem, h (tmDesc t) (by simp [men]), h (tmDesc u) (by simp [men])]
  | .attrIs a t v, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .constituent X t, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .member X t, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .inComponent X c t, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .reaches t Y l, h => by simp only [qsem, h (tmDesc t) (by simp [men])]
  | .exists_ _, _ => Iff.rfl
  | .law _ _, _ => Iff.rfl
  | .allQ _ _, _ => Iff.rfl
  | .someQ _ _, _ => Iff.rfl

/-! ## Questions, free families, the guard and the view -/

/-- A question is in the fragment when its presupposition and body are. -/
def qfQ (q : Question) : Bool := qf q.presup && qf q.body

/-- The descriptions a question mentions. -/
def menQ (q : Question) : List Nat := men q.presup ++ men q.body

/-- **Free family** (executable): no constraints; every report under `record`. -/
def freeFamily (I : Input) : Bool :=
  I.constraints.isEmpty && I.reports.all (fun r => decide (I.policyOf r.source = .record))

/-- **Global guard** (executable): every declared description has a candidate. -/
def globalGuard (I : Input) : Bool :=
  (List.range I.nDesc).all (fun d => !(I.cands.getD d []).isEmpty)

/-- **The mention view.** -/
def mentionView (I : Input) (q : Question) : Input where
  nDesc := I.nDesc
  cands := (List.range I.nDesc).map fun d => if d ∈ menQ q then I.cands.getD d [] else [none]
  org := I.org
  reports := []
  policy := []
  constraints := []
  laws := []

theorem freeFamily_spec {I : Input} (h : freeFamily I = true) :
    I.constraints = [] ∧ ∀ r ∈ I.reports, I.policyOf r.source = .record := by
  simp only [freeFamily, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem globalGuard_spec {I : Input} (h : globalGuard I = true) :
    ∀ d < I.nDesc, I.cands.getD d [] ≠ [] := by
  intro d hd
  simp only [globalGuard, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  exact h d hd

theorem globalGuard_false {I : Input} (h : globalGuard I = false) : ∃ d < I.nDesc, I.cands.getD d [] = [] := by
  simp only [globalGuard, List.all_eq_false, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff] at h
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, by simpa using he⟩

/-- **Linear form of the guard.**  `globalGuard` indexes the candidate list once per description
(`List.getD`, linear each), so it is quadratic in `nDesc`; when the table has exactly `nDesc`
entries (which `Input.checkWF` checks) one pass over the table suffices; `globalGuardFast_eq`
makes the change a pure cost change. -/
def globalGuardFast (I : Input) : Bool :=
  if I.cands.length = I.nDesc then I.cands.all (fun c => !c.isEmpty) else globalGuard I

theorem globalGuardFast_eq (I : Input) : globalGuardFast I = globalGuard I := by
  unfold globalGuardFast
  split
  · rename_i hlen
    rw [Bool.eq_iff_iff]
    simp only [globalGuard, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    constructor
    · intro h d hd
      rw [← hlen] at hd
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd, Option.getD_some]
      exact h _ (List.getElem_mem hd)
    · intro h c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have := h i (hlen ▸ hi)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  · rfl

/-- The candidates of the view. -/
theorem mentionView_candOf (I : Input) (q : Question) (d : Nat) :
    (mentionView I q).candOf d = if d ∈ menQ q then I.candOf d else [none] := by
  unfold Input.candOf
  simp only [mentionView]
  by_cases hd : d < I.nDesc
  · simp only [hd, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd]
    simp
  · simp [hd]

/-- On a free family, a world is admissible iff its references are candidates and its referents
exist. -/
theorem admissible_freeFamily_iff {I : Input} (hf : freeFamily I = true) (W : World) :
    Admissible I W ↔ (∀ d, W.ref d ∈ I.candOf d) ∧
      ∀ d b, d < I.nDesc → W.ref d = some b → W.ex b = true := by
  obtain ⟨hc, hr⟩ := freeFamily_spec hf
  constructor
  · intro h; exact ⟨h.dom, h.exist⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · intro c hcm; rw [hc] at hcm; simp at hcm
    · intro r hrm; rw [hr r hrm]; trivial

/-- On a free family the guard fails exactly when there is no admissible interpretation
(first half: failure empties the family). -/
theorem noAdmissible_of_globalGuard_false {I : Input} (hg : globalGuard I = false) :
    ¬ ∃ W, Admissible I W := by
  rintro ⟨W, hW⟩
  obtain ⟨d, hd, he⟩ := globalGuard_false hg
  have := hW.dom d
  unfold Input.candOf at this
  simp only [hd, ↓reduceIte, he, List.not_mem_nil] at this

/-- A fixed choice of candidate for every description. -/
def pick (I : Input) (d : Nat) : Option Nat :=
  if d < I.nDesc then (I.cands.getD d []).headD none else none

theorem pick_mem {I : Input} (hg : globalGuard I = true) (d : Nat) : pick I d ∈ I.candOf d := by
  unfold pick Input.candOf
  by_cases hd : d < I.nDesc
  · simp only [hd, ↓reduceIte]
    have hne := globalGuard_spec hg d hd
    obtain ⟨c, cs, e⟩ := List.exists_cons_of_ne_nil hne
    rw [e]; simp
  · simp [hd]

/-- (second half: the guard gives an admissible interpretation). -/
theorem freeFamily_admissible_of_guard {I : Input} (hf : freeFamily I = true) (hg : globalGuard I = true) :
    ∃ W, Admissible I W :=
  ⟨⟨pick I, fun _ => true, fun _ _ => false⟩,
    (admissible_freeFamily_iff hf _).mpr ⟨fun d => pick_mem hg d, fun _ _ _ _ => rfl⟩⟩

/-- Answers of fragment questions read only `qsem`. -/
theorem answerOf_qsem (I : Input) (q : Question) (W : World) (hq : qfQ q = true) :
    answerOf I q W =
      @ite _ (qsem I.org W.ref W.val q.presup) (Classical.propDecidable _)
        (@ite _ (qsem I.org W.ref W.val q.body) (Classical.propDecidable _) .yes .no)
        .inapplicable := by
  simp only [qfQ, Bool.and_eq_true] at hq
  unfold answerOf
  have e1 := fsem_qsem I W I.laws [] q.presup hq.1
  have e2 := fsem_qsem I W I.laws [] q.body hq.2
  by_cases a : qsem I.org W.ref W.val q.presup <;> by_cases b : qsem I.org W.ref W.val q.body <;>
    simp [a, b, e1, e2]

/-- Two worlds that agree on the mentioned references and on attribute values answer alike,
even over two inputs with the same organization. -/
theorem answerOf_transfer {I J : Input} (ho : J.org = I.org) (q : Question) (hq : qfQ q = true)
    (W W' : World) (href : ∀ d ∈ menQ q, W'.ref d = W.ref d) (hval : W'.val = W.val) :
    answerOf J q W' = answerOf I q W := by
  rw [answerOf_qsem I q W hq, answerOf_qsem J q W' hq, ho, hval]
  have h1 := qsem_local I.org W.ref W'.ref W.val q.presup
    (fun d hd => href d (List.mem_append_left _ hd))
  have h2 := qsem_local I.org W.ref W'.ref W.val q.body
    (fun d hd => href d (List.mem_append_right _ hd))
  by_cases a : qsem I.org W.ref W.val q.presup <;> by_cases b : qsem I.org W.ref W.val q.body <;>
    simp [a, b, h1, h2]

/-- **The mention view theorem.** -/
theorem semanticAnswer_mentionView {I : Input} {q : Question} (hf : freeFamily I = true)
    (hg : globalGuard I = true) (hq : qfQ q = true) :
    semanticAnswer (mentionView I q) q = semanticAnswer I q := by
  have hfv : freeFamily (mentionView I q) = true := by simp [freeFamily, mentionView]
  have key : ∀ a, PossibleAns (mentionView I q) q a ↔ PossibleAns I q a := by
    intro a
    constructor
    · -- a view world lifts to an input world: unmentioned descriptions take the fixed pick
      rintro ⟨W', hW', rfl⟩
      rw [admissible_freeFamily_iff hfv] at hW'
      classical
      let W : World := ⟨fun d => if d ∈ menQ q then W'.ref d else pick I d, fun _ => true, W'.val⟩
      refine ⟨W, (admissible_freeFamily_iff hf W).mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, ?_⟩
      · have := hW'.1 d
        rw [mentionView_candOf] at this
        by_cases hd : d ∈ menQ q
        · simp only [W, hd, ↓reduceIte] at this ⊢; exact this
        · simp only [W, hd, ↓reduceIte]; exact pick_mem hg d
      · exact answerOf_transfer (I := mentionView I q) (J := I) rfl q hq W' W
          (fun d hd => by simp [W, hd]) rfl
    · -- an input world projects to a view world: unmentioned descriptions refer to nothing
      rintro ⟨W, hW, rfl⟩
      rw [admissible_freeFamily_iff hf] at hW
      classical
      let W' : World := ⟨fun d => if d ∈ menQ q then W.ref d else none, W.ex, W.val⟩
      refine ⟨W', (admissible_freeFamily_iff hfv W').mpr ⟨fun d => ?_, fun d b hd hb => ?_⟩, ?_⟩
      · rw [mentionView_candOf]
        by_cases hd : d ∈ menQ q
        · simp only [W', hd, ↓reduceIte]; exact hW.1 d
        · simp [W', hd]
      · by_cases hm : d ∈ menQ q
        · simp only [W', hm, ↓reduceIte] at hb; exact hW.2 d b hd hb
        · simp [W', hm] at hb
      · exact answerOf_transfer (I := I) (J := mentionView I q) rfl q hq W W'
          (fun d hd => by simp [W', hd]) rfl
  have e : possSem (mentionView I q) q = possSem I q := by
    unfold possSem; congr 1 <;> exact decide_eq_decide.mpr (key _)
  rw [semanticAnswer, semanticAnswer, e]

/-- On a free family whose guard fails, every question has the verdict `noAdmissible`. -/
theorem semanticAnswer_guard_false {I : Input} {q : Question} (hg : globalGuard I = false) :
    semanticAnswer I q = .noAdmissible :=
  (semanticAnswer_noAdmissible_iff I q).mpr (noAdmissible_of_globalGuard_false hg)

/-! ## Reuse across evidence changes -/

/-- **Reuse validity (sufficient condition).**  Two free, guarded inputs with the same
organization and the same candidate lists at the question's mentioned descriptions give the
same answer to every fragment question.  Changing an unmentioned description's candidates
(keeping it nonempty), adding or removing `record` reports, adding laws, or adding descriptions
therefore never invalidates a cached answer of the mention route.  Adding a constraint or a
report under `ifDenotes`/`strict` leaves the free class and requires re-dispatch; emptying any
candidate list changes the answer to `noAdmissible` (`semanticAnswer_guard_false`). -/
theorem semanticAnswer_reuse {I J : Input} {q : Question} (hfI : freeFamily I = true)
    (hfJ : freeFamily J = true) (hgI : globalGuard I = true) (hgJ : globalGuard J = true) (hq : qfQ q = true)
    (ho : J.org = I.org) (hc : ∀ d ∈ menQ q, J.candOf d = I.candOf d) :
    semanticAnswer J q = semanticAnswer I q := by
  have key : ∀ a, PossibleAns J q a ↔ PossibleAns I q a := by
    intro a
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [admissible_freeFamily_iff hfJ] at hW
      classical
      let W' : World := ⟨fun d => if d ∈ menQ q then W.ref d else pick I d, fun _ => true, W.val⟩
      refine ⟨W', (admissible_freeFamily_iff hfI W').mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, ?_⟩
      · by_cases hd : d ∈ menQ q
        · simp only [W', hd, ↓reduceIte]; rw [← hc d hd]; exact hW.1 d
        · simp only [W', hd, ↓reduceIte]; exact pick_mem hgI d
      · exact answerOf_transfer ho.symm q hq W W' (fun d hd => by simp [W', hd]) rfl
    · rintro ⟨W, hW, rfl⟩
      rw [admissible_freeFamily_iff hfI] at hW
      classical
      let W' : World := ⟨fun d => if d ∈ menQ q then W.ref d else pick J d, fun _ => true, W.val⟩
      refine ⟨W', (admissible_freeFamily_iff hfJ W').mpr ⟨fun d => ?_, fun _ _ _ _ => rfl⟩, ?_⟩
      · by_cases hd : d ∈ menQ q
        · simp only [W', hd, ↓reduceIte]; rw [hc d hd]; exact hW.1 d
        · simp only [W', hd, ↓reduceIte]; exact pick_mem hgJ d
      · exact answerOf_transfer ho q hq W W' (fun d hd => by simp [W', hd]) rfl
  have e : possSem J q = possSem I q := by
    unfold possSem; congr 1 <;> exact decide_eq_decide.mpr (key _)
  rw [semanticAnswer, semanticAnswer, e]

/-! ## The view is well formed and keeps the question in scope -/

/-- On the fragment, the scope check reads only the number of descriptions and of blobs. -/
theorem fmlOK_qf_congr {I J : Input} (hn : J.nDesc = I.nDesc) (ho : J.org.n = I.org.n)
    (nL nL' : Nat) : ∀ (dep : Nat) (φ : Fml), qf φ = true → J.fmlOK nL dep φ = I.fmlOK nL' dep φ
  | _, .tt, _ => rfl
  | _, .ff, _ => rfl
  | dep, .not p, h => by
    simp only [Input.fmlOK]; exact fmlOK_qf_congr hn ho nL nL' dep p (by simpa [qf] using h)
  | dep, .and p q, h => by
    simp only [qf, Bool.and_eq_true] at h
    simp only [Input.fmlOK, fmlOK_qf_congr hn ho nL nL' dep p h.1, fmlOK_qf_congr hn ho nL nL' dep q h.2]
  | dep, .or p q, h => by
    simp only [qf, Bool.and_eq_true] at h
    simp only [Input.fmlOK, fmlOK_qf_congr hn ho nL nL' dep p h.1, fmlOK_qf_congr hn ho nL nL' dep q h.2]
  | dep, .denotes t, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn]
  | dep, .refIs t _, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn]
  | dep, .coref t u, _ => by cases t <;> cases u <;> simp [Input.fmlOK, Input.tmOK, hn]
  | dep, .attrIs _ t _, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn]
  | dep, .constituent _ t, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn, ho]
  | dep, .member _ t, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn, ho]
  | dep, .inComponent _ _ t, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn, ho]
  | dep, .reaches t _ _, _ => by cases t <;> simp [Input.fmlOK, Input.tmOK, hn, ho]
  | _, .exists_ _, h => by simp [qf] at h
  | _, .law _ _, h => by simp [qf] at h
  | _, .allQ _ _, h => by simp [qf] at h
  | _, .someQ _ _, h => by simp [qf] at h

theorem mentionView_checkWF {I : Input} (hwf : I.checkWF = true) (q : Question) :
    (mentionView I q).checkWF = true := by
  have hw := checkWF_wellFormed hwf
  simp [Input.checkWF, mentionView, hw]

theorem mentionView_checkQ {I : Input} {q : Question} (hq : I.checkQ q = true) (hqf : qfQ q = true) :
    (mentionView I q).checkQ q = true := by
  simp only [qfQ, Bool.and_eq_true] at hqf
  simp only [Input.checkQ, Bool.and_eq_true] at hq ⊢
  rw [fmlOK_qf_congr (I := I) (J := mentionView I q) rfl rfl _ I.laws.length 0 _ hqf.1,
    fmlOK_qf_congr (I := I) (J := mentionView I q) rfl rfl _ I.laws.length 0 _ hqf.2]
  exact hq

/-! ## Changes of evidence that leave a fragment answer unchanged (sufficient conditions) -/

theorem getD_modify_ne {α : Type} (l : List α) (d x : Nat) (f : α → α) (h : d ≠ x) (dflt : α) :
    (l.modify d f).getD x dflt = l.getD x dflt := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_modify]
  cases l[x]? <;> simp [h]

theorem getD_modify_ne_nil {α : Type} (l : List (List α)) (d x : Nat) (o : α)
    (h : l.getD x [] ≠ []) : (l.modify d (· ++ [o])).getD x [] ≠ [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify]
  rw [List.getD_eq_getElem?_getD] at h
  cases hx : l[x]? with
  | none => rw [hx] at h; simp at h
  | some a =>
    rw [hx] at h
    simp only [Option.getD_some] at h
    by_cases hdx : d = x <;> simp [hdx, h]

theorem candOf_addCandidate_ne (I : Input) {d x : Nat} (o : Option Nat) (h : d ≠ x) :
    (Inquiry.addCandidate I d o).candOf x = I.candOf x := by
  unfold Input.candOf
  simp only [Inquiry.addCandidate]
  by_cases hx : x < I.nDesc
  · simp only [hx, ↓reduceIte]; exact getD_modify_ne _ _ _ _ h _
  · simp [hx]

/-- **A candidate added away from the question is invisible** to every fragment question. -/
theorem reuse_addCandidate_unmentioned {I : Input} {q : Question} {d : Nat} (o : Option Nat)
    (hf : freeFamily I = true) (hg : globalGuard I = true) (hq : qfQ q = true) (hd : d ∉ menQ q) :
    semanticAnswer (Inquiry.addCandidate I d o) q = semanticAnswer I q := by
  have hf' : freeFamily (Inquiry.addCandidate I d o) = true := by
    have : freeFamily (Inquiry.addCandidate I d o) = freeFamily I := rfl
    rw [this]; exact hf
  have hg' : globalGuard (Inquiry.addCandidate I d o) = true := by
    simp only [globalGuard, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hg ⊢
    intro x hx
    exact getD_modify_ne_nil _ _ _ _ (hg x (by simpa [Inquiry.addCandidate] using hx))
  exact semanticAnswer_reuse hf hf' hg hg' hq rfl
    (fun x hx => candOf_addCandidate_ne I o (fun e => hd (e ▸ hx)))

/-- **Retracting a source of a free family changes no fragment answer**, and the input stays
free. -/
theorem reuse_retract {I : Input} {q : Question} (s : Nat) (hf : freeFamily I = true)
    (hg : globalGuard I = true) (hq : qfQ q = true) :
    freeFamily (Inquiry.retractSource I s) = true ∧
      semanticAnswer (Inquiry.retractSource I s) q = semanticAnswer I q := by
  have hf' : freeFamily (Inquiry.retractSource I s) = true := by
    obtain ⟨hc, hr⟩ := freeFamily_spec hf
    simp only [freeFamily, Inquiry.retractSource, Bool.and_eq_true, List.isEmpty_iff, hc,
      List.all_eq_true, decide_eq_true_eq, true_and]
    intro r hrm
    unfold Input.policyOf
    simp only [List.find?_cons]
    by_cases hs : s = r.source
    · simp [hs]
    · have : (s == r.source) = false := by simpa using hs
      rw [this]
      have := hr r hrm
      unfold Input.policyOf at this
      exact this
  refine ⟨hf', semanticAnswer_reuse hf hf' hg (by simpa [globalGuard, Inquiry.retractSource] using hg) hq rfl
    (fun _ _ => rfl)⟩

end Cascade.Answer
