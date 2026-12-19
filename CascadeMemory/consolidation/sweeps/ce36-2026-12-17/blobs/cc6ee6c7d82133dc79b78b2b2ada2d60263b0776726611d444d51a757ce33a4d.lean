import Inquiry.Supply
import Cascade.Reference.Consequences

/-!
# Inquiry.Revision — refinement by accepted observation versus revision of the model

Four *different* operations, distinguished here:

| operation | what changes | effect on the admissible family |
|---|---|---|
| another **question** / **qualification** | the `Question` (κ is inside a formula) | none (`Admissible I` does not depend on the question) |
| an added **definitional law** (meaning supply) | `laws` (appended) | none (`admissible_appendLaws_iff`) |
| accepted **observation** under an explicit accuracy policy | `cond I φ` | restriction (`accept_subset`) |
| **revision** (added candidate referent, relaxed source policy, retracted record) | `cands`, `policy`, `reports` | may *grow* (`addCandidate_superset`) |

Proved: accepted observations are monotone and preserve definiteness or expose a contradiction
(`determined_persists`, `infeasible_outcome_noAdmissible`); revision is not expressible as any
conditioning (`Inquiry.Examples.revision_not_conditioning`, a countermodel in
`Inquiry.Countermodels`).
-/

namespace Inquiry
open Cascade

/-- Accept outcome `o` of schema `m` as accurate (an *actual* update). -/
def accept (I : Input) (m : Obs) (o : Nat) : Input := cond I (m.out o)

theorem accept_subset (I : Input) (m : Obs) (o : Nat) (W : World)
    (h : Admissible (accept I m o) W) : Admissible I W :=
  ((admissible_cond_iff I _ W).mp h).1

/-- **Definiteness persists** under accepted observation: a determined answer stays determined
(same answer) or the observation contradicts the model (`noAdmissible`). -/
theorem determined_persists (I : Input) (q : Question) (φ : Fml) (a : Ans)
    (h : semanticAnswer I q = .determined a) :
    semanticAnswer (cond I φ) q = .determined a ∨ semanticAnswer (cond I φ) q = .noAdmissible := by
  rw [semanticAnswer_determined_iff] at h
  by_cases hne : ∃ W, Admissible (cond I φ) W
  · left
    rw [semanticAnswer_determined_iff]
    refine ⟨hne, fun W hW => ?_⟩
    rw [answerOf_cond]
    exact h.2 W ((admissible_cond_iff I φ W).mp hW).1
  · right; exact (semanticAnswer_noAdmissible_iff _ q).mpr hne

/-- Accepting an outcome no admissible interpretation predicts yields `noAdmissible` — the model
must be revised; it is never reported as a confident verdict. -/
theorem infeasible_outcome_noAdmissible (I : Input) (q : Question) (m : Obs) (o : Nat)
    (ho : o < m.outs.length) (h : ¬ Feasible I m o) :
    semanticAnswer (accept I m o) q = .noAdmissible := by
  rw [semanticAnswer_noAdmissible_iff]
  rintro ⟨W, hW⟩
  obtain ⟨h1, h2⟩ := (admissible_cond_iff I _ W).mp hW
  exact h ⟨W, h1, ho, h2⟩

/-- Accepted observations only remove possible answers. -/
theorem accept_possible_mono (I : Input) (q : Question) (m : Obs) (o : Nat) (a : Ans)
    (h : PossibleAns (accept I m o) q a) : PossibleAns I q a := by
  obtain ⟨W, hW, ha⟩ := h
  exact ⟨W, accept_subset I m o W hW, by rw [← answerOf_cond I (m.out o)]; exact ha⟩

/-! ## Definitional laws never change the family -/

def appendLaws (I : Input) (M : List Law) : Input := { I with laws := I.laws ++ M }

-- REUSE whole-goal probe: Inquiry.admissible_appendLaws_iff
set_option maxHeartbeats 80000 in
#time example (I : Input) (M : List Law) (hwf : I.checkWF = true)
    (W : World) : Admissible (appendLaws I M) W ↔ Admissible I W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Inquiry.admissible_appendLaws_iff
theorem admissible_appendLaws_iff (I : Input) (M : List Law) (hwf : I.checkWF = true)
    (W : World) : Admissible (appendLaws I M) W ↔ Admissible I W := by
  have hcons : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true := by
    intro c hc
    unfold Input.checkWF at hwf
    simp only [Bool.and_eq_true, List.all_eq_true] at hwf
    exact lawsBelow_of_fmlOK I le_rfl 0 c (hwf.1.2 c hc)
  have key : ∀ c ∈ I.constraints,
      fsem (appendLaws I M) W (appendLaws I M).laws [] c ↔ fsem I W I.laws [] c := by
    intro c hc
    rw [fsem_congr I (appendLaws I M) rfl rfl]
    exact fsem_laws_append I W I.laws M [] c (hcons c hc)
  constructor
  · intro h; exact ⟨h.dom, h.exist, fun c hc => (key c hc).mp (h.cons c hc), h.rep⟩
  · intro h; exact ⟨h.dom, h.exist, fun c hc => (key c hc).mpr (h.cons c hc), h.rep⟩

-- REUSE whole-goal probe: Inquiry.answerOf_appendLaws
set_option maxHeartbeats 80000 in
#time example (I : Input) (M : List Law) (q : Question) (W : World)
    (hp : lawsBelow I.laws.length q.presup = true) (hb : lawsBelow I.laws.length q.body = true) :
    answerOf (appendLaws I M) q W = answerOf I q W := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Inquiry.answerOf_appendLaws
/-- Questions that call only the existing laws keep their meaning after a law supply. -/
theorem answerOf_appendLaws (I : Input) (M : List Law) (q : Question) (W : World)
    (hp : lawsBelow I.laws.length q.presup = true) (hb : lawsBelow I.laws.length q.body = true) :
    answerOf (appendLaws I M) q W = answerOf I q W := by
  unfold answerOf
  have e1 : fsem (appendLaws I M) W (appendLaws I M).laws [] q.presup ↔ fsem I W I.laws [] q.presup := by
    rw [fsem_congr I (appendLaws I M) rfl rfl]; exact fsem_laws_append I W I.laws M [] _ hp
  have e2 : fsem (appendLaws I M) W (appendLaws I M).laws [] q.body ↔ fsem I W I.laws [] q.body := by
    rw [fsem_congr I (appendLaws I M) rfl rfl]; exact fsem_laws_append I W I.laws M [] _ hb
  by_cases h1 : fsem I W I.laws [] q.presup <;> by_cases h2 : fsem I W I.laws [] q.body <;>
    simp [h1, h2, e1, e2]

/-- A law supply is conservative for every question supported on the input before the supply. -/
theorem semanticAnswer_appendLaws (I : Input) (M : List Law) (q : Question)
    (hwf : I.checkWF = true) (hq : I.checkQ q = true) :
    semanticAnswer (appendLaws I M) q = semanticAnswer I q := by
  have hp : lawsBelow I.laws.length q.presup = true := by
    simp only [Input.checkQ, Bool.and_eq_true] at hq; exact lawsBelow_of_fmlOK I le_rfl 0 _ hq.1
  have hb : lawsBelow I.laws.length q.body = true := by
    simp only [Input.checkQ, Bool.and_eq_true] at hq; exact lawsBelow_of_fmlOK I le_rfl 0 _ hq.2
  have hP : ∀ a, PossibleAns (appendLaws I M) q a ↔ PossibleAns I q a := fun a => by
    unfold PossibleAns
    exact exists_congr fun W => and_congr (admissible_appendLaws_iff I M hwf W)
      (by rw [answerOf_appendLaws I M q W hp hb])
  have k := fun a => (possSem_has _ q a).trans ((hP a).trans (possSem_has I q a).symm)
  have k1 := k .yes; have k2 := k .no; have k3 := k .inapplicable
  simp only [Poss.has] at k1 k2 k3
  rw [semanticAnswer, semanticAnswer]; congr 1
  cases h' : possSem (appendLaws I M) q; cases h'' : possSem I q; simp_all

/-! ## Revision: an added candidate referent -/

/-- Add a candidate referent option for description `d`. -/
def addCandidate (I : Input) (d : Nat) (o : Option Nat) : Input :=
  { I with cands := I.cands.modify d (· ++ [o]) }

-- REUSE whole-goal probe: Inquiry.candOf_addCandidate_sup
set_option maxHeartbeats 80000 in
#time example (I : Input) (d d' : Nat) (o r : Option Nat)
    (h : r ∈ I.candOf d') : r ∈ (addCandidate I d o).candOf d' := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Inquiry.candOf_addCandidate_sup
theorem candOf_addCandidate_sup (I : Input) (d d' : Nat) (o r : Option Nat)
    (h : r ∈ I.candOf d') : r ∈ (addCandidate I d o).candOf d' :=
  Reference.InputA.candOf_addCandidate_sup ⟨I.nDesc, I.cands, I.reports, I.policy, I.constraints, I.laws⟩
    d d' o r h

/-- **Revision can enlarge the family.** -/
theorem addCandidate_superset (I : Input) (d : Nat) (o : Option Nat) (W : World)
    (h : Admissible I W) : Admissible (addCandidate I d o) W :=
  ⟨fun d' => candOf_addCandidate_sup I d d' o _ (h.dom d'), h.exist,
   fun c hc => (fsem_congr I (addCandidate I d o) rfl rfl W _ [] c).mpr (h.cons c hc), h.rep⟩

/-- Relax a source's policy to `record`, so that its reports constrain nothing. -/
def retractSource (I : Input) (src : Nat) : Input :=
  { I with policy := (src, .record) :: I.policy }

theorem retractSource_superset (I : Input) (src : Nat) (W : World) (h : Admissible I W) :
    Admissible (retractSource I src) W := by
  refine ⟨h.dom, h.exist, fun c hc => (fsem_congr I (retractSource I src) rfl rfl W _ [] c).mpr
    (h.cons c hc), fun r hr => ?_⟩
  have := h.rep r hr
  unfold Input.policyOf at this ⊢
  simp only [retractSource, List.find?_cons] at ⊢
  by_cases e : (src == r.source) = true
  · simp only [e]; trivial
  · simp only [Bool.not_eq_true] at e; simp only [e]; exact this

/-- Conditioning never enlarges: any family obtained by conditioning `I` is contained in the
family of `I`.  Hence a revision that enlarges the family strictly (see
`Inquiry.Examples.revision_reopens`) is **not** a conditioning. -/
theorem condAll_subset (I : Input) (φs : List Fml) (W : World)
    (h : Admissible (condAll I φs) W) : Admissible I W :=
  ((admissible_condAll_iff I φs W).mp h).1

end Inquiry
