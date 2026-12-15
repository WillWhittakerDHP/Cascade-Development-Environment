import ce22.WhichDirect
/-!
# ce22/Joint.lean — discharging the candidate hypothesis of `Inquiry.whichFamily_correct` (CE-22)

`Inquiry.whichFamily_correct` asks its caller for a candidate list `C` containing every possible
answer (`hC`).  The release's docstring suggests the descriptions whose status allows `yes`; nothing
proves that they will do.  `possibleAnswers_cover` proves it for any correct status list, so an
application can feed the output of the status route (or of `CE22.whichDirect`) to `whichFamily`
and discharge `hC` by a lemma instead of by hand.  Investigator-23.
-/

namespace CE22
open Cascade Cascade.Answer

/-- The descriptions whose reported status allows `yes`. -/
def possibleAnswers (st : WhichStatus) : List Nat :=
  (st.filter fun e => e.2.poss.has .yes).map Prod.fst

theorem ofPoss_yes (y z : Bool) : (Verdict.ofPoss ⟨y, z, false⟩).poss.has .yes = y := by
  cases y <;> cases z <;> rfl

/-- **Every possible answer is among the descriptions a correct status list marks `yes`-possible.** -/
theorem possibleAnswers_cover {a : WhichAsk} {st : WhichStatus} (h : WhichCorrect a st) :
    ∀ W x, Admissible a.I W → Inquiry.WhichHolds a.I a.qual a.body W x → x ∈ possibleAnswers st := by
  classical
  intro W x hW hx
  have hlt : x < a.I.nDesc := hx.1
  rw [h]
  unfold possibleAnswers
  refine List.mem_map.mpr ⟨(x, statusSem a.I a.qual a.body x), ?_, rfl⟩
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, List.mem_range.mpr hlt, rfl⟩, ?_⟩
  show (statusSem a.I a.qual a.body x).poss.has .yes = true
  unfold statusSem
  rw [ofPoss_yes]
  exact @decide_eq_true _ (Classical.propDecidable _) ⟨W, hW, hx⟩

/-- The joint answer-set family enumerated over the direct status answer's possible answers is sound
and complete whenever every candidate run returns a verdict. -/
theorem whichFamily_direct_correct (I : Input) (κ p : Fml) (hwf : I.checkWF = true)
    (hw : Inquiry.whichOK I κ p = true) {cap : Nat} {b : Option Nat}
    {fam : List (List Nat × Outcome)}
    (hf : Inquiry.whichFamily I κ p (possibleAnswers (whichDirect I κ p)) cap b = some fam)
    (hall : fam.all (fun e => Inquiry.isVerdict e.2) = true) :
    (∀ e ∈ fam, (Inquiry.outPoss e.2).has .yes = true →
      ∃ W, Admissible I W ∧ ∀ x < I.nDesc, (x ∈ e.1 ↔ Inquiry.WhichHolds I κ p W x)) ∧
    (∀ W, Admissible I W → ∃ e ∈ fam, (Inquiry.outPoss e.2).has .yes = true ∧
      ∀ x < I.nDesc, (x ∈ e.1 ↔ Inquiry.WhichHolds I κ p W x)) :=
  Inquiry.whichFamily_correct I κ p hwf hw hf hall
    (possibleAnswers_cover (a := ⟨I, κ, p⟩) (whichDirect_correct I κ p hwf))

end CE22
