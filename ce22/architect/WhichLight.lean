import Cascade.Answer.Which

/-!
Architect probe (CE-22, architect-8): structural facts about the `which` closure route.
Nothing here is a development; each theorem re-uses release proofs with a hypothesis dropped
or weakened, to settle where hypotheses are used.
-/

namespace CE22Arch
open Cascade Cascade.Answer

/-- (P1) The closure route's agreement without `Inquiry.whichOK`: `checkWF` alone suffices. -/
theorem whichExec_sound_wf (n : Nat) (a : WhichAsk) (st : WhichStatus)
    (hwf : a.I.checkWF = true) (h : whichExec n a = .answer st) : WhichCorrect a st :=
  statusExec_correct a _ (fun x _ hx hv => closureStatus_verdict a.I a.qual a.body hwf hx hv) h

/-- (P2) The same route registered with class test `checkWF` only. -/
def whichStatusRouteWF (n : Nat) : Route WhichRoute WhichAsk WhichStatus WhichCorrect where
  id := .status
  Pre := fun a => a.I.checkWF = true
  cls := fun a => a.I.checkWF
  cls_sound := fun _ h => h
  exec := whichExec n
  agree := fun a st h e => whichExec_sound_wf n a st h e

/-! (P3) Weaker still: acyclicity of the organization and "constraints call only declared laws". -/

theorem admissible_withWhich_iff' (I : Input) (κ p : Fml)
    (hcons : ∀ c ∈ I.constraints, Inquiry.lawsBelow I.laws.length c = true) (W : World) :
    Admissible (Inquiry.withWhich I κ p) W ↔ Admissible I W := by
  have key : ∀ c ∈ I.constraints,
      fsem (Inquiry.withWhich I κ p) W (Inquiry.withWhich I κ p).laws [] c ↔ fsem I W I.laws [] c := by
    intro c hc
    rw [Inquiry.fsem_withWhich]
    exact Inquiry.fsem_laws_append I W I.laws _ [] c (hcons c hc)
  constructor
  · intro h; exact ⟨h.dom, h.exist, fun c hc => (key c hc).mp (h.cons c hc), h.rep⟩
  · intro h; exact ⟨h.dom, h.exist, fun c hc => (key c hc).mpr (h.cons c hc), h.rep⟩

theorem possible_whichQ_iff' (I : Input) (κ p : Fml)
    (hcons : ∀ c ∈ I.constraints, Inquiry.lawsBelow I.laws.length c = true) {x : Nat}
    (hx : x < I.nDesc) (a : Ans) :
    PossibleAns (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) a ↔
      (a = .yes ∧ ∃ W, Admissible I W ∧ Inquiry.WhichHolds I κ p W x) ∨
      (a = .no ∧ ∃ W, Admissible I W ∧ ¬ Inquiry.WhichHolds I κ p W x) := by
  unfold PossibleAns
  simp only [Inquiry.answerOf_whichQ I κ p _ hx, admissible_withWhich_iff' I κ p hcons]
  constructor
  · rintro ⟨W, hW, ha⟩
    by_cases h : Inquiry.WhichHolds I κ p W x
    · rw [if_pos h] at ha; exact Or.inl ⟨ha.symm, W, hW, h⟩
    · rw [if_neg h] at ha; exact Or.inr ⟨ha.symm, W, hW, h⟩
  · rintro (⟨rfl, W, hW, h⟩ | ⟨rfl, W, hW, h⟩)
    · exact ⟨W, hW, by rw [if_pos h]⟩
    · exact ⟨W, hW, by rw [if_neg h]⟩

theorem closureStatus_verdict' (I : Input) (κ p : Fml) (hac : I.org.H.acyclicCheck = true)
    (hcons : ∀ c ∈ I.constraints, Inquiry.lawsBelow I.laws.length c = true)
    {b : Option Nat} {x : Nat} (hx : x < I.nDesc)
    {v : Verdict} (hv : closureStatus I κ p b x = .verdict v) : v = statusSem I κ p x := by
  have hac' : (Inquiry.withWhich I κ p).org.H.acyclicCheck = true := hac
  rw [Inquiry.closureRun_sound _ _ b hac' hv, semanticAnswer, statusSem, possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.mpr (by rw [possible_whichQ_iff' I κ p hcons hx]; simp)
  · exact decide_eq_decide.mpr (by rw [possible_whichQ_iff' I κ p hcons hx]; simp)
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rw [possible_whichQ_iff' I κ p hcons hx]; simp

theorem whichExec_sound_min (n : Nat) (a : WhichAsk) (st : WhichStatus)
    (hac : a.I.org.H.acyclicCheck = true)
    (hcons : ∀ c ∈ a.I.constraints, Inquiry.lawsBelow a.I.laws.length c = true)
    (h : whichExec n a = .answer st) : WhichCorrect a st :=
  statusExec_correct a _ (fun x _ hx hv => closureStatus_verdict' a.I a.qual a.body hac hcons hx hv) h

/-- `checkWF` implies the weaker pair (so P3 generalizes P1). -/
theorem weak_of_checkWF (I : Input) (hwf : I.checkWF = true) :
    I.org.H.acyclicCheck = true ∧ ∀ c ∈ I.constraints, Inquiry.lawsBelow I.laws.length c = true := by
  refine ⟨checkWF_acyclic hwf, fun c hc => ?_⟩
  unfold Input.checkWF at hwf
  simp only [Bool.and_eq_true, List.all_eq_true] at hwf
  exact Inquiry.lawsBelow_of_fmlOK I le_rfl 0 c (hwf.1.2 c hc)

/-! (P4) A mixed executor: closure per description, the reference search only where the closure
stopped. Sound under the route's present precondition. -/

def mixedOutcome (I : Input) (κ p : Fml) (b : Option Nat) (x : Nat) : Outcome :=
  match closureStatus I κ p b x with
  | .verdict v => .verdict v
  | _ => (Reference.runPolar (Inquiry.withWhich I κ p) (Inquiry.whichQ I x) b).1

def whichMixedExec (n : Nat) (a : WhichAsk) : RouteOut WhichStatus :=
  statusExec ((List.range a.I.nDesc).map fun x => (x, mixedOutcome a.I a.qual a.body (some n) x))

theorem whichMixed_sound (n : Nat) (a : WhichAsk) (st : WhichStatus)
    (hp : a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true)
    (h : whichMixedExec n a = .answer st) : WhichCorrect a st := by
  refine statusExec_correct a (mixedOutcome a.I a.qual a.body (some n)) ?_ h
  intro x v hx hv
  unfold mixedOutcome at hv
  split at hv
  · rename_i w hw
    cases hv
    exact closureStatus_verdict a.I a.qual a.body hp.1 hx hw
  · exact status_verdict_eq a.I a.qual a.body hp.1 hp.2 hx hv

/-! (P5) The constraint half of the weak precondition is needed: a witness.
`Ibad` has an acyclic organization and passes `whichOK` for `which tt tt`, but its one constraint
calls law 0, which `Ibad` does not declare (so `checkWF` fails).  No interpretation is admissible,
so the exact answer is `noAdmissible`; the closure route answers `determined yes` (computed below),
because in `withWhich` law 0 *is* the which-law. -/

def flat1 : Org :=
  ⟨2, ⟨fun x => if x.val = 0 then [⟨1, by decide⟩] else [], fun _ _ => 0, []⟩,
    fun x => if x.val = 0 then [] else [x.val - 1]⟩

def Ibad : Input := ⟨1, [[none, some 0]], flat1, [], [], [.law 0 [.d 0]], []⟩

theorem Ibad_facts : Ibad.checkWF = false ∧ Ibad.org.H.acyclicCheck = true ∧
    Inquiry.whichOK Ibad .tt .tt = true := by decide

theorem Ibad_noAdmissible (W : World) : ¬ Admissible Ibad W := by
  intro h
  have := h.cons (.law 0 [.d 0]) (List.mem_singleton_self _)
  simp [Ibad, fsem] at this

theorem Ibad_not_correct : ¬ WhichCorrect ⟨Ibad, .tt, .tt⟩ [(0, .determined .yes)] := by
  intro h
  simp only [WhichCorrect] at h
  have e : statusSem Ibad .tt .tt 0 = .determined .yes := by
    have := congrArg (fun l => l.head?) h
    simpa [Ibad] using this.symm
  have hno : ¬ ∃ W, Admissible Ibad W ∧ Inquiry.WhichHolds Ibad .tt .tt W 0 :=
    fun ⟨W, hW, _⟩ => Ibad_noAdmissible W hW
  have hno' : ¬ ∃ W, Admissible Ibad W ∧ ¬ Inquiry.WhichHolds Ibad .tt .tt W 0 :=
    fun ⟨W, hW, _⟩ => Ibad_noAdmissible W hW
  unfold statusSem at e
  rw [@decide_eq_false _ (Classical.propDecidable _) hno,
    @decide_eq_false _ (Classical.propDecidable _) hno'] at e
  simp [Verdict.ofPoss] at e

end CE22Arch

#eval reprStr (Cascade.Answer.whichExec 1000 ⟨CE22Arch.Ibad, .tt, .tt⟩)
