import Bridge

/-!
# CE22.Examples — self-built inputs, the light entry and the public entry side by side

`IA`, `IB` are rebuilt here (same fields as `Inquiry.Examples.IA/IB`, without importing
`Inquiry.Countermodels`): two descriptions, candidates bearer 0 or 1, no organization.
`IA`: exactly one description refers to bearer 0.  `IB`: at least one does.
`IC`: description 0 refers to bearer 0 and description 1 does not.
The question throughout: which descriptions refer to bearer 0?  (`κ = tt`, `p = refIs (v 0) 0`.)
-/

namespace CE22.Examples
open Cascade CE22

def H0 : Cascade.FinHigraph 0 := ⟨fun x => x.elim0, fun x => x.elim0, []⟩
def O0 : Org := ⟨0, H0, fun x => x.elim0⟩

def fx2 (cs : List Fml) : Input where
  nDesc := 2
  cands := [[some 0, some 1], [some 0, some 1]]
  org := O0
  reports := []
  policy := []
  constraints := cs
  laws := []

abbrev r0 (t : Tm) : Fml := .refIs t 0
abbrev consA : Fml := .or (.and (r0 (.d 0)) (.not (r0 (.d 1)))) (.and (.not (r0 (.d 0))) (r0 (.d 1)))
abbrev consB : Fml := .or (r0 (.d 0)) (r0 (.d 1))
abbrev IA : Input := fx2 [consA]
abbrev IB : Input := fx2 [consB]
abbrev IC : Input := fx2 [r0 (.d 0), .not (r0 (.d 1))]

/-- The application's one obligation, discharged by the kernel for statically built inputs. -/
theorem IA_wf : IA.checkWF = true := by decide
theorem IB_wf : IB.checkWF = true := by decide
theorem IC_wf : IC.checkWF = true := by decide

/-- Checked once; asked many times. -/
def CA : CheckedIn := ⟨IA, IA_wf⟩

def show' (r : Except (Nat × Outcome) (List (Nat × Verdict))) : String :=
  match r with
  | .ok st => reprStr (st.map fun e => (e.1, reprStr e.2))
  | .error (x, o) => s!"stopped at description {x}: {reprStr o}"

-- The light entry (compiled evaluation), default state allowance.
#eval show' (CA.which .tt (r0 (.v 0)) (some 100000))
#eval show' (whichLite IB .tt (r0 (.v 0)) (some 100000))
#eval show' (whichLite IC .tt (r0 (.v 0)) (some 100000))

-- The public entry on the same questions, for comparison.
#eval match Cascade.ask (.which ⟨IA, .tt, r0 (.v 0)⟩) with
  | .which (.answered st r) => s!"answered by {Cascade.Answer.WhichRoute.label r}: {reprStr st}"
  | _ => "not answered"
#eval match Cascade.ask (.which ⟨IC, .tt, r0 (.v 0)⟩) with
  | .which (.answered st r) => s!"answered by {Cascade.Answer.WhichRoute.label r}: {reprStr st}"
  | _ => "not answered"

-- An ill-scoped body: `v 1` is unbound (a `which` question binds only `v 0`).
abbrev pBad : Fml := r0 (.v 1)
#eval Inquiry.whichOK IC .tt pBad
#eval match Cascade.ask (.which ⟨IC, .tt, pBad⟩) with
  | .which (.refused r) => s!"refused: {reprStr r}"
  | _ => "answered"
-- `whichLite` has no `whichOK` guard: it answers, soundly for `statusSem`, but `statusSem` reads the
-- unbound `v 1` as description 0 (`Tm.eval`: `env.getD k 0`), so description 1 is reported
-- certainly an answer.  Sound, and not what was asked.
#eval show' (whichLite IC .tt pBad (some 100000))

/-- The ill-scoped body is read as "description 0 refers to bearer 0", for every candidate `x`.
(A `rfl` proof of the corresponding equality of `whichLite` runs times out in the elaborator:
the closure search is not cheaply reducible by definitional unfolding.) -/
theorem pBad_reads_v1_as_d0 (I : Input) (W : World) (x : Nat) :
    Inquiry.WhichHolds I .tt pBad W x ↔ Inquiry.WhichHolds I .tt (r0 (.d 0)) W x := by
  unfold Inquiry.WhichHolds
  have h1 : fsem I W I.laws [x] pBad ↔ W.ref 0 = some 0 := by rw [fsem]; simp [Tm.eval]
  have h2 : fsem I W I.laws [x] (r0 (.d 0)) ↔ W.ref 0 = some 0 := by rw [fsem]; simp [Tm.eval]
  rw [h1, h2]

theorem status_pBad (I : Input) : status I .tt pBad = status I .tt (r0 (.d 0)) := by
  funext x
  unfold status
  congr 2
  · exact decide_eq_decide.mpr (by simp only [pBad_reads_v1_as_d0])
  · exact decide_eq_decide.mpr (by simp only [pBad_reads_v1_as_d0])

end CE22.Examples
