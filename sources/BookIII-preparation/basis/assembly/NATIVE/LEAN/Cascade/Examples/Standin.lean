import Cascade.Standin
import Cascade.Standin.Refine

/-!
# Cascade.Examples.Standin — a concealed branch circuit with an unknown number of junctions

Story (an inspection setting).  A breaker `B` is known to feed a cable that
enters a wall cavity at a junction box `J1` (seen at the panel and the first box).  Somewhere
beyond, the kitchen counter receptacle `R` is fed.  Whether there are further concealed
junctions, how many, and how they connect is unknown.  Question: "is `R` fed from `B` through at
most `ℓ` cable segments?"  (Formally this is only the bounded supplied route relation; the
electrical meaning is the domain author's.)

Slots (declared universe of 6): `0 = B`, `1 = R` (ports), `2 = J1` (named: it was seen),
`3, 4` anonymous possible junctions (existence unknown), `5` an anonymous slot declared absent.
-/

namespace Cascade.Examples.Standin
open Cascade Prep Combined Cascade.Standin

abbrev N := 6
def s (i : Nat) (h : i < N := by decide) : Fin N := ⟨i, h⟩
def ed (a b : Nat) : GEdge := ⟨a, b, .always⟩

/-- The initial stand-in: `B → J1` known; every other connection among possibly present slots is
unknown, except `B → R` (excluded: no direct home run at the panel). -/
def p0 : Standin N where
  ports := [s 0, s 1]
  named := [s 2]
  presentLo := [s 0, s 1, s 2]
  maybe := [s 3, s 4]
  known := [ed 0 2]
  possible := [ed 2 1, ed 2 3, ed 3 1, ed 2 4, ed 4 1, ed 3 4, ed 4 3, ed 3 5, ed 5 1]
  excluded := [ed 0 1]

def B : List (Fin N) := [s 0]
def R : List (Fin N) := [s 1]

/-! ### Kernel-checked executions (`decide`) -/

/-- Within 3 segments the answer is genuinely underdetermined, with realized witnesses. -/
example : ask p0 B R 3 = .underdetermined p0.hiN p0.known := by decide

/-- The anonymous slot 5 is declared absent, so `3 → 5` and `5 → 1` never enter `hiN`. -/
example : p0.hiN = [ed 0 2, ed 2 1, ed 2 3, ed 3 1, ed 2 4, ed 4 1, ed 3 4, ed 4 3] := by decide

/-- Relevant unknowns for `ℓ = 3`: the unknown edges on some bounded `B`–`R` walk of `hiN`
(`3 → 4` and `4 → 3` lie on no such walk of length `≤ 3`). -/
example : p0.relevant B R 3 = [ed 2 1, ed 2 3, ed 3 1, ed 2 4, ed 4 1] := by decide

/-- With `ℓ = 2` only the direct `J1 → R` connection is relevant. -/
example : p0.relevant B R 2 = [ed 2 1] := by decide

/-- `J1 → R` is decisive-yes (known `B → J1` plus it gives a route of 2). -/
example : routeB N (ed 2 1 :: p0.known) B R 3 = true := by decide

/-- No single absence is decisive-no at `ℓ = 3` (other concealed paths remain). -/
example : (p0.relevant B R 3).all
    (fun e => routeB N (p0.hiN.filter (· ≠ e)) B R 3) = true := by decide

/-- A tracer shows no direct `J1 → R` run: still underdetermined (via concealed junctions). -/
def p1 : Standin N := p0.supplyAbsent (ed 2 1)
example : ask p1 B R 3 = .underdetermined p1.hiN p1.known := by decide

/-- **Hidden length.** After that supply, any route needs ≥ 3 segments: at `ℓ = 2` the answer
is determined `no` although a route is still possible at `ℓ = 3`. -/
example : ask p1 B R 2 = .determined false := by decide

/-- Opening the wall shows that the only further junction is slot 3 and it feeds `R`; slot 4
does not exist.  (Slot 4 is declared absent by removing it from `maybe`.) -/
def p2 : Standin N := { (p1.supplyPresent (ed 2 3)).supplyPresent (ed 3 1) with maybe := [s 3] }
example : ask p2 B R 3 = .determined true := by decide

/-- Alternatively: slot 3 and 4 both shown not to exist → determined `no`. -/
def p3 : Standin N := { p1 with maybe := [] }
example : ask p3 B R 3 = .determined false := by decide

/-! ### Outcomes kept distinct -/

/-- A question about an anonymous junction is not supported (no identity across completions). -/
example : ask p0 B [s 3] 3 =
    .unsupported "question names an anonymous hidden slot (no identity across completions)" := by
  decide

/-- Contradictory declarations: `J1 → R` known **and** excluded → no admissible completion
(never a vacuous `yes`). -/
def pBad : Standin N := { p0 with known := ed 2 1 :: p0.known, excluded := ed 2 1 :: p0.excluded }
example : ask pBad B R 3 = .noAdmissible := by decide

/-- Positive length: a zero bound never has a route. -/
example : ask p0 B R 0 = .determined false := by decide

/-- Resource refusal is its own outcome. -/
example : askUngated [p0, p1] 1 B R 3 = .refused 1 := by decide

/-! ### Correlated alternatives: exact union versus the interval hull (invented passage) -/

/-- Alternative A: the cable from `B` ends at `J1`; `J1 → R` is excluded. -/
def altA : Standin N :=
  { ports := [s 0, s 1], named := [s 2], presentLo := [s 0, s 1, s 2], maybe := [],
    known := [ed 0 2], possible := [], excluded := [ed 2 1] }
/-- Alternative B: `J1 → R` exists but `J1` is fed from elsewhere; `B → J1` is excluded. -/
def altB : Standin N :=
  { ports := [s 0, s 1], named := [s 2], presentLo := [s 0, s 1, s 2], maybe := [],
    known := [ed 2 1], possible := [], excluded := [ed 0 2] }

/-- Exact: in neither alternative is `R` fed from `B`. -/
example : askUngated [altA, altB] 2 B R 2 = .determined false := by decide

/-- The interval hull joins `B → J1` and `J1 → R` from different alternatives and cannot decide
(abstraction-induced, not genuine underdetermination). -/
example : askHull [altA, altB] B R 2 = .inconclusive := by decide

/-- A genuinely underdetermined union (one alternative feeds `R`). -/
def altC : Standin N := { altA with known := [ed 0 2, ed 2 1], excluded := [] }
example : askUngated [altA, altC] 2 B R 2 = .underdetermined altC.hiN altA.known := by decide

/-! ### Refinement composition: decisiveness is not stable; revision widens -/

open Cascade.Standin.Refine in
/-- **Decisiveness is not stable**: `J4 → R` is not decisive at `p1`, but
becomes decisive once `J1 → J3` is shown absent — the next useful supply must be recomputed
after each supply. -/
theorem decisive_not_stable : decisive p1 B R 3 (ed 4 1) = false ∧
    decisive (p1.supplyAbsent (ed 2 3)) B R 3 (ed 4 1) = true := by decide

open Cascade.Standin.Refine in
/-- Revising "there are no further junctions" (`p3`) back to "slots 3 and 4 may exist" (`p1`)
is a widening: every completion of `p3` survives, and the determined `no` becomes
underdetermined. -/
theorem revise_changes_answer : Widens p3 p1 ∧ ask p3 B R 3 = .determined false ∧
    ask p1 B R 3 = .underdetermined p1.hiN p1.known := by
  refine ⟨⟨fun u hu => hu, fun u hu => ?_, fun e he => he, fun e he => he, fun e he => he⟩,
    by decide, by decide⟩
  simp only [p3, Standin.upSlots, List.append_nil] at hu
  exact List.mem_append_left _ hu

/-- The actual (unknown to the procedure) wiring: `B → J1 → J3 → R`; slot 4 does not exist. -/
def truth (e : GEdge) : Bool := [ed 0 2, ed 2 3, ed 3 1].contains e

open Cascade.Standin.Refine in
/-- **The observation loop `investigate`, strict identity policy.**  At `ℓ = 3` one observation is
asked (`J1 → R`: absent); every remaining relevant unknown edge touches an anonymous slot, so the
loop stops underdetermined and reports which slots would have to be individuated. -/
example : investigate p0 B R 3 truth 10 = ([(ed 2 1, false)],
      .underdetermined p1.hiN p1.known) ∧
    individuationNeeds p1 B R 3 = [3, 4] := by decide

open Cascade.Standin.Refine in
/-- After the author individuates the possible junctions (a representation commitment: "if a
further junction is fed from `J1`, call it `J3`; a second one `J4`" — legitimate here because
slots 3 and 4 are interchangeable in `p1`), the loop asks two more observations and settles. -/
example : investigate { p1 with named := [s 2, s 3, s 4] } B R 3 truth 10 =
    ([(ed 2 3, true), (ed 3 1, true)], .determined true) := by decide

open Cascade.Standin.Refine in
/-- At `ℓ = 2` one observation suffices. -/
example : investigate p0 B R 2 truth 10 = ([(ed 2 1, false)], .determined false) := by decide

open Cascade.Standin.Refine in
/-- **Hull inconclusive**: on the correlated alternatives `altA`, `altB` the interval hull cannot
decide, while the exact union is determined `no`. -/
theorem hull_inconclusive_example : askHull [altA, altB] B R 2 = .inconclusive := by decide

/-! ### Boundaries of the stand-in procedures -/

/-- A **named** hidden slot whose existence is unknown cannot be a route endpoint here: "no route"
and "no such endpoint" are different answers (presupposition), so `ask` declines. -/
def pNamedMaybe : Standin N := { p0 with named := [s 2, s 3] }
set_option maxRecDepth 8000 in
example : ask pNamedMaybe B [s 3] 3 = .unsupported "an endpoint's existence is unsettled: the \
    route question's presupposition is not supplied (ask existence first, or use the general \
    core)" := by decide

/-- **Relevance does not transfer to unions** (correlated alternatives): the edge `x → y`
(slots 3 → 4) lies on no `B`–`R` walk of either alternative, yet supplying it decides the
question, because it discriminates between the alternatives. -/
def corr1 : Standin N :=
  { ports := [s 0, s 1], named := [s 3, s 4], presentLo := [s 0, s 1, s 3, s 4], maybe := [],
    known := [ed 0 1], possible := [], excluded := [ed 3 4] }
def corr2 : Standin N :=
  { ports := [s 0, s 1], named := [s 3, s 4], presentLo := [s 0, s 1, s 3, s 4], maybe := [],
    known := [ed 3 4], possible := [], excluded := [ed 0 1] }
example : askUngated [corr1, corr2] 2 B R 1 = .underdetermined corr1.hiN corr2.known ∧
    corr1.relevant B R 1 = [] ∧ corr2.relevant B R 1 = [] ∧
    askUngated [corr1.supplyPresent (ed 3 4), corr2.supplyPresent (ed 3 4)] 2 B R 1 =
      .determined false := by decide

/-! ## Presence information changes route answers -/

namespace Presence
open Cascade Prep Combined

def ed (a b : Nat) : GEdge := ⟨a, b, .always⟩

/-- Known-present endpoints `s = 0`, `t = 1`; a hidden member `h = 2` of unsettled existence;
possible connections `s → h`, `h → t`. -/
def pPresence : Standin 3 where
  ports := [⟨0, by decide⟩, ⟨1, by decide⟩]
  named := [⟨2, by decide⟩]
  presentLo := [⟨0, by decide⟩, ⟨1, by decide⟩]
  maybe := [⟨2, by decide⟩]
  known := []
  possible := [ed 0 2, ed 2 1]
  excluded := []

/-- The same, after establishing that `h` is absent. -/
def pAbsent : Standin 3 := { pPresence with maybe := [] }

theorem presence_changes_answer :
    (ask pPresence [⟨0, by decide⟩] [⟨1, by decide⟩] 2 = .underdetermined pPresence.hiN pPresence.known) ∧
    ask pAbsent [⟨0, by decide⟩] [⟨1, by decide⟩] 2 = .determined false := by
  decide

end Presence

end Cascade.Examples.Standin
