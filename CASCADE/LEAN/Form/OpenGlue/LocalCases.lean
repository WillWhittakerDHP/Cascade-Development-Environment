import Form.OpenGlue.Local

/-!
# Form.OpenGlue.LocalCases — the local procedure against the global ones, on small presentations

Each case states the answer of the local procedure `Form.Pres.Open.Split.askLocal`, of the global
procedure `Form.Pres.ask` and, where the endpoints make `ask` decline, of the exact procedure
`Form.Pres.askQ` (the route atom with no presupposition).  All are checked by evaluation.

1. `reentry` — an open interface holder of unsettled existence: underdetermined, as `ask`; the
   outside summary of the top is a set of loops at the contracted interface holder.
2. `unsettledEndpoint` — an inside endpoint of unsettled existence: `ask` and the local procedure
   both decline; the exact procedure `askQ` answers the route atom without presupposition and with
   the presupposition that the endpoint exists, and the two verdicts differ.
3. `sequence` — a route needing two excursions in sequence from one outside member: *no* when the
   outside allows one of them, underdetermined when it allows both, *yes* when it knows both.
4. `remote` — a known outside connection outside the declared scope: **no admissible situation**,
   although the local top search alone finds the route.
5. `incompatible` — inside evidence excluded by a declaration on the other side: no admissible
   situation.
6. `unsealed` — an inside holder licensed to the exterior moves to the interface; no sealed cut
   puts it inside; the answers agree.
7. `straddle` — an endpoint that is a whole with one part sealed inside and one part placed on the
   interface; no sealed cut has this side; the answers agree.
8. `interfaceWhole` — an interface referent with declared parts, as an endpoint and as a passage.
9. `reuse` — reuse of stored summaries: unchanged summaries with a changed guard
   (`guard_rechecked`); a stale bottom summary after new outside evidence (`stale_bottom`); a stale
   top summary after an outside scope change (`stale_top`); a stored top summary reused for a new
   inside, with a different exterior hub (`top_reused`); the counted licence evaluations of the
   two top pieces (`counts`).
10. `absentEndpoint` — why an endpoint of unsettled existence is declined: with no connection
   licensed, the route atom without presupposition is determined *no*, while with the
   presupposition that the endpoint exists the verdict is underdetermined between *no* and
   *inapplicable*; an answer *no* would merge the two.
11. `outerPart` — an endpoint with a part placed outside the split: `ask` answers, the local
   procedure declines (agreement with `ask` holds on the class `innerB`, not wherever `ask`
   answers).
-/

namespace Form.Pres.Open.LocalCases
open Form Form.Pres Form.Pres.Open

/-! ## 1. An open interface holder of unsettled existence -/

namespace Reentry
def σ : Split := ⟨[1, 4], [3]⟩

theorem local_eq : σ.askLocal Open.Reentry.R [1] [4] 4 = .underdetermined := by decide
theorem global_eq : Open.Reentry.R.ask [1] [4] 4 = .underdetermined := by decide
/-- The top's outside summary: loops at the contracted interface holder `3`. -/
theorem summary : σ.topSumm Open.Reentry.R 4 = [(3, 3, 1), (3, 3, 2), (3, 3, 3), (3, 3, 4)] := by
  decide
end Reentry

/-! ## 2. An inside endpoint of unsettled existence -/

namespace UnsettledEndpoint
/-- Inside closed points `1`, `5` (the latter of unsettled existence); interface `3`, open and of
unsettled existence. -/
def R : Pres := ⟨[1, 3, 5], [], [3], [1, 5], [3, 5], [], [(1, 3), (3, 5)], []⟩
def σ : Split := ⟨[1, 5], [3]⟩

theorem global_declines : (R.ask [1] [5] 2).unsup = true := by decide
theorem local_declines : σ.askLocal R [1] [5] 2 = .unsupported Split.msgUnsettled := by decide
/-- Without presupposition *yes* and *no* are possible; with the presupposition that `5` exists,
*inapplicable* is possible too. -/
theorem exact_eq : R.askQ .tt (.atom (.route [1] [5] 2)) =
      some (.underdetermined ⟨true, true, false⟩) ∧
    R.askQ (.atom (.ex 5)) (.atom (.route [1] [5] 2)) =
      some (.underdetermined ⟨true, true, true⟩) := by decide
end UnsettledEndpoint

/-! ## 3. Two excursions in sequence -/

namespace Sequence
def σ : Split := ⟨[1, 2, 3], [4, 5, 6, 7]⟩
/-- Both excursions known. -/
def RK : Pres := ⟨[1, 2, 3, 4, 5, 6, 7], [], [], [1, 2, 3, 4, 5, 6, 7], [],
  Alternatives.base ++ [(4, 5), (6, 7)], Alternatives.base ++ [(4, 5), (6, 7)], []⟩

theorem one_allowed : σ.askLocal Alternatives.RA [1] [3] 6 = .determined false ∧
    Alternatives.RA.ask [1] [3] 6 = .determined false := by decide
theorem both_allowed : σ.askLocal Alternatives.RAB [1] [3] 6 = .underdetermined ∧
    Alternatives.RAB.ask [1] [3] 6 = .underdetermined := by decide
theorem both_known : σ.askLocal RK [1] [3] 6 = .determined true ∧ RK.ask [1] [3] 6 = .determined true := by
  decide
/-- The bound counts the excursions' lengths: five connections are not enough. -/
theorem bound : σ.askLocal RK [1] [3] 5 = .determined false ∧ RK.ask [1] [3] 5 = .determined false := by
  decide
end Sequence

/-! ## 4. A remote inconsistency -/

namespace Remote
/-- `RAB` with an outside closed point `8` known to connect to `4` without any declared scope. -/
def R : Pres := ⟨[1, 2, 3, 4, 5, 6, 7, 8], [], [], [1, 2, 3, 4, 5, 6, 7, 8], [],
  Alternatives.base ++ [(8, 4)], Alternatives.base ++ [(4, 5), (6, 7)], []⟩
def σ : Split := ⟨[1, 2, 3], [4, 5, 6, 7]⟩

/-- **No admissible situation**, from the global guard, although the local top search finds the
route. -/
theorem no_admissible : σ.askLocal R [1] [3] 6 = .noAdmissible ∧ R.ask [1] [3] 6 = .noAdmissible ∧
    σ.yesWith R (σ.topSumm R 6) [1] [3] 6 = true := by decide
end Remote

/-! ## 5. Incompatible evidence across the cut -/

namespace Incompatible
/-- The inside knows `1 → 4`; a declaration excludes it. -/
def R : Pres := ⟨[1, 2, 3, 4, 5, 6, 7], [], [], [1, 2, 3, 4, 5, 6, 7], [], Alternatives.base,
  Alternatives.base ++ [(4, 5), (6, 7)], [(1, 4)]⟩
def σ : Split := ⟨[1, 2, 3], [4, 5, 6, 7]⟩

theorem no_admissible : σ.askLocal R [1] [3] 6 = .noAdmissible ∧ R.ask [1] [3] 6 = .noAdmissible := by
  decide
end Incompatible

/-! ## 6. An unsealed inside -/

namespace Unsealed
/-- Inside closed point `1` and inside point `2` with an open boundary (licensed to the exterior);
interface `3`, open and of unsettled existence; outside point `9`. -/
def R : Pres := ⟨[1, 2, 3, 9], [], [3], [1], [3], [], [(1, 3)], []⟩
def σ : Split := ⟨[1, 2], [3]⟩

theorem moved : σ.sside R 2 = .face ∧ σ.sside R 1 = .ins := by decide

/-- No sealed cut puts `2` inside. -/
theorem no_cut : ¬ ∃ C : Cut R, C.side 2 = .ins := by
  rintro ⟨C, h⟩
  have := (C.sealed_ext 2 (by decide) h).1
  exact absurd this (by decide)

theorem answers : σ.askLocal R [1] [2] 3 = .underdetermined ∧ R.ask [1] [2] 3 = .underdetermined := by
  decide
end Unsealed

/-! ## 7. A whole straddling the sealed inside and the interface -/

namespace Straddle
/-- `Form.Pres.Open.Straddle.R` with the known connection attached to the moved part `3`. -/
def R : Pres := ⟨[1, 2, 3, 4], [(2, 1), (3, 1)], [], [2, 4], [], [(3, 4)], [(2, 4), (3, 4)], []⟩
def σ : Split := ⟨[1, 2, 3], [4]⟩

theorem not_a_cut : ¬ ∃ C : Cut R, ∀ h ∈ R.holders, C.side h = σ.sside R h := by
  rintro ⟨C, hC⟩
  have h3 : C.side 3 = .face := by rw [hC 3 (by decide)]; decide
  have := C.ups_face 3 (by decide) h3 1 (by decide)
  omega

theorem answers : σ.askLocal R [1] [4] 1 = .determined true ∧ R.ask [1] [4] 1 = .determined true ∧
    σ.askLocal R [2] [4] 1 = .underdetermined ∧ R.ask [2] [4] 1 = .underdetermined := by decide
end Straddle

/-! ## 8. An interface referent with declared parts -/

namespace InterfaceWhole
/-- Inside closed points `1`, `2`; an interface whole `5` with closed point parts `6`, `7`. -/
def R : Pres := ⟨[1, 2, 5, 6, 7], [(6, 5), (7, 5)], [], [1, 2, 6, 7], [], [(1, 6), (7, 2)],
  [(1, 6), (7, 2), (6, 7)], []⟩
def σ : Split := ⟨[1, 2], [6, 7]⟩

theorem passage : σ.askLocal R [1] [2] 3 = .underdetermined ∧ R.ask [1] [2] 3 = .underdetermined := by
  decide
theorem endpoint : σ.askLocal R [1] [5] 1 = .determined true ∧ R.ask [1] [5] 1 = .determined true := by
  decide
end InterfaceWhole

/-! ## 9. Reuse of stored summaries -/

namespace Reuse
/-- Inside closed points `1`, `2`; interface closed points `4`, `5`; outside closed point `8`.  The
inside knows `1 → 4` and `5 → 2`; the outside scope allows `4 → 8 → 5`. -/
def R0 : Pres := ⟨[1, 2, 4, 5, 8], [], [], [1, 2, 4, 5, 8], [], [(1, 4), (5, 2)],
  [(1, 4), (5, 2), (4, 8), (8, 5)], []⟩
/-- New inside evidence outside the scope. -/
def R1 : Pres := ⟨[1, 2, 4, 5, 8], [], [], [1, 2, 4, 5, 8], [], [(1, 4), (5, 2), (1, 2)],
  [(1, 4), (5, 2), (4, 8), (8, 5)], []⟩
/-- New outside evidence: both outside connections known. -/
def R2 : Pres := ⟨[1, 2, 4, 5, 8], [], [], [1, 2, 4, 5, 8], [], [(1, 4), (5, 2), (4, 8), (8, 5)],
  [(1, 4), (5, 2), (4, 8), (8, 5)], []⟩
/-- An outside scope change: `8 → 5` is no longer allowed. -/
def R3 : Pres := ⟨[1, 2, 4, 5, 8], [], [], [1, 2, 4, 5, 8], [], [(1, 4), (5, 2)],
  [(1, 4), (5, 2), (4, 8)], []⟩
/-- A new inside point `10`, which changes the exterior hub. -/
def R4 : Pres := ⟨[1, 2, 4, 5, 8, 10], [], [], [1, 2, 4, 5, 8, 10], [], [(1, 4), (5, 2), (2, 10)],
  [(1, 4), (5, 2), (4, 8), (8, 5), (2, 10)], []⟩
def σ : Split := ⟨[1, 2, 10], [4, 5]⟩

/-- **The guard must be re-run**: new inside evidence leaves both outside summaries unchanged and
turns *underdetermined* into *no admissible situation*. -/
theorem guard_rechecked :
    σ.outsideAgreeB R0 R1 = true ∧ σ.topSumm R1 4 = σ.topSumm R0 4 ∧
      σ.botSumm R1 4 = σ.botSumm R0 4 ∧
      σ.askLocal R0 [1] [2] 4 = .underdetermined ∧ σ.askLocal R1 [1] [2] 4 = .noAdmissible := by
  decide

/-- **The bottom summary depends on the outside evidence**: new outside evidence keeps the top
summary reusable but makes a stored bottom summary give the wrong answer. -/
theorem stale_bottom :
    σ.outsideAgreeB R0 R2 = true ∧ σ.askLocal R2 [1] [2] 4 = .determined true ∧
      σ.askWith R2 (σ.topSumm R0 4) (σ.botSumm R0 4) [1] [2] 4 = .underdetermined := by decide

/-- **The top summary depends on the outside scope**: after a scope change the agreement check
fails, and a stored top summary gives the wrong answer. -/
theorem stale_top :
    σ.outsideAgreeB R0 R3 = false ∧ σ.askLocal R3 [1] [2] 4 = .determined false ∧
      σ.askWith R3 (σ.topSumm R0 4) (σ.botSumm R3 4) [1] [2] 4 = .underdetermined := by decide

/-- **Safe reuse for a new inside**: the outsides agree although the exterior hubs differ, and the
stored top summary answers the new question (`Split.askWith_reuse_top`). -/
theorem top_reused :
    σ.outsideAgreeB R0 R4 = true ∧ R0.hub ≠ R4.hub ∧
      σ.askWith R4 (σ.topSumm R0 5) (σ.botSumm R4 5) [1] [10] 5 = σ.askLocal R4 [1] [10] 5 ∧
      σ.askLocal R4 [1] [10] 5 = R4.ask [1] [10] 5 :=
  ⟨by decide, by decide, σ.askWith_reuse_top R0 (by decide), by decide⟩

/-- The counted sizes on `R0` with bound `4`: four inner holders and four outer leaves (two
interface holders, the outside point and the exterior hub) against six leaves of the top; the
outside summary has five entries. -/
theorem sizes : (σ.innerH R0).length = 4 ∧ (σ.outerL R0).length = 4 ∧ R0.topLeaves.length = 6 ∧
    (σ.topSumm R0 4).length = 5 := by decide

/-- **The counted licence evaluations** on `R0`: the sealing table reads four licences for each of
the two holders declared inside (one outside holder); the inside piece then evaluates one licence for
each of the twelve ordered pairs of inner holders with a sealed-inside end, and the outside piece one
for each of the sixteen ordered pairs of outer leaves.  The global top evaluates `6² = 36`. -/
theorem counts : (σ.sealTC R0).2 = 8 ∧ (σ.topInC R0).2 = 20 ∧ (σ.topOutC R0).2 = 24 ∧
    R0.topLeaves.length * R0.topLeaves.length = 36 := by decide

end Reuse

/-! ## 10. An absent endpoint is not a *no* -/

namespace AbsentEndpoint
/-- Closed points `1` and `5`, both inside, `5` of unsettled existence; nothing is in scope, so no
connection between them is licensed. -/
def R : Pres := ⟨[1, 5], [], [], [1, 5], [5], [], [], []⟩
def σ : Split := ⟨[1, 5], []⟩

/-- Read without presupposition the route atom is determined *no*; with the presupposition that `5`
exists it is underdetermined between *no* and *inapplicable*.  Both procedures decline. -/
theorem declined :
    R.askQ .tt (.atom (.route [1] [5] 2)) = some (.determined .no) ∧
      R.askQ (.atom (.ex 5)) (.atom (.route [1] [5] 2)) =
        some (.underdetermined ⟨false, true, true⟩) ∧
      σ.askLocal R [1] [5] 2 = .unsupported Split.msgUnsettled ∧ (R.ask [1] [5] 2).unsup = true := by
  decide
end AbsentEndpoint

/-! ## 11. An endpoint with a part outside the split -/

namespace OuterPart
/-- A whole `1` with a point part `2`, and a point `3`; the split puts `2` outside. -/
def R : Pres := ⟨[1, 2, 3], [(2, 1)], [], [], [], [], [], []⟩
def σ : Split := ⟨[1, 3], []⟩

/-- `ask` answers; the local procedure declines, its class requiring every holder below an
endpoint to be inside or on the interface (`Split.innerB`). -/
theorem local_declines : R.ask [1] [3] 1 = .underdetermined ∧
    σ.askLocal R [1] [3] 1 = .unsupported Split.msgOuter := by decide
end OuterPart

end Form.Pres.Open.LocalCases
