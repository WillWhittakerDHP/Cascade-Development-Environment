import Form.Glue
import Form.TypedDemo

/-!
# Form.GlueDemo — the typed furnace candidate assembled with a duct piece, answered from local
summaries, updated locally, and compared with fresh evaluation

Every `example` is decided by the kernel.  Correctness of the summary route in general is
`Form.Pres.ask_glue`; the examples exhibit it on the connected progression and show each reuse
or recomputation decision.  Reuse: unchanged summaries permit reusing route work with the current
checks (`ask_glue_stored`); a stored answer is reused only when the check outcomes agree as well
(`ask_glue_reuse`, §3); §7 separates the two.

The furnace piece is the observation presentation of the typed account `Form.TypedDemo.A4`
(the direct-vent hypothesis, after the nameplate replaced the atmospheric one; the hypothesis is
held beside the observations, not inside them), with **justified closure** claims
supplied for assembly: the furnace, flue and vent boundaries are claimed closed, and the observed
exhaust connection is declared in scope.  The duct piece connects grille `30` to the return `2`
and the supply `3` to register `31`.  The interface is `I = [2, 3]`; questions are between the
cut set `C = [2, 3, 30, 31]`.
-/

namespace Form.GlueDemo
open Form Form.Pres

/-- The furnace piece (typed account's observations; closure claims supplied for assembly). -/
def F0 : Pres := (((Form.TypedDemo.A4.obs.declarePossible (12, 5)).closeB 1).closeB 4).closeB 5

/-- The duct piece. -/
def D : Pres where
  refs := [2, 3, 30, 31]
  parent := []
  openI := []
  closedB := [2, 3, 30, 31]
  unsettled := []
  known := [(30, 2), (3, 31)]
  possible := [(30, 2), (3, 31)]
  excluded := []

def I : List Nat := [2, 3]
def C : List Nat := [2, 3, 30, 31]

/-! ## 1. Assembly inside the declared scope -/

example : glueB D F0 I = true := by decide
example : cutB D F0 I C = true := by decide

/-- The glued candidate (no renaming, no inferred identity). -/
def G0 : Pres := D.glue F0

-- grille → register through the furnace body: possible, not settled (the body's interior is
-- unknown); fresh evaluation and the four local summaries agree (`ask_glue`)
example : G0.ask [30] [31] 4 = .underdetermined := by decide
example : askSumm G0 (summ (localTop D) C 4) (summ (localTop F0) C 4)
    (summ (botPart D G0.base 0) C 4) (summ (botPart F0 G0.base D.known.length) C 4) [30] [31] 4 =
    .underdetermined := by decide
-- a typed-role question inside the furnace piece is still answered (the collar reaches the vent)
example : G0.ask [12] [5] 1 = .determined true := by decide

/-! ## 2. A local evidence update determines a route -/

/-- Expose blower `10` and exchanger `11`, attach the return to the blower and the supply to the
exchanger, and observe the blower feeding the exchanger: the hidden passage becomes known. -/
def F1 : Pres := (((F0.expose 1 [10, 11] false true).attach 2 1 10).attachS 1 3 11).observePresent (10, 11)

def G1 : Pres := D.glue F1

-- the raw constructors are used inside their checked premises: the checked versions agree
-- (`exposeC` checks an open, declared bearer and fresh distinct parts; `attachC` checks the known
-- whole-level connection and that the target is a declared part of the whole)
example : F0.exposeC 1 [10, 11] false true = some (F0.expose 1 [10, 11] false true) ∧
    (F0.expose 1 [10, 11] false true).attachC 2 1 10 =
      some ((F0.expose 1 [10, 11] false true).attach 2 1 10) := by decide
example : (((1, 3) ∈ ((F0.expose 1 [10, 11] false true).attach 2 1 10).known) ∧
    ((F0.expose 1 [10, 11] false true).attach 2 1 10).parentOf 11 = some 1) := by decide

example : glueB D F1 I = true ∧ cutB D F1 I C = true := by decide
-- determined yes within 5 (the passage has length 3 inside the furnace); within 4 still open
example : G1.ask [30] [31] 5 = .determined true := by decide
example : G1.ask [30] [31] 4 = .underdetermined := by decide

/-! ### Reuse versus recomputation

The duct piece is unchanged and is glued first.  Its stored summaries were computed for `G0`; the
glued `base` did not change (`G0.base = G1.base`) and its offset is `0`, so by the sufficient
invalidation rule its stored summaries are valid for `G1`: only the furnace piece's summaries are
recomputed.  The check below compares the **stored** duct summaries (computed against `G0`) with
duct summaries computed afresh against `G1` — not a piece with itself. -/

example : G0.base = G1.base := by decide
-- `localTop D` depends on the piece alone (by definition); the bottom part depends on the glued
-- base, which is unchanged here, so the stored duct bottom summary equals a fresh one
example : summ (botPart D G0.base 0) C 5 = summ (botPart D G1.base 0) C 5 := by decide
-- the furnace piece's summaries changed: they must be recomputed (route completed)
example : summ (botPart F1 G1.base D.known.length) C 5 ≠ summ (botPart F0 G0.base D.known.length) C 5 := by
  decide
-- reused duct summaries + recomputed furnace summaries = fresh evaluation of the current situation
example : askSumm G1 (summ (localTop D) C 5) (summ (localTop F1) C 5)
    (summ (botPart D G0.base 0) C 5) (summ (botPart F1 G1.base D.known.length) C 5) [30] [31] 5 =
    G1.ask [30] [31] 5 := by decide

/-- **The invalidation rule is sufficient, not necessary**: the raw bottom part of the
furnace piece changes when the glued base and the offset shift, but its interface summary does
not.  Invariance of `summ` under such renumbering is not proved, so stored summaries are still
recomputed when base or offset change. -/
example : botPart F1 G1.base D.known.length ≠ botPart F1 (G1.base + 7) (D.known.length + 3) ∧
    summ (botPart F1 G1.base D.known.length) C 5 =
      summ (botPart F1 (G1.base + 7) (D.known.length + 3)) C 5 := by decide

/-! ## 3. A local update that keeps the summaries and the check outcomes: the answer is reused

Unchanged summaries alone justify reusing the **route work**; reusing a stored **answer** also
needs agreeing check outcomes of the glued candidates (`ask_glue_reuse`).  Here both hold, so
`G1`'s answer is reused *by the theorem*, not only observed to coincide.  §7 shows unchanged
summaries with a changed check. -/

/-- An absence observed inside the furnace piece that no interface passage uses. -/
def F2 : Pres := F1.observeAbsent (10, 5)

example : glueB D F2 I = true := by decide
example : summ (localTop F2) C 5 = summ (localTop F1) C 5 ∧
    summ (botPart F2 (D.glue F2).base D.known.length) C 5 =
      summ (botPart F1 G1.base D.known.length) C 5 := by decide
-- the stable check outcomes required for reusing the whole answer
example : ((D.glue F2).presOK && (D.glue F2).knownOK) = (G1.presOK && G1.knownOK) ∧
    (D.glue F2).resolved = G1.resolved := by decide
/-- Membership agreement from an equality decided by the kernel. -/
theorem memEq {α : Type} {a b : List α} (h : a = b) : ∀ x, x ∈ a ↔ x ∈ b := fun x => by rw [h]

/-- **`G1`'s answer, reused by the contract** (`ask_glue_reuse`). -/
theorem F2_reuse : (D.glue F2).ask [30] [31] 5 = G1.ask [30] [31] 5 :=
  ask_glue_reuse (I := I) (C := C) (glueB_sound (by decide)) (cutB_sound (by decide))
    (glueB_sound (by decide)) (cutB_sound (by decide))
    (by decide) (by decide) 5
    (memEq (by decide)) (memEq (by decide)) (memEq (by decide)) (memEq (by decide))
    (by decide) (by decide)
example : (D.glue F2).ask [30] [31] 5 = G1.ask [30] [31] 5 := by decide

/-! ## 4. A change of the interface: both pieces' summaries are recomputed

A bypass `6` from the heat exchanger into the duct system becomes an additional interface point.  The
cut set changes, so every stored summary is invalid. -/

def F3 : Pres :=
  ((({ F1 with refs := F1.refs ++ [6], closedB := 6 :: F1.closedB } : Pres).declarePossible (11, 6)).observePresent (11, 6))
def D3 : Pres :=
  (({ D with refs := D.refs ++ [6], closedB := 6 :: D.closedB } : Pres).declarePossible (6, 31)).observePresent (6, 31)
def I3 : List Nat := [2, 3, 6]
def C3 : List Nat := [2, 3, 6, 30, 31]

example : glueB D3 F3 I3 = true ∧ cutB D3 F3 I3 C3 = true := by decide
-- the bypass gives a second determined route of the same length
example : (D3.glue F3).ask [30] [31] 5 = .determined true := by decide
example : askSumm (D3.glue F3) (summ (localTop D3) C3 5) (summ (localTop F3) C3 5)
    (summ (botPart D3 (D3.glue F3).base 0) C3 5)
    (summ (botPart F3 (D3.glue F3).base D3.known.length) C3 5) [30] [31] 5 = .determined true := by
  decide
-- the summary of `D` at the cut set `C3` is not the summary of `D3`
example : summ (localTop D) C3 5 ≠ summ (localTop D3) C3 5 := by decide

/-! ## 5. Outside the scope: refused, not approximated -/

-- a coincident name outside the declared interface is not an identification
def Dclash : Pres := { D with refs := D.refs ++ [12], closedB := 12 :: D.closedB }
example : glueB Dclash F0 I = false := by decide
-- a piece whose interior may reach the exterior is not sealed (a passage could switch pieces)
def Dopen : Pres := { D with closedB := [2, 3] }
example : glueB Dopen F0 I = false := by decide
-- the interface must be declared closed and atomic in both pieces
example : glueB D F0 [2, 3, 30] = false := by decide

/-! ## 6. Alternatives are not assembled from summaries

The furnace's interior is declared to consist of its parts — the collar `12` and two exposed point
parts `10`, `11` (no further unknown leaves) — while the observed return and supply connections
stay attached to the whole: which part they reach is unknown.  The glued candidate is not
resolved, so `ask` — and with it the summary route — declines with `msgUnresolved`.  Its
alternatives are answered exactly by running `askAlts` on the glued presentation; no local
construction of them is claimed. -/

def Fc : Pres := ({ F0 with openI := F0.openI.erase 1 } : Pres).expose 1 [10, 11] false true
def Gc : Pres := D.glue Fc

example : glueB D Fc I = true ∧ cutB D Fc I C = true := by decide
example : Gc.resolved = false := by decide
set_option maxRecDepth 8000 in
example : Gc.ask [30] [31] 4 = .unsupported msgUnresolved := by decide
set_option maxRecDepth 8000 in
example : askSumm Gc (summ (localTop D) C 4) (summ (localTop Fc) C 4)
    (summ (botPart D Gc.base 0) C 4) (summ (botPart Fc Gc.base D.known.length) C 4) [30] [31] 4 =
    .unsupported msgUnresolved := by decide
-- `askAlts` run on the glued presentation
set_option maxRecDepth 8000 in
example : Gc.askAlts 4 50 [30] [31] 4 = .underdetermined := by decide
set_option maxRecDepth 8000 in
example : Gc.askAlts 4 50 [30] [31] 3 = .determined false := by decide

/-! ## 7. Unchanged summaries do not preserve the answer by themselves

Two sealed point-only pieces: `Pr` has a known self-connection at `1`; `Qr` connects `0` to `2`.  Observing the
self-connection absent empties `Pr`'s family without touching any passage between cut points:
names, offsets, the glued base and all four summaries are unchanged, but `knownOK` turns false and
the answer changes from `determined true` to `noAdmissible`.  The route work is still reusable — the
stored summaries with the **current** checks give the current answer (`ask_glue_stored`) — while
the whole-answer contract (`ask_glue_reuse`) does not apply because its check premise fails. -/

def Pr : Pres where
  refs := [0, 1]
  parent := []
  openI := []
  closedB := [0, 1]
  unsettled := []
  known := [(1, 1)]
  possible := []
  excluded := []

def Qr : Pres where
  refs := [0, 2]
  parent := []
  openI := []
  closedB := [0, 2]
  unsettled := []
  known := [(0, 2)]
  possible := [(0, 2)]
  excluded := []

def Pr' : Pres := Pr.observeAbsent (1, 1)
def Gr : Pres := Pr.glue Qr
def Gr' : Pres := Pr'.glue Qr
def Ir : List Nat := [0]
def Cr : List Nat := [0, 2]

example : glueB Pr Qr Ir = true ∧ glueB Pr' Qr Ir = true := by decide
example : cutB Pr Qr Ir Cr = true ∧ cutB Pr' Qr Ir Cr = true := by decide
example : Gr.base = Gr'.base ∧ Pr.known.length = Pr'.known.length := by decide
-- all four stored summaries are unchanged
example : summ (localTop Pr) Cr 1 = summ (localTop Pr') Cr 1 := by decide
example : summ (botPart Pr Gr.base 0) Cr 1 = summ (botPart Pr' Gr'.base 0) Cr 1 := by decide
example : summ (botPart Qr Gr.base Pr.known.length) Cr 1 =
    summ (botPart Qr Gr'.base Pr'.known.length) Cr 1 := by decide
-- but a check outcome changes, and with it the answer
example : (Gr.presOK && Gr.knownOK) = true ∧ (Gr'.presOK && Gr'.knownOK) = false := by decide
example : Gr.ask [0] [2] 1 = .determined true ∧ Gr'.ask [0] [2] 1 = .noAdmissible := by decide

/-- **Route work is reusable with the current checks**: the stored summaries (computed for `Gr`)
answer `Gr'` exactly. -/
theorem Gr'_stored : Gr'.ask [0] [2] 1 =
    askSumm Gr' (summ (localTop Pr) Cr 1) (summ (localTop Qr) Cr 1)
      (summ (botPart Pr Gr.base 0) Cr 1) (summ (botPart Qr Gr.base Pr.known.length) Cr 1) [0] [2] 1 :=
  ask_glue_stored (I := Ir) (C := Cr) (glueB_sound (by decide)) (cutB_sound (by decide))
    (by decide) (by decide) 1
    (memEq (by decide)) (memEq (by decide)) (memEq (by decide)) (memEq (by decide))
example : askSumm Gr' (summ (localTop Pr) Cr 1) (summ (localTop Qr) Cr 1)
    (summ (botPart Pr Gr.base 0) Cr 1) (summ (botPart Qr Gr.base Pr.known.length) Cr 1) [0] [2] 1 =
    .noAdmissible := by decide
/-- The changed check alone decides the answer for `Gr'` (`ask_glue_checks`). -/
theorem Gr'_checks : Gr'.ask [0] [2] 1 = .noAdmissible :=
  ask_glue_checks (I := Ir) (C := Cr) (glueB_sound (by decide)) (cutB_sound (by decide)) (by decide)
    (by decide) 1 (by decide)
-- the whole-answer contract's check premise fails here, as it must
example : ¬ ((Gr'.presOK && Gr'.knownOK) = (Gr.presOK && Gr.knownOK)) := by decide

/-! ### The `resolved` premise is needed as well

`Ps` has a closed whole `1` with one point part `5`.  Observing a whole-level self-connection
`1 → 1` (realizable by `5 → 5`) changes neither the four summaries nor `presOK && knownOK`; only
`resolved` changes, and the answer goes from `determined true` to `unsupported msgUnresolved`. -/

def Ps : Pres where
  refs := [0, 1, 5]
  parent := [(5, 1)]
  openI := []
  closedB := [0, 1, 5]
  unsettled := []
  known := []
  possible := []
  excluded := []

def Ps' : Pres := Ps.observePresent (1, 1)
def Gs : Pres := Ps.glue Qr
def Gs' : Pres := Ps'.glue Qr

example : glueB Ps Qr Ir = true ∧ glueB Ps' Qr Ir = true ∧ cutB Ps Qr Ir Cr = true ∧
    cutB Ps' Qr Ir Cr = true := by decide
example : summ (localTop Ps) Cr 1 = summ (localTop Ps') Cr 1 ∧
    summ (botPart Ps Gs.base 0) Cr 1 = summ (botPart Ps' Gs'.base 0) Cr 1 ∧
    summ (botPart Qr Gs.base Ps.known.length) Cr 1 = summ (botPart Qr Gs'.base Ps'.known.length) Cr 1 := by
  decide
example : (Gs.presOK && Gs.knownOK) = (Gs'.presOK && Gs'.knownOK) ∧ Gs.resolved = true ∧
    Gs'.resolved = false := by decide
set_option maxRecDepth 8000 in
example : Gs.ask [0] [2] 1 = .determined true ∧ Gs'.ask [0] [2] 1 = .unsupported msgUnresolved := by decide

end Form.GlueDemo
