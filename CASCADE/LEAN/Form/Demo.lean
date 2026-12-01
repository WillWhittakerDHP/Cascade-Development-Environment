import Form.Types
import Form.Assemble

/-!
# Form.Demo — one connected progression on a furnace and its ducts

Every `example` below is decided by the kernel (`decide`): these are
kernel-checked facts about the executable procedures; their *meaning* is given by the theorems of
`Form.Pres` / `Form.Ops` / `Form.Types` / `Form.Assemble` cited in each step.

Referents: `1` furnace (the candidate), `2` return duct, `3` supply trunk, `4` flue, `5` exterior
wall vent; exposed parts `10` blower, `11` heat exchanger.  The declared scope (`possible`) says
which crossings of claimed-closed boundaries are permitted; the evidence (`known`, `excluded`)
says what is established.  The typed progression continues in `Form.TypedDemo`, and the local
assembly in `Form.GlueDemo`.
-/

namespace Form.Demo
open Form Form.Pres

/-! ## 1. A whole with an unknown interior is not a point -/

/-- The furnace as a **body** (open interior); every boundary is **explicitly claimed closed**
(omitting `closedB` would leave them open); the duct connections are in scope and observed. -/
def P0 : Pres where
  refs := [1, 2, 3, 4, 5]
  parent := []
  openI := [1]
  closedB := [1, 2, 3, 4, 5]
  unsettled := []
  known := [(2, 1), (1, 3)]
  possible := [(2, 1), (1, 3)]
  excluded := []

/-- The same declarations read with the furnace as a **point** (as a stand-in reading does: every
slot is atomic, passage is free). -/
def P0pt : Pres := { P0 with openI := [] }

-- return duct → supply trunk within 2: the body reading leaves passage through the unknown
-- interior open; the point reading silently asserts it.
example : P0.ask [2] [3] 2 = .underdetermined := by decide
example : P0pt.ask [2] [3] 2 = .determined true := by decide

/-! ## 2. Expose parts: pure unfolding, then evidence -/

/-- Blower and heat exchanger exposed as points of **unsettled** existence (`fieldA_expose_eq`:
every answer field of the unexposed presentation is unchanged). -/
def P1 : Pres := P0.expose 1 [10, 11] false false

example : P1.ask [2] [3] 2 = .underdetermined := by decide
-- a question naming a part whose existence is unsettled is declined, not answered `no`
example : (P1.ask [10] [3] 1).unsup = true := by decide

/-- Parts asserted present. -/
def P2 : Pres := P0.expose 1 [10, 11] false true

example : P2.ask [2] [3] 2 = .underdetermined := by decide
example : P2.ask [10] [3] 1 = .underdetermined := by decide

/-- **Attachment evidence** (`attach_iff`): the return duct lands on the blower.  The declared
scope is untouched; the whole-level evidence is replaced by the more specific evidence. -/
def P3 : Pres := P2.attach 2 1 10

example : P3.known = [(1, 3), (2, 10)] ∧ P3.possible = [(2, 1), (1, 3)] := by decide
example : P3.ask [2] [3] 2 = .underdetermined := by decide

/-- Source-side attachment evidence (`attachS_iff`): the supply connection leaves from the heat
exchanger; and internal evidence: the blower feeds the heat exchanger (both parts have open
boundaries, so this needs no declaration). -/
def P4 : Pres := (P3.attachS 1 3 11).observePresent (10, 11)

example : P4.known = [(10, 11), (2, 10), (11, 3)] := by decide
-- with this evidence the hidden length is visible: within 2 still open (a direct passage remains
-- possible), within 3 determined.
example : P4.ask [2] [3] 2 = .underdetermined := by decide
example : P4.ask [2] [3] 3 = .determined true := by decide

/-! ## 3. Exterior: closure claims and scope revision -/

-- with every boundary claimed closed, the exterior vent is unreachable
example : P4.ask [2] [5] 2 = .determined false := by decide

/-- **Scope revision** (`openBnd_sup`, `fieldA_openBnd`): open the furnace's and the vent's
boundaries.  Unrepresented connections become possible; the determined `no` was relative to the
closure claim. -/
def P5 : Pres := (P4.openBnd 1).openBnd 5

example : P5.ask [2] [5] 2 = .underdetermined := by decide
-- an established absence of the *direct* connection does not close the boundary: a route through
-- an unrepresented member remains possible at bound 3 (blower → exterior member → vent)
example : (P5.observeAbsent (1, 5)).ask [2] [5] 1 = .determined false := by decide
example : (P5.observeAbsent (1, 5)).ask [2] [5] 3 = .underdetermined := by decide

/-! ## 4. Unresolved attachment to a closed whole: exact alternatives under a node budget -/

/-- A closed whole `1` with two point parts and an unresolved incoming connection; the scope
permits the return to land on either part. -/
def Pc : Pres where
  refs := [1, 2, 3, 10, 11]
  parent := [(10, 1), (11, 1)]
  openI := []
  closedB := [1, 2, 3, 10, 11]
  unsettled := []
  known := [(2, 1), (10, 3)]
  possible := [(2, 10), (2, 11), (10, 3)]
  excluded := []

-- the single procedure declines to decide `no` (yes is possible); the exact alternatives decide
example : (Pc.ask [2] [3] 2).unsup = true := by decide
example : (alts 3 Pc).length = 2 := by decide
-- three search nodes (one split, two leaves): budget 3 answers, budget 2 refuses, budget 0
-- refuses before any splitting (`askAlts_zero`)
example : Pc.askAlts 3 3 [2] [3] 2 = .underdetermined := by decide
example : Pc.askAlts 3 2 [2] [3] 2 = .refused 2 := by decide
example : Pc.askAlts 3 0 [2] [3] 2 = .refused 0 := by decide
-- insufficient splitting fuel is a refusal too, never an unsupported or semantic verdict
example : Pc.askAlts 0 10 [2] [3] 2 = .refused 10 := by decide
-- the same with the unresolved connection leaving the closed whole
example : ({ Pc with known := [(1, 3), (2, 10)], possible := [(2, 10), (10, 3), (11, 3)] } :
    Pres).askAlts 3 3 [2] [3] 2 = .underdetermined := by decide

/-- **Failure under an unresolved attachment is viable, not established**: both a satisfying and a
failing completion exist ({2→10, 10→3} and {2→11, 10→3}), so failure of the requirement is
**viable**; the unresolved presentation does not make it a definite `false`. -/
def rRS : Req := ⟨"return reaches supply within 2", [2], [3], 2⟩

example : Pc.viabNo 3 3 rRS = .viable := by decide
example : Pc.viabJoint [rRS] = .viable := by decide
-- with too small a budget the failure is **unassessed**, not excluded
example : Pc.viabNo 3 2 rRS = .unassessed "node budget or splitting fuel exhausted (resource refusal)" := by
  decide

/-- **Empty family**: the observations are contradictory, so no variant — not even one with no
requirements — is viable. -/
def Pe : Pres := { P0 with known := [(2, 1)], excluded := [(2, 1)] }

example : Pe.ask [2] [3] 2 = .noAdmissible := by decide
example : Pe.viabJoint [] = .emptyFamily := by decide

/-! ## 5. Well-formedness is checked before evidence is read -/

-- a part with two declared wholes is declined, not reported as contradictory evidence
example : (({ Pc with parent := [(10, 1), (10, 2), (11, 1)] } : Pres).ask [2] [3] 2).unsup = true := by
  decide
-- an undeclared endpoint in the evidence is malformed input, not inconsistency
example : (({ Pc with known := [(2, 1), (10, 99)] } : Pres).ask [2] [3] 2).unsup = true := by decide
-- duplicate exposed part names are excluded by `ExposeOK.nodup`; their result is rejected as
-- malformed
example : (P0.expose 1 [12, 12] false true).wellDeclared = false := by decide

/-! ## 6. Requirement assessment (`Form.Types`): inability is not inapplicability -/

def rFlue : Req := ⟨"exhaust to flue", [1], [4], 1⟩

/-- Furnace, flue and vent boundaries open (no closure claim); nothing recorded about exhaust. -/
def PA : Pres := { P0 with closedB := [2, 3] }

-- omission is not closure: the requirement is unresolved, not a mismatch
example : PA.assessReq 3 4 rFlue = .unresolved := by decide

/-- The direct furnace–flue connection is established absent: an established mismatch, and the
candidate stays represented (`assess_mismatch_represented`). -/
def PB : Pres := PA.observeAbsent (1, 4)

example : PB.assessReq 3 4 rFlue = .mismatch := by decide
-- the generic family (flue *or* wall vent) is not given one subtype's interface
example : PB.assessReq 3 4 ⟨"exhaust to flue or vent", [1], [4, 5], 1⟩ = .unresolved := by decide
-- a requirement naming an undeclared role is inapplicable; one naming a declared referent of
-- unsettled existence is unassessed (inability), not inapplicable
example : PB.assessReq 3 4 ⟨"collar to flue", [12], [4], 1⟩ =
    .inapplicable "the requirement names a referent not declared in this candidate" := by decide
example : (PB.expose 1 [12] true false).assessReq 3 4 ⟨"collar to flue", [12], [4], 1⟩ =
    .unassessed "the existence of an endpoint is unsettled: supply existence evidence (establish / normalize)" := by
  decide

/-! ## 7. Local pieces as complete graphs: exact gluing, reuse and its failure

These are the complete-graph laws of `Form.Assemble`; the **partial-candidate** assembly that
consumes them is `Form.Glue` / `Form.GlueDemo`. -/

/-- Furnace interior: return inlet `20` → blower `21` → exchanger `22` → supply outlet `23`. -/
def Efur : List Edge := [(20, 21), (21, 22), (22, 23)]
/-- Duct piece: grille `30` → return inlet `20`; supply outlet `23` → register `31`. -/
def Educt : List Edge := [(30, 20), (23, 31)]
def Iface : List Nat := [20, 23, 30, 31]

theorem sepFD : Separated Efur Educt Iface := separatedB_sound (by decide)

example : glueAsk (summ Efur Iface 5) (summ Educt Iface 5) [30] [31] 5 = true :=
  (glueAsk_iff sepFD (by decide) (by decide)).2 (routeB_iff.1 (by decide))
example : glueAsk (summ Efur Iface 4) (summ Educt Iface 4) [30] [31] 4 = false :=
  Bool.eq_false_iff.2 fun h =>
    (routeB_false_iff.1 (by decide)) ((glueAsk_iff sepFD (by decide) (by decide)).1 h)

def Efur' : List Edge := Efur ++ [(21, 22)]
example : summ Efur' Iface 5 = summ Efur Iface 5 := by decide

def Efur'' : List Edge := Efur ++ [(20, 23)]
example : summ Efur'' Iface 3 ≠ summ Efur Iface 3 := by decide
theorem sepFD'' : Separated Efur'' Educt Iface := separatedB_sound (by decide)
example : glueAsk (summ Efur'' Iface 3) (summ Educt Iface 3) [30] [31] 3 = true :=
  (glueAsk_iff sepFD'' (by decide) (by decide)).2 (routeB_iff.1 (by decide))

example : separatedB Efur [(21, 31)] Iface = false := by decide

end Form.Demo
