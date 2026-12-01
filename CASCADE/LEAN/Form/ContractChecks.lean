import Form.TypedChecks
import Form.TypedDemo

/-!
# Form.ContractChecks — checks of the explanation rows, the classification policy, the declared
scope and the unresolved-existence limit

Every `example` and `theorem` here is decided by the kernel during the build.  The base
presentations are those of `Form.TypedChecks`.

1. **Alternative rows** — the alternative rows of `explain` concern the focal bearer and another
   type; an other-bearer hypothesis and the focal type itself are not emitted; a
   declared-incompatible type may be both a viable conforming alternative and the witness of
   possible misclassification; the rows do not read the disputed requirement, fuel or budget.
2. **Classification policy outcomes** — the classification evidence policy is a stated table; its
   outcomes are reported as policy outcomes (`ruledOut`, `established basis`), never as structural
   exclusion; the observations still admit a completion in which a necessary criterion fails; a
   mixed competitor list exhausted partly by evidence is not a structural exclusion.
3. **Scope** — what `possible` and closure do and do not restrict.
4. **The unresolved-existence limit** — a presentation that no splitting resolves, the diagnostic
   naming both remedies, and the all-fuel, all-positive-budget theorem.
-/

namespace Form.ContractChecks
open Form Form.Pres Form.TypedChecks

set_option maxRecDepth 20000

/-! ## Alternative rows are about the focal bearer, of another type

Presentation of `Form.TypedChecks`: two settled points `1`, `2`; types `red`, `round`, `green`;
`red`/`green` declared incompatible; focal hypothesis `hr` = "1 is red". -/

/-- A hypothesis about bearer `2`. -/
def otherBearer : Hyp := ⟨2, "round", []⟩

-- `explConformingAlt` alone: bearer 2 may conform as a `round` under that type's own criteria
example : explConformingAlt Ic Ac otherBearer = .viable := by decide
-- `explain` for the focal hypothesis about bearer 1 does not emit it
example : sameBearerAlts hr [otherBearer] = [] ∧ altRowsOf Ic Ac hr [otherBearer] = [] := by decide
theorem otherBearer_not_emitted (n : String) (x : Viab) :
    (Expl.conformingAlt n, x) ∉ explain Ic Ac hr q [otherBearer] 2 8 := by
  intro hm
  obtain ⟨v, hv, hb, -, -, -⟩ := explain_conformingAlt hm
  simp only [List.mem_singleton] at hv
  subst hv
  exact absurd hb (by decide)

-- the focal type itself — even with other role bindings — is not an alternative row
theorem focalType_not_emitted (n : String) (x : Viab) :
    (Expl.conformingAlt n, x) ∉ explain Ic Ac hr q [hr, ⟨1, "red", [(0, 7)]⟩] 2 8 := by
  intro hm
  obtain ⟨v, hv, -, ht, -, -⟩ := explain_conformingAlt hm
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact ht rfl

-- a type declared INCOMPATIBLE with the focal type still yields a conforming-
-- alternative row, and is also the competitor witnessing possible misclassification.  The two rows
-- answer different questions ("may the bearer be a conforming `green` under `green`'s own
-- criteria and requirements?" / "may the bearer be of a type incompatible with `red`?"); their
-- simultaneous viability is meaningful, and absence of a declared incompatibility is not proof of
-- legitimacy.
example : Ic.excl hr.type hg.type = true := by decide
example : explain Ic Ac hr q [hg] 2 8 =
    [(.unobserved, .inapplicable msgNotReq), (.conformingAlt "green", .viable),
     (.misclassified, .viable), (.nonconforming, .inapplicable msgNotReq)] := by decide

-- the furnace (`Form.TypedDemo` §3): direct-vent is declared incompatible with atmospheric, and is
-- both a viable conforming alternative and the misclassification witness
example : (Expl.conformingAlt "direct-vent", Viab.viable) ∈
      explain TypedDemo.I TypedDemo.A2 TypedDemo.Hatm TypedDemo.rCollarFlue [TypedDemo.Hdv] 3 4 ∧
    (Expl.misclassified, Viab.viable) ∈
      explain TypedDemo.I TypedDemo.A2 TypedDemo.Hatm TypedDemo.rCollarFlue [TypedDemo.Hdv] 3 4 := by
  decide

-- the alternative rows do not read the disputed requirement, fuel or budget
-- (`explain_conformingAlt_indep`): an unrelated requirement and a zero budget give the same row
example : (Expl.conformingAlt "direct-vent", Viab.viable) ∈
    explain TypedDemo.I TypedDemo.A2 TypedDemo.Hatm ⟨"unrelated", [], [], 0⟩ [TypedDemo.Hdv] 0 0 := by
  decide

/-! ## Classification policy outcomes are not completion exclusions

Presentation of `Form.TypedChecks`: two settled points, nothing observed; type `T` whose single
**necessary** criterion is `q` = "1 reaches 2 within one connection". -/

/-- The decision table, row by row (`Form.Typed`, classification section). -/
example :
    clsPolicy true false .fails = .inconsistent ∧ clsPolicy true true .fails = .inconsistent ∧
    clsPolicy false true .fails = .refuted .failedCriterion ∧
    clsPolicy false false .fails = .refuted .failedCriterion ∧
    clsPolicy true true (.unassessed "w") = .inconsistent ∧
    clsPolicy false true (.unassessed "w") = .refuted .facts ∧
    clsPolicy true false (.unassessed "w") = .unassessed "w" ∧
    clsPolicy false false (.unassessed "w") = .unassessed "w" ∧
    clsPolicy true true .notFailed = .inconsistent ∧ clsPolicy false true .notFailed = .refuted .facts ∧
    clsPolicy true false .notFailed = .supported ∧ clsPolicy false false .notFailed = .unresolved := by
  decide

-- the declarative rules agree with the table (`clsPolicy_iff`)
example : ClsPolicy true false .notFailed .supported := .supportedByFacts
example : ClsPolicy false false .fails (.refuted .failedCriterion) := .failRefutes false
example : ¬ ClsPolicy true false .notFailed .unresolved := by
  rw [clsPolicy_iff]; decide

/-- The base account plus one positive classification fact (a nameplate) for bearer 1. -/
def Asup : Account := ⟨P, [h], [⟨1, "T", true⟩]⟩

-- the necessary criterion is underdetermined by the observations …
example : P.askAlts 2 8 [1] [2] 1 = .underdetermined := by decide
-- … the policy nonetheless supports the type on the nameplate …
example : assessType I Asup h 2 8 = .supported := by decide
-- … and misclassification is rejected UNDER THE POLICY (`ruledOut`), not structurally excluded
example : explMisclassified I Asup h [] 2 8 = .ruledOut msgMisSupported := by decide
example : explMisclassified I Asup h [] 2 8 ≠ .excluded := by decide
/-- **The observations are not narrowed to certify the hypothesis**: the same observations admit a
completion in which the necessary criterion fails. -/
theorem supported_yet_criterion_can_fail : ∃ G, P.Completes G ∧ ¬ P.Ans G [1] [2] 1 :=
  Pres.viabNo_viable (P := P) (fuel := 2) (budget := 8) (r := ⟨"the same link", [1], [2], 1⟩)
    (by decide)

/-- Mirror: the criterion holds in every completion, and one negative fact refutes the type. -/
def Aref : Account := ⟨P.observePresent (1, 2), [h], [⟨1, "T", false⟩]⟩

theorem refuted_yet_criterion_holds :
    ∀ G, (P.observePresent (1, 2)).Completes G → (P.observePresent (1, 2)).Ans G [1] [2] 1 :=
  fun G hG => ((Pres.askAlts_determined
    (by decide : (P.observePresent (1, 2)).askAlts 2 8 [1] [2] 1 = .determined true)).2 G hG).2 rfl
-- the refutation is reported with its basis: supplied facts
example : assessType I Aref h 2 8 = .refuted .facts := by decide
example : explMisclassified I Aref h [] 2 8 = .established .facts := by decide

-- a refutation by a failed necessary criterion carries that basis (the furnace, `Form.TypedDemo` §6)
set_option maxRecDepth 8000 in
example : explMisclassified TypedDemo.I TypedDemo.A6 TypedDemo.Hdv [TypedDemo.Hatm] 3 4 =
    .established .failedCriterion := by decide
-- … and that basis has completion content: a necessary criterion fails in every completion of the
-- view (`assessType_refuted_failedCriterion`)
set_option maxRecDepth 8000 in
example :=
  assessType_refuted_failedCriterion (I := TypedDemo.I) (A := TypedDemo.A6) (h := TypedDemo.Hdv)
    (fuel := 3) (budget := 4) (by decide)

/-! ### A mixed competitor list

Presentation `Pm'` of `Form.TypedChecks`: three settled points, `1 → 3` and `1 → 2` observed absent.  `Tm`
is held.  `Vm` (criterion `1 → 2`) is structurally impossible.  `Wm` has no criterion — it is
structurally realizable — but a supplied negative fact refutes it. -/

def Wm : TypeSpec := ⟨"Wm", [], [], []⟩
def Imx : Interp := ⟨[Tm, Vm, Wm], [("Tm", "Vm"), ("Tm", "Wm")], []⟩
def hwm : Hyp := ⟨1, "Wm", []⟩
def Amx : Account := ⟨Pm', [htm], [⟨1, "Wm", false⟩]⟩

example : assessType Imx Amx htm 2 8 = .unresolved := by decide
example : competitors Imx htm [hvm, hwm] = [hvm, hwm] := by decide
example : clsPossible Imx Amx hvm = .excluded ∧
    clsPossible Imx Amx hwm = .ruledOut "classification evidence refutes this type" := by decide
-- `Wm` is structurally realizable: without the fact it is a possible classification
example : clsPossible Imx ⟨Pm', [htm], []⟩ hwm = .viable := by decide
-- exhaustion of the supplied list under policy and structure is an evidence-policy rejection,
-- not `excluded`
example : explMisclassified Imx Amx htm [hvm, hwm] 2 8 = .ruledOut msgMisExhausted := by decide
-- the structural outcome `excluded` holds when every supplied competitor is structurally
-- impossible …
example : explMisclassified Imx Amx htm [hvm] 2 8 = .excluded := by decide
-- … and an empty supplied list is a lack of competitors, not an exclusion
example : explMisclassified Imx Amx htm [] 2 8 = .unassessed msgNoCompetitor := by decide

/-! ## What `possible` and closure restrict

Presentation `P` of `Form.TypedChecks`. -/

-- missing is not absent
example : P.ask [1] [2] 1 = .underdetermined := by decide
-- with no closed boundary, `possible` restricts nothing: a known connection is admitted
example : P.possible = [] ∧ (P.observePresent (1, 2)).ask [1] [2] 1 = .determined true := by decide

/-- Both boundaries claimed closed; no permitted crossing. -/
def Pc : Pres := { P with closedB := [1, 2] }

example : Pc.ask [1] [2] 1 = .determined false := by decide
example : (Pc.observePresent (1, 2)).ask [1] [2] 1 = .noAdmissible := by decide
-- closing a point's boundary does not settle whether it connects to itself
example : Pc.ask [1] [1] 1 = .underdetermined := by decide

/-! ## The unresolved-existence limit

`resolved` has two parts; the exact alternatives split only on the first.  `Pd` fails only the
second: a settled closed whole `1` whose declared parts `5`, `6` are both of
unsettled existence, beside an unrelated settled point `2`. -/

def Pd : Pres where
  refs := [1, 2, 5, 6]
  parent := [(5, 1), (6, 1)]
  openI := []
  closedB := []
  unsettled := [5, 6]
  known := []
  possible := []
  excluded := []

example : Pd.wellDeclared = true ∧ (Pd.presOK && Pd.knownOK) = true ∧ Pd.endpointsOK [2] [2] = true := by
  decide
example : Pd.resolved = false ∧ Pd.splitStep = none := by decide
-- the diagnostic names both remedies (splitting an attachment, supplying existence evidence)
example : Pd.ask [2] [2] 1 = .unsupported msgUnresolved := by decide
-- unsupported, not inconsistent: the family is nonempty
example : Pd.ask [2] [2] 1 ≠ .noAdmissible := by decide
/-- **Every fuel, every positive budget**: splitting cannot answer this question
(`askAlts_noSplit_unsupported`). -/
theorem Pd_unsupported_all (fuel b : Nat) : Pd.askAlts fuel (b + 1) [2] [2] 1 = .unsupported msgAltUnsup :=
  askAlts_noSplit_unsupported (P := Pd) (by decide) (hu := (by decide : Pd.ask [2] [2] 1 = .unsupported msgUnresolved))
    fuel b (by decide) (by decide)
-- budget zero is the separate resource refusal
theorem Pd_budget_zero (fuel : Nat) : Pd.askAlts fuel 0 [2] [2] 1 = .refused 0 :=
  askAlts_zero Pd fuel [2] [2] 1 (by decide) (by decide)
-- existence evidence for one part is what unblocks it
example : (Pd.establish 5).ask [2] [2] 1 = .underdetermined := by decide

end Form.ContractChecks
