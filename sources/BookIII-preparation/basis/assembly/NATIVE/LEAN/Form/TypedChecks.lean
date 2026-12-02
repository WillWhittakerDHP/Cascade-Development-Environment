import Form.Typed

/-!
# Form.TypedChecks — checks of the typed-explanation contract

Every `example` is decided by the kernel.  On a minimal presentation (two settled points, open
boundaries, nothing observed) and a few small variants, this module states the behavior of the
typed explanations and exercises the explanation consumers across the classification statuses
(further checks of the classification policy are in `Form.ContractChecks`):

1. **One completion, not two marginal statements** — when one requirement `Q` is both a
   classification criterion and the conformance requirement, no type-consistent nonconformance
   witness exists, and the explanation says `excluded` (the raw requirement-failure question
   `reqMayFail` still reports that `Q` alone can fail);
2. **inconsistent classification evidence** is propagated as `unassessed`;
3. **compatible types** (`red`, `round`): a viable alternative classification is reported as
   possible, not as misclassification; a declared incompatibility makes it a competitor;
4. **bearer admission** — an undeclared bearer is not admitted; a declared point is still typed
   without exposure;
5. a status matrix (supported / refuted / unresolved / inconsistent / inapplicable / empty family /
   unassessed) for `explNonconforming` and `explMisclassified`;
6. the joint procedure itself: a bottom-completion witness with a nonempty criterion list, an
   exclusion found at the top, an honest `unassessed` where the extremal completions do not decide,
   a resource refusal, and entailment along declared containment;
7. the unobserved explanation across the classification statuses, misclassification decided on
   classification rather than conformance, contradictory variant evidence and a contradictory
   interpretation, and the bearer status reported by the raw requirement interfaces.
-/

namespace Form.TypedChecks
open Form Form.Pres

-- the explanation messages are compared as strings by the kernel
set_option maxRecDepth 20000

/-! ## The base presentation: two settled points, open boundaries, nothing observed -/

def P : Pres := ⟨[1, 2], [], [], [], [], [], [], []⟩
/-- `Q`: "1 reaches 2 within one connection". -/
def q : RReq := ⟨"the same link", [.bearer], [.ext 2], 1⟩
/-- `Q` is both a necessary classification criterion and the conformance requirement of `T`. -/
def T : TypeSpec := ⟨"T", [], [q], [q]⟩
def I : Interp := ⟨[T], [], []⟩
def h : Hyp := ⟨1, "T", []⟩
def A : Account := ⟨P, [h], []⟩

example : P.wellDeclared = true := by decide
example : P.askAlts 2 8 [1] [2] 1 = .underdetermined := by decide

/-! ### One completion, not two marginal statements -/

example : assessType I A h 2 8 = .unresolved := by decide
/-- No completion both meets the criterion `Q` and violates the requirement `Q`. -/
example : explNonconforming I A h q 2 8 = .excluded := by decide
-- the raw marginal question: `Q` alone can fail (a completion without the edge)
example : reqMayFail I P h q 2 8 = .viable := by decide
-- the positive counterpart: an instance meeting the criterion and the requirement is possible
example : explUnobserved I A h q 2 8 = .viable := by decide

/-- The excluded verdict carries its meaning: there is a completion, and none satisfies `Q` and
`¬ Q`. -/
example : ∃ T' qq cs V, I.spec h.type = some T' ∧ q ∈ T'.reqs ∧ h.instReq q = some qq ∧
    T'.criteria.mapM h.instReq = some cs ∧ h.viewC I A.obs = some V ∧
    (assessType I A h 2 8 = .supported ∨ assessType I A h 2 8 = .unresolved) ∧
    (∃ G, V.Completes G) ∧
    ¬ ∃ G, V.Completes G ∧ (∀ c ∈ cs, V.Ans G c.src c.dst c.bound) ∧ ¬ V.Ans G qq.src qq.dst qq.bound :=
  explNonconforming_excluded (by decide)

/-! ### Inconsistent classification evidence -/

def Aconflict : Account := ⟨P, [h], [⟨1, "T", true⟩, ⟨1, "T", false⟩]⟩

example : assessType I Aconflict h 2 8 = .inconsistent := by decide
example : explNonconforming I Aconflict h q 2 8 = .unassessed msgClsInconsistent := by decide
example : explMisclassified I Aconflict h [] 2 8 = .unassessed msgClsInconsistent := by decide
-- contradictory evidence about a *variant* is not read as refutation either
example : explConformingAlt I Aconflict h = .unassessed msgClsInconsistent := by decide

/-! ### A viable alternative is not, by itself, a misclassification -/

def red : TypeSpec := ⟨"red", [], [], []⟩
def round : TypeSpec := ⟨"round", [], [], []⟩
def green : TypeSpec := ⟨"green", [], [], []⟩
/-- No exclusion and no generalization is supplied between `red` and `round`. -/
def Ic : Interp := ⟨[red, round, green], [("red", "green")], []⟩
def hr : Hyp := ⟨1, "red", []⟩
def hc : Hyp := ⟨1, "round", []⟩
def hg : Hyp := ⟨1, "green", []⟩
def Ac : Account := ⟨P, [hr], []⟩

example : Ic.excl hr.type hc.type = false := by decide
example : competitors Ic hr [hc] = [] ∧ alternatives Ic hr [hc] = [hc] := by decide
-- `round` is a viable classification of the bearer …
example : explConformingAlt Ic Ac hc = .viable := by decide
-- … which shows another classification is possible, not that `red` is wrong
example : explMisclassified Ic Ac hr [hc] 2 8 = .unassessed msgAltOnly := by decide
-- a declared incompatibility (`red` / `green`) makes the alternative a competitor
example : competitors Ic hr [hc, hg] = [hg] := by decide
example : explMisclassified Ic Ac hr [hc, hg] 2 8 = .viable := by decide

/-! ### Bearer admission, independent of exposing roles -/

def hu : Hyp := ⟨99, "red", []⟩
def Au : Account := ⟨P, [hu], [⟨99, "red", true⟩]⟩

example : 99 ∉ P.refs := by decide
example : hu.viewC Ic P = none := by decide
example : assessType Ic Au hu 2 8 = .inapplicable msgUndeclaredBearer := by decide
example : explConformingAlt Ic Au hu = .inapplicable msgUndeclaredBearer := by decide
example : explUnobserved Ic Au hu ⟨"any", [.bearer], [.ext 2], 1⟩ 2 8 = .inapplicable msgNotReq ∧
  explUnobserved I ⟨P, [], []⟩ ⟨99, "T", []⟩ q 2 8 = .inapplicable msgUndeclaredBearer := by decide
-- the raw requirement interfaces report the undeclared bearer as inapplicable too
example : assessConf I P ⟨99, "T", []⟩ 2 8 q = .inapplicable msgUndeclaredBearer ∧
    reqMayFail I P ⟨99, "T", []⟩ q 2 8 = .inapplicable msgUndeclaredBearer := by decide
example : P.adopt hu 0 false = none := by decide
-- a declared **point** with no undeclared role is still typed: an open interior is needed only to
-- expose
def Ap : Account := ⟨P, [hr], [⟨1, "red", true⟩]⟩
example : P.isPoint 1 = true := by decide
example : hr.viewC Ic P = some P := by decide
example : assessType Ic Ap hr 2 8 = .supported := by decide
-- existence policy: a declared bearer of unsettled existence receives no verdict
def Punset : Pres := { P with unsettled := [1] }
example : assessType Ic ⟨Punset, [hr], [⟨1, "red", true⟩]⟩ hr 2 8 = .unassessed msgUnsettledBearer := by
  decide

/-! ## Status matrix for the explanation consumers

Type `T0` has no classification criterion and requirement `Q`, so the joint question is decided;
the account varies the classification status. -/

def T0 : TypeSpec := ⟨"T0", [], [], [q]⟩
def T1 : TypeSpec := ⟨"T1", [], [q], [q]⟩
def I0 : Interp := ⟨[T0, T1], [("T0", "T1")], []⟩
def h0 : Hyp := ⟨1, "T0", []⟩
def h1 : Hyp := ⟨1, "T1", []⟩
def acc (cls : List ClassFact) : Account := ⟨P, [h0], cls⟩
def Pempty : Pres := { P with known := [(1, 2)], excluded := [(1, 2)] }

-- supported: the evidence supports `T0`; a type-consistent failure of `Q` is witnessed
example : assessType I0 (acc [⟨1, "T0", true⟩]) h0 2 8 = .supported := by decide
example : explNonconforming I0 (acc [⟨1, "T0", true⟩]) h0 q 2 8 = .viable := by decide
-- policy support rejects misclassification under the evidence policy (`ruledOut`), not as a
-- structural exclusion (`excluded`)
example : explMisclassified I0 (acc [⟨1, "T0", true⟩]) h0 [h1] 2 8 = .ruledOut msgMisSupported := by decide
-- refuted
example : explNonconforming I0 (acc [⟨1, "T0", false⟩]) h0 q 2 8 =
    .inapplicable "the type hypothesis is refuted: conformance to it does not apply" := by decide
-- established under the policy, with its basis (supplied facts)
example : explMisclassified I0 (acc [⟨1, "T0", false⟩]) h0 [h1] 2 8 = .established .facts := by decide
-- unresolved: conditional reasoning stays available through the joint witness (shown here with a
-- criterion-free type; an uncertain criterion with an uncertain requirement may be `unassessed`,
-- see the joint procedure below, `P3o`)
example : explNonconforming I0 (acc []) h0 q 2 8 = .viable := by decide
example : explMisclassified I0 (acc []) h0 [h1] 2 8 = .viable := by decide
-- inconsistent
example : explNonconforming I0 (acc [⟨1, "T0", true⟩, ⟨1, "T0", false⟩]) h0 q 2 8 =
    .unassessed msgClsInconsistent := by decide
example : explMisclassified I0 (acc [⟨1, "T0", true⟩, ⟨1, "T0", false⟩]) h0 [h1] 2 8 =
    .unassessed msgClsInconsistent := by decide
-- inapplicable: an uninterpreted type; an undeclared bearer; a requirement not of the type
example : explNonconforming I0 (acc []) ⟨1, "T9", []⟩ q 2 8 =
    .inapplicable "the type is not in the supplied interpretation" := by decide
example : explNonconforming I0 (acc []) ⟨99, "T0", []⟩ q 2 8 = .inapplicable msgUndeclaredBearer := by
  decide
example : explNonconforming I0 (acc []) h0 ⟨"other", [.bearer], [.ext 2], 2⟩ 2 8 =
    .inapplicable msgNotReq := by decide
-- empty family
example : explNonconforming I0 ⟨Pempty, [h0], []⟩ h0 q 2 8 = .emptyFamily := by decide
example : explMisclassified I0 ⟨Pempty, [h0], []⟩ h0 [h1] 2 8 = .emptyFamily := by decide
-- unassessed: the classification cannot be assessed (a criterion with no node budget), or the
-- bearer's existence is unsettled
example : assessType I0 ⟨P, [h1], []⟩ h1 2 0 = .unassessed "node budget exhausted while assessing a criterion" := by
  decide
example : explNonconforming I0 ⟨P, [h1], []⟩ h1 q 2 0 =
    .unassessed "node budget exhausted while assessing a criterion" := by decide
example : explNonconforming I0 ⟨Punset, [h0], []⟩ h0 q 2 8 = .unassessed msgUnsettledBearer := by decide

/-! ### The unobserved explanation across the same statuses -/

example : explUnobserved I0 (acc [⟨1, "T0", true⟩]) h0 q 2 8 = .viable := by decide
example : explUnobserved I0 (acc [⟨1, "T0", false⟩]) h0 q 2 8 =
    .inapplicable "the type hypothesis is refuted: conformance to it does not apply" := by decide
example : explUnobserved I0 (acc []) h0 q 2 8 = .viable := by decide
example : explUnobserved I0 (acc [⟨1, "T0", true⟩, ⟨1, "T0", false⟩]) h0 q 2 8 =
    .unassessed msgClsInconsistent := by decide
example : explUnobserved I0 (acc []) ⟨99, "T0", []⟩ q 2 8 = .inapplicable msgUndeclaredBearer := by decide
example : explUnobserved I0 ⟨Pempty, [h0], []⟩ h0 q 2 8 = .emptyFamily := by decide
example : explUnobserved I0 ⟨P, [h1], []⟩ h1 q 2 0 =
    .unassessed "node budget exhausted while assessing a criterion" := by decide
example : explUnobserved I0 ⟨Punset, [h0], []⟩ h0 q 2 8 = .unassessed msgUnsettledBearer := by decide
-- the whole table for the base presentation under refuted classification: no positive row
example : explain I ⟨P, [h], [⟨1, "T", false⟩]⟩ h q [] 2 8 =
    [(.unobserved, .inapplicable "the type hypothesis is refuted: conformance to it does not apply"),
     (.misclassified, .established .facts),
     (.nonconforming, .inapplicable "the type hypothesis is refuted: conformance to it does not apply")] := by
  decide

/-! ## Misclassification decided on classification, not conformance

Three points, open boundaries, `1 → 3` observed absent.  `Tm` (held) has requirement `1 → 2`;
`Vm`, declared incompatible, has criterion `1 → 2` and requirement `1 → 3` (impossible here).
The bearer may be a — nonconforming — `Vm`, so misclassification as `Tm` is possible; `Vm` as a
*conforming* variant is excluded. -/

def Pm : Pres := ⟨[1, 2, 3], [], [], [], [], [], [], [(1, 3)]⟩
def r12 : RReq := ⟨"1 to 2", [.bearer], [.ext 2], 1⟩
def r13 : RReq := ⟨"1 to 3", [.bearer], [.ext 3], 1⟩
def Tm : TypeSpec := ⟨"Tm", [], [], [r12]⟩
def Vm : TypeSpec := ⟨"Vm", [], [r12], [r13]⟩
def Im : Interp := ⟨[Tm, Vm], [("Tm", "Vm")], []⟩
def htm : Hyp := ⟨1, "Tm", []⟩
def hvm : Hyp := ⟨1, "Vm", []⟩
def Am : Account := ⟨Pm, [htm], []⟩

example : clsPossible Im Am hvm = .viable ∧ explConformingAlt Im Am hvm = .excluded := by decide
example : explMisclassified Im Am htm [hvm] 2 8 = .viable := by decide
example : explNonconforming Im Am hvm r13 2 8 = .viable := by decide
-- excluded only when the competitor is impossible *as a classification*: with `1 → 2` also absent
def Pm' : Pres := { Pm with excluded := [(1, 3), (1, 2)] }
example : clsPossible Im ⟨Pm', [htm], []⟩ hvm = .excluded := by decide
example : explMisclassified Im ⟨Pm', [htm], []⟩ htm [hvm] 2 8 = .excluded := by decide

/-! ## Contradictory evidence about a variant; a contradictory interpretation -/

-- positive evidence for `Vm` while its criterion cannot hold: not `excluded`, but inconsistent
example : clsPossible Im ⟨Pm', [htm], [⟨1, "Vm", true⟩]⟩ hvm = .unassessed msgClsInconsistent ∧
    explConformingAlt Im ⟨Pm', [htm], [⟨1, "Vm", true⟩]⟩ hvm = .unassessed msgClsInconsistent := by decide
-- a pair declared both exclusive and a generalization is reported, not silently dropped
def Ix : Interp := ⟨[red, round], [("red", "round")], [("red", "round", [])]⟩
example : explMisclassified Ix Ac hr [hc] 2 8 = .unassessed msgContradictoryInterp := by decide

/-! ## The joint procedure (`Pres.viabNoGiven`) beyond entailment -/

/-- Three settled points, open boundaries; `1 → 2` observed. -/
def P3 : Pres := ⟨[1, 2, 3], [], [], [], [], [(1, 2)], [], []⟩
def c12 : Req := ⟨"1 to 2", [1], [2], 1⟩
def c13 : Req := ⟨"1 to 3", [1], [3], 2⟩

-- a witness with a nonempty criterion list: the bottom completion has `1 → 2` and no route to 3
example : P3.viabNoGiven 2 8 [c12] c13 = .viable := by decide
example : ∃ G, P3.JointNo [c12] c13 G := Pres.viabNoGiven_viable (fuel := 2) (budget := 8) (by decide)
-- an exclusion found at the top: with `1 → 2` excluded the criterion fails in every completion
def P3x : Pres := { P3 with known := [], excluded := [(1, 2)] }
example : P3x.viabNoGiven 2 8 [c12] c13 = .excluded := by decide
-- the extremal completions do not decide (a witness exists — the completion with only `1 → 2` —
-- but neither extremal completion is one): honestly `unassessed`, never `excluded`
def P3o : Pres := { P3 with known := [] }
example : P3o.viabNoGiven 2 8 [c12] c13 = .unassessed msgJointUnsup := by decide
-- with no criteria the procedure decides as `viabNo` does
example : P3o.viabNoGiven 2 8 [] c13 = .viable ∧ P3o.viabNo 2 8 ⟨"1 to 3", [1], [3], 2⟩ = .viable := by
  decide
example : P3.viabNoGiven 2 8 [] c12 = .excluded ∧ P3.viabNo 2 8 c12 = .excluded := by decide
-- a resource refusal is not a verdict
example : P3.viabNoGiven 2 0 [c12] c13 = .unassessed msgJointRefused := by decide

/-- Entailment along declared containment: a criterion on the part `5` entails the
requirement on its whole `1`, so the joint failure is excluded with a proof. -/
def Pc5 : Pres := ⟨[1, 2, 5], [(5, 1)], [1], [], [], [], [], []⟩
example : Pc5.wellDeclared = true ∧ entailsReq ⟨"part to 2", [5], [2], 1⟩ ⟨"whole to 2", [1], [2], 1⟩ = false ∧
    Pc5.entailsUp ⟨"part to 2", [5], [2], 1⟩ ⟨"whole to 2", [1], [2], 1⟩ = true := by decide
example : Pc5.viabNoGiven 4 50 [⟨"part to 2", [5], [2], 1⟩] ⟨"whole to 2", [1], [2], 1⟩ = .excluded := by decide

end Form.TypedChecks
