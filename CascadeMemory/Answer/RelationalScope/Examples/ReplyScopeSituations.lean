import CascadeMemory.Answer.RelationalScope.SupportBridge

/-!
# Small cases of the scope report and its supports

There are three listed situations: `Ta` has `R(0)`, `Tb` has `S(0)`, `Tc`
has neither; the question is "`R(0)`?".  The reports are computed by `decide` on
`Setting.askScoped relationalCatalogue`; the location of the supports follows from
`Cascade.Answer.Scope.Converse.label_iff` at `relationalFamCat`, as in `qE_bridge`.

* **emptied by added supply** (the reply is *no admissible situation*, and the family is empty (`qE_empty`), outside the
  nonempty hypothesis of `Cascade.Withdrawal.determined_sub_iff`): recorded `R(0)`, hypothetical `¬R(0)`;
* **warranted**: recorded `R(0)` with an idle hypothesis;
* **untagged**: untagged `R(0)`, recorded `⊤`;
* **no premises**: the reply is underdetermined and the label is `onlyWarranted`.
-/

namespace Cascade.Answer.RelationalScope.SupportBridge.Examples.ReplyScopeSituations
open Cascade Cascade.Answer Cascade.Language Cascade.Support Cascade.Answer.Scope.Converse

def ar : ℕ → List ℕ := fun _ => [0]
def R (c : ℕ) : Formula (codedSig ar) := .rel (0 : ℕ) [.const c]
def S (c : ℕ) : Formula (codedSig ar) := .rel (1 : ℕ) [.const c]
def hold (r s : List (List ℕ)) : ℕ → List (List ℕ) := fun x => if x = 0 then r else s
def tbl (r s : List (List ℕ)) : Table (codedSig ar) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none, hold r s⟩
def Ta := tbl [[0]] []
def Tb := tbl [] [[0]]
def Tc := tbl [] []
def ask3 (cs : List (Formula (codedSig ar))) : RelationalAsk :=
  ⟨ar, fun c => if c = 0 then some 0 else none, .listed ⟨[Ta, Tb, Tc], cs⟩, ⟨.tt, R 0⟩⟩

def dflt : RelationalPolicy := Setting.relational.default

/-! ### Emptied by added supply -/

def qE := ask3 [R 0, .not (R 0)]
def tE : List Status := [.recorded, .hypothetical]

theorem qE_reply : Setting.relational.askWith dflt qE = .answered .noAdmissible .listed := by decide
theorem qE_scope : (Setting.askScoped relationalCatalogue dflt qE tE).scope =
    .restsOnAdded (.determined .yes) := by decide
theorem qE_unadded : keptSet (C := relationalCatalogue) qE (unaddedSet tE) = {0} := by decide

theorem qE_bridge : ∀ T, IsSupport (relationalFamCat.base qE) (relationalFamCat.prem qE) qE.q.answer
    (relationalFamCat.fullField qE)ᶜ ↑(Finset.range (relationalCatalogue.size qE)) T → ¬ T ⊆ ({0} : Set ℕ) := by
  intro T hT hs
  refine restsOnAdded_not_suppIn relationalFamCat qE_reply qE_scope ⟨T, hT, ?_⟩
  rw [← coe_keptSet (C := relationalCatalogue), qE_unadded]
  simpa using hs

theorem qE_empty : qE.family.denote = ∅ := by
  have h : Setting.relational.Correct qE .noAdmissible := Setting.askWith_sound qE_reply
  exact (Question.verdict_noAdmissible_iff _ _).1 h.symm

/-! ### Warranted -/

def qW := ask3 [R 0, .or (R 0) (S 0)]
def tW : List Status := [.recorded, .hypothetical]

theorem qW_reply : Setting.relational.askWith dflt qW = .answered (.determined .yes) .listed := by decide
theorem qW_scope : (Setting.askScoped relationalCatalogue dflt qW tW).scope = .warranted := by decide

/-! ### Depends on untagged premises -/

def qU := ask3 [R 0, .tt]
def tU : List Status := [.unknown, .recorded]

theorem qU_reply : Setting.relational.askWith dflt qU = .answered (.determined .yes) .listed := by decide
theorem qU_scope : (Setting.askScoped relationalCatalogue dflt qU tU).scope =
    .dependsOnUnclassified (.underdetermined ⟨true, true, false⟩) := by decide

/-! ### No premises -/

theorem _root_.Cascade.Answer.RelationalScope.SupportBridge.onlyWarranted_underdetermined :
    Setting.askScoped relationalCatalogue dflt (ask3 []) [] =
      ⟨.answered (.underdetermined ⟨true, true, false⟩) .listed, .onlyWarranted, []⟩ := by decide

end Cascade.Answer.RelationalScope.SupportBridge.Examples.ReplyScopeSituations
