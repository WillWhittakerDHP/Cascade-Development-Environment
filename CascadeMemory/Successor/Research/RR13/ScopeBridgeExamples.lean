import Research.RR13.ScopeBridge

/-!
# RR-13 Target B: hand-built cases for the scope bridge

The three listed situations of `tests/ReplyScope.lean` (restated): `Ta` has `R(0)`, `Tb` has `S(0)`, `Tc`
has neither; the question is "`R(0)`?".  The reports are computed by `decide` on the actual
`Setting.askScoped relationalCatalogue`; the support statements follow from `RR13.ScopeBridge`.

* **emptied by added supply** (adverse: the reply is *no admissible situation*, outside the nonempty
  hypothesis of `Corpus.Withdrawal.Recovers.rr13_determined_sub_iff_support`): recorded `R(0)`, hypothetical `¬R(0)`;
* **alternative supports**: two hypothetical copies of `¬S(0)` with recorded `R(0) ∨ S(0)`;
* **warranted**: recorded `R(0)` with an idle hypothesis;
* **untagged**: untagged `R(0)`, recorded `⊤`.
-/

namespace RR13.ScopeBridge.Examples
open Cascade Cascade.Answer Cascade.Language RR13.ScopeBridge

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
theorem qE_unadded : kept qE (unaddedSet tE) = {0} := by decide

/-- No support of the exclusion of every answer lies inside `{0}`. -/
theorem qE_bridge : ∀ T, Supp qE T → ¬ T ⊆ ({0} : Set ℕ) := by
  have h := restsOnAdded_no_support qE_reply qE_scope
  rw [qE_unadded] at h
  simpa using h

/-- The reply's family is empty, so the determined-answer form needs its nonempty hypothesis here. -/
theorem qE_empty : qE.family.denote = ∅ := by
  have h : Setting.relational.Correct qE .noAdmissible := Setting.askWith_sound qE_reply
  exact (Question.verdict_noAdmissible_iff _ _).1 h.symm

/-! ### Alternative supports -/

def qA := ask3 [.not (S 0), .not (S 0), .or (R 0) (S 0)]
def tA : List Status := [.hypothetical, .hypothetical, .recorded]

theorem qA_reply : Setting.relational.askWith dflt qA = .answered (.determined .yes) .listed := by decide
theorem qA_scope : (Setting.askScoped relationalCatalogue dflt qA tA).scope =
    .restsOnAdded (.underdetermined ⟨true, true, false⟩) := by decide
theorem qA_unadded : kept qA (unaddedSet tA) = {2} := by decide

theorem qA_bridge : ∀ T, Supp qA T → ¬ T ⊆ ({2} : Set ℕ) := by
  have h := restsOnAdded_no_support qA_reply qA_scope
  rw [qA_unadded] at h
  simpa using h

/-! ### Warranted -/

def qW := ask3 [R 0, .or (R 0) (S 0)]
def tW : List Status := [.recorded, .hypothetical]

theorem qW_reply : Setting.relational.askWith dflt qW = .answered (.determined .yes) .listed := by decide
theorem qW_scope : (Setting.askScoped relationalCatalogue dflt qW tW).scope = .warranted := by decide
theorem qW_warranted : kept qW (warrantedSet tW) = {0} := by decide

theorem qW_bridge : ∃ T, Supp qW T ∧ T ⊆ ({0} : Set ℕ) := by
  have h := warranted_support qW_reply qW_scope
  rw [qW_warranted] at h
  simpa using h

/-! ### Depends on untagged premises -/

def qU := ask3 [R 0, .tt]
def tU : List Status := [.unknown, .recorded]

theorem qU_reply : Setting.relational.askWith dflt qU = .answered (.determined .yes) .listed := by decide
theorem qU_scope : (Setting.askScoped relationalCatalogue dflt qU tU).scope =
    .dependsOnUnclassified (.underdetermined ⟨true, true, false⟩) := by decide

/-- Every support inside the unadded premises contains the untagged premise `0`. -/
theorem qU_bridge : ∀ T, Supp qU T → T ⊆ ↑(kept qU (unaddedSet tU)) → 0 ∈ T := by
  intro T hT hTU
  obtain ⟨i, hi, hu⟩ := (dependsOnUnclassified_support qU_reply qU_scope).2.2 T hT hTU
  have hi' : i ∈ kept qU (unaddedSet tU) := hTU hi
  have hk : kept qU (unaddedSet tU) = {0, 1} := by decide
  rw [hk] at hi'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
  rcases hi' with rfl | rfl
  · exact hi
  · exact absurd hu (by decide)

end RR13.ScopeBridge.Examples
