import Cascade.Alternatives
import Organization.Atoms
import Cascade.Reference.Evaluator
import Cascade.Reference.Varying

/-!
# Organization.Supplier — an interpreted organization as a certified supplier

The executable organization queries of `Cascade.Org` (`constSet`, `memAtom`, `compMember`,
`reachSet`, through `Org.blob?`) form a decider of the four structural relations
(`Cascade.Org.decider`), with the organization's blobs as declared wholes.  On every acyclic
organization it decides the organization's supplier `Cascade.Org.atoms`
(`Cascade.Org.decider_decides`), by the correctness lemmas of `Cascade.Org`.

**The higraph evaluator is the supplier-generic evaluator at this decider.**

* The grounding of `Cascade.Ground` is the generic grounding: `compile I = Supplied.compile I.toA
  I.org.decider` as functions (`compile_eq`), whatever the organization.
* Every later stage — ground constraints, the chain form, orderings, the search and its
  classification — is equal as well, so the solving stage of `Cascade.Reference.run` is the generic
  one, with the same statistics and the same budgets (`runPolar_eq`, `runPolarW_eq`).
* Validation agrees: the scope check of a question is the generic one at the organization's blob
  count (`checkQ_eq`), and well-formedness is well-formedness of the organization together with
  the generic check (`checkWF_eq`).  So on every input accepted by `Cascade.Input.checkWF` and
  question accepted by `checkQ`, the two evaluators return the same outcome under every budget
  (`run_eq`).

The end-to-end theorem of the higraph evaluator then also follows from the generic one
(`run_eq_semanticAnswer_generic`).

**Incidence tables of organizations.**  Tabulated at a question's relevant keys and at the candidate
bearers, an organization's supplier is an atom table that gives every question the organization's
verdict (`semanticAnswer_tabulate`), and the table evaluator returns the higraph evaluator's outcome
(`runTable_tabulate`).  **Listed alternative organizations** (`Cascade.Alternatives`) are the listed
family of their suppliers (`alternatives_eq_over`).
-/

namespace Cascade
open Reference

/-- **The decider of an interpreted organization.** -/
def Org.decider (O : Org) : Decider where
  wholes := O.n
  test
    | .constituent X, b => match O.blob? X with
      | some x => (O.constSet x).contains b
      | none => false
    | .member X, b => match O.blob? X with
      | some x => O.memAtom x b
      | none => false
    | .inComponent X c, b => match O.blob? X with
      | some x => O.compMember x c b
      | none => false
    | .reaches Y ℓ, b => match O.blob? Y with
      | some y => (O.reachSet y ℓ).contains b
      | none => false

/-- **On an acyclic organization its decider decides its supplier.** -/
theorem Org.decider_decides (O : Org) (hc : O.H.acyclicCheck = true) : O.decider.Decides O.atoms := by
  intro k b
  cases k with
  | constituent X =>
    show (match O.blob? X with | some x => (O.constSet x).contains b | none => false) = true ↔
      ∃ h : X < O.n, FinHigraph.ConstituentOf O.H O.μ ⟨X, h⟩ b
    by_cases hX : X < O.n
    · simp only [Org.blob?, dite_eq_left hX, List.contains_iff_mem, Org.mem_constSet _ hc]
      exact ⟨fun h => ⟨hX, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [Org.blob?, dite_eq_right hX, Bool.false_eq_true, false_iff, not_exists]
      exact fun h => absurd h hX
  | member X =>
    show (match O.blob? X with | some x => O.memAtom x b | none => false) = true ↔
      ∃ h : X < O.n, FinHigraph.OrdMeans O.H O.μ ⟨X, h⟩ (.atom b)
    by_cases hX : X < O.n
    · simp only [Org.blob?, dite_eq_left hX, Org.memAtom_iff _ hc]
      exact ⟨fun h => ⟨hX, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [Org.blob?, dite_eq_right hX, Bool.false_eq_true, false_iff, not_exists]
      exact fun h => absurd h hX
  | inComponent X c =>
    show (match O.blob? X with | some x => O.compMember x c b | none => false) = true ↔
      ∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧
        ∃ y ∈ O.H.component ⟨X, h⟩ c, FinHigraph.ConstituentOf O.H O.μ y b
    by_cases hX : X < O.n
    · simp only [Org.blob?, dite_eq_left hX, Org.compMember_iff _ hc]
      exact ⟨fun h => ⟨hX, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [Org.blob?, dite_eq_right hX, Bool.false_eq_true, false_iff, not_exists]
      exact fun h => absurd h hX
  | reaches Y ℓ =>
    show (match O.blob? Y with | some y => (O.reachSet y ℓ).contains b | none => false) = true ↔
      ∃ hY : Y < O.n, ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
        FinHigraph.SubStar O.H a y ∧ ∃ k ≤ ℓ, O.H.Walk k a ⟨Y, hY⟩
    by_cases hY : Y < O.n
    · simp only [Org.blob?, dite_eq_left hY, List.contains_iff_mem, Org.mem_reachSet _ hc]
      exact ⟨fun h => ⟨hY, h⟩, fun ⟨_, h⟩ => h⟩
    · simp only [Org.blob?, dite_eq_right hY, Bool.false_eq_true, false_iff, not_exists]
      exact fun h => absurd h hY

end Cascade

namespace Organization.Supplier
open Cascade Cascade.Reference G Frontier

/-- A bearer test whose predicate is everywhere false folds to `ff`. -/
theorem bearerTest_false (I : InputA) (d : Nat) :
    Supplied.bearerTest I d (fun _ => false) = .ff := by
  simp [Supplied.bearerTest, mkIn]

/-- **The higraph grounding is the generic grounding at the organization's decider.** -/
theorem compile_eq_apply (I : Input) : ∀ (L : List Law) (env : List Nat) (φ : Fml),
    compile I L env φ = Supplied.compile I.toA I.org.decider L env φ
  | L, env, .tt => by rw [compile, Supplied.compile]
  | L, env, .ff => by rw [compile, Supplied.compile]
  | L, env, .not p => by rw [compile, Supplied.compile, compile_eq_apply I L env p]
  | L, env, .and p q => by
    rw [compile, Supplied.compile, compile_eq_apply I L env p, compile_eq_apply I L env q]
  | L, env, .or p q => by
    rw [compile, Supplied.compile, compile_eq_apply I L env p, compile_eq_apply I L env q]
  | L, env, .denotes t => by rw [compile, Supplied.compile]; rfl
  | L, env, .exists_ b => by rw [compile, Supplied.compile]
  | L, env, .refIs t b => by rw [compile, Supplied.compile]; rfl
  | L, env, .coref t u => by rw [compile, Supplied.compile]; rfl
  | L, env, .attrIs a t v => by rw [compile, Supplied.compile]; rfl
  | L, env, .constituent X t => by
    rw [compile, Supplied.compile]
    cases h : I.org.blob? X with
    | none =>
      have : I.org.decider.test (.constituent X) = fun _ => false := by
        funext b; simp [Org.decider, h]
      rw [this, bearerTest_false]
    | some x =>
      have : I.org.decider.test (.constituent X) = fun b => (I.org.constSet x).contains b := by
        funext b; simp [Org.decider, h]
      rw [this]; rfl
  | L, env, .member X t => by
    rw [compile, Supplied.compile]
    cases h : I.org.blob? X with
    | none =>
      have : I.org.decider.test (.member X) = fun _ => false := by
        funext b; simp [Org.decider, h]
      rw [this, bearerTest_false]
    | some x =>
      have : I.org.decider.test (.member X) = fun b => I.org.memAtom x b := by
        funext b; simp [Org.decider, h]
      rw [this]; rfl
  | L, env, .inComponent X c t => by
    rw [compile, Supplied.compile]
    cases h : I.org.blob? X with
    | none =>
      have : I.org.decider.test (.inComponent X c) = fun _ => false := by
        funext b; simp [Org.decider, h]
      rw [this, bearerTest_false]
    | some x =>
      have : I.org.decider.test (.inComponent X c) = fun b => I.org.compMember x c b := by
        funext b; simp [Org.decider, h]
      rw [this]; rfl
  | L, env, .reaches t Y ℓ => by
    rw [compile, Supplied.compile]
    cases h : I.org.blob? Y with
    | none =>
      have : I.org.decider.test (.reaches Y ℓ) = fun _ => false := by
        funext b; simp [Org.decider, h]
      rw [this, bearerTest_false]
    | some y =>
      have : I.org.decider.test (.reaches Y ℓ) = fun b => (I.org.reachSet y ℓ).contains b := by
        funext b; simp [Org.decider, h]
      rw [this]; rfl
  | L, env, .law i args => by
    rw [compile, Supplied.compile]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      split
      · rename_i lw' hL'
        rw [hL] at hL'; cases hL'
        exact compile_eq_apply I (L.take i) _ lw.body
      · rename_i hL'; rw [hL] at hL'; cases hL'
    · rename_i hL
      split
      · rename_i lw' hL'; rw [hL] at hL'; cases hL'
      · rfl
  | L, env, .allQ κ p => by
    rw [compile, Supplied.compile]
    congr 1
    exact List.map_congr_left fun x _ => by
      rw [compile_eq_apply I L (x :: env) κ, compile_eq_apply I L (x :: env) p]
  | L, env, .someQ κ p => by
    rw [compile, Supplied.compile]
    congr 1
    exact List.map_congr_left fun x _ => by
      rw [compile_eq_apply I L (x :: env) κ, compile_eq_apply I L (x :: env) p]
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-- **The higraph grounding is the generic grounding at the organization's decider**, as
functions. -/
theorem compile_eq (I : Input) : compile I = Supplied.compile I.toA I.org.decider :=
  funext fun L => funext fun env => funext fun φ => compile_eq_apply I L env φ

section Stages
variable (I : Input)

theorem existList_eq : I.existList = Supplied.existList I.toA := rfl

theorem reportG_eq : I.reportG = Supplied.reportG I.toA := rfl

theorem gdom_eq : I.gdom = Supplied.gdom I.toA := rfl

theorem refVars_eq : I.refVars = Supplied.refVars I.toA := rfl

theorem constraintsG_eq : I.constraintsG = Supplied.constraintsG I.toA I.org.decider := by
  funext q; unfold Input.constraintsG Supplied.constraintsG; rw [compile_eq]; rfl

theorem bodyParts_eq : I.bodyParts = Supplied.bodyParts I.toA I.org.decider := by
  funext q; unfold Input.bodyParts Supplied.bodyParts; rw [compile_eq]; rfl

theorem chainParts_eq : I.chainParts = Supplied.chainParts I.toA I.org.decider := by
  funext q; unfold Input.chainParts Supplied.chainParts; rw [bodyParts_eq]; rfl

theorem restG_eq : I.restG = Supplied.restG I.toA I.org.decider := by
  unfold Input.restG Supplied.restG; rw [compile_eq]; rfl

theorem constraintsG2_eq : I.constraintsG2 = Supplied.constraintsG2 I.toA I.org.decider := by
  funext q; unfold Input.constraintsG2 Supplied.constraintsG2
  rw [chainParts_eq, constraintsG_eq, restG_eq, compile_eq]; rfl

theorem allVars2_eq : I.allVars2 = Supplied.allVars2 I.toA I.org.decider := by
  funext q; unfold Input.allVars2 Supplied.allVars2; rw [constraintsG2_eq, constraintsG_eq]; rfl

theorem problemWith2_eq : I.problemWith2 = Supplied.problemWith2 I.toA I.org.decider := by
  funext q vs; unfold Input.problemWith2 Supplied.problemWith2; rw [constraintsG2_eq]; rfl

theorem orderedVarsBy_eq (key : G → Nat) :
    orderedVarsBy key I = Supplied.orderedVarsBy I.toA I.org.decider key := by
  funext q; unfold orderedVarsBy Supplied.orderedVarsBy; rw [constraintsG2_eq]; rfl

theorem estWidth_eq : estWidth I = Supplied.estWidth I.toA I.org.decider := by
  funext q vs; unfold estWidth Supplied.estWidth; rw [problemWith2_eq]

theorem chooseOrder_eq : chooseOrder I = Supplied.chooseOrder I.toA I.org.decider := by
  funext q; unfold chooseOrder Supplied.chooseOrder; rw [orderedVarsBy_eq, orderedVarsBy_eq, estWidth_eq]

/-- **The solving stage of the higraph evaluator is the generic one at the organization's
decider**: same ordering, same ground problem, same search, same classification and statistics,
for every budget. -/
theorem runPolar_eq (q : Question) (budget : Option Nat) :
    Reference.runPolar I q budget = Supplied.runPolar I.toA I.org.decider q budget := by
  unfold Reference.runPolar Supplied.runPolar
  rw [chooseOrder_eq, problemWith2_eq, constraintsG2_eq, allVars2_eq]

/-- The same under a counted-work allowance. -/
theorem runPolarW_eq (q : Question) (budget work : Option Nat) :
    Reference.runPolarW I q budget work = Supplied.runPolarW I.toA I.org.decider q budget work := by
  unfold Reference.runPolarW Supplied.runPolarW
  rw [chooseOrder_eq, problemWith2_eq, constraintsG2_eq, allVars2_eq]

theorem tmOK_eq : I.tmOK = Supplied.tmOK I.toA := rfl

theorem fmlOK_eq (nL : Nat) : ∀ (dep : Nat) (φ : Fml),
    I.fmlOK nL dep φ = Supplied.fmlOK I.toA I.org.n nL dep φ
  | _, .tt => rfl
  | _, .ff => rfl
  | dep, .not p => by simp only [Input.fmlOK, Supplied.fmlOK, fmlOK_eq nL dep p]
  | dep, .and p q => by simp only [Input.fmlOK, Supplied.fmlOK, fmlOK_eq nL dep p, fmlOK_eq nL dep q]
  | dep, .or p q => by simp only [Input.fmlOK, Supplied.fmlOK, fmlOK_eq nL dep p, fmlOK_eq nL dep q]
  | _, .denotes _ => rfl
  | _, .exists_ _ => rfl
  | _, .refIs _ _ => rfl
  | _, .coref _ _ => rfl
  | _, .attrIs _ _ _ => rfl
  | _, .constituent _ _ => rfl
  | _, .member _ _ => rfl
  | _, .inComponent _ _ _ => rfl
  | _, .reaches _ _ _ => rfl
  | _, .law _ _ => rfl
  | dep, .allQ κ p => by
    simp only [Input.fmlOK, Supplied.fmlOK, fmlOK_eq nL (dep + 1) κ, fmlOK_eq nL (dep + 1) p]
  | dep, .someQ κ p => by
    simp only [Input.fmlOK, Supplied.fmlOK, fmlOK_eq nL (dep + 1) κ, fmlOK_eq nL (dep + 1) p]

theorem fmlOK_fun_eq (nL : Nat) : I.fmlOK nL = Supplied.fmlOK I.toA I.org.n nL :=
  funext fun dep => funext fun φ => fmlOK_eq I nL dep φ

/-- **The scope check of a question is the generic one** at the organization's blob count. -/
theorem checkQ_eq (q : Question) : I.checkQ q = Supplied.checkQ I.toA I.org.decider.wholes q := by
  simp only [Input.checkQ, Supplied.checkQ, fmlOK_eq]; rfl

/-- **Well-formedness is well-formedness of the organization and the generic check.** -/
theorem checkWF_eq : I.checkWF = (I.org.wellFormed && Supplied.checkWF I.toA I.org.decider.wholes) := by
  simp only [Input.checkWF, Supplied.checkWF, fmlOK_fun_eq, Bool.and_assoc]; rfl

/-- **The higraph evaluator and the generic evaluator at the organization's decider return the same
outcome**, under every budget, on every input it accepts and every question in scope. -/
theorem run_eq (q : Question) (budget : Option Nat) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) :
    Reference.run I (.polar q) budget = Supplied.run I.toA I.org.decider (.polar q) budget := by
  have hwf' : Supplied.checkWF I.toA I.org.decider.wholes = true := by
    rw [checkWF_eq, Bool.and_eq_true] at hwf; exact hwf.2
  have hq' : Supplied.checkQ I.toA I.org.decider.wholes q = true := by rw [← checkQ_eq]; exact hq
  simp only [Reference.run, Reference.runStats, hwf, hq, ite_true, Supplied.run, Supplied.runStats,
    hwf', hq', runPolar_eq]

/-- The end-to-end theorem of the higraph evaluator, rederived from the generic one: the
evaluator's verdict is the generic verdict at the organization's supplier, which is the semantic
verdict of the input. -/
theorem run_eq_semanticAnswer_generic (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : Reference.run I (.polar q) none = .verdict (semanticAnswer I q) := by
  have hwf' : Supplied.checkWF I.toA I.org.decider.wholes = true := by
    rw [checkWF_eq, Bool.and_eq_true] at hwf; exact hwf.2
  have hq' : Supplied.checkQ I.toA I.org.decider.wholes q = true := by rw [← checkQ_eq]; exact hq
  rw [run_eq I q none hwf hq, Organization.Atoms.semanticAnswer_eq]
  exact Supplied.run_eq_semanticAnswerA I.toA I.org.decider
    (Org.decider_decides I.org (checkWF_acyclic hwf)) q hwf' hq'

end Stages

/-! ## Tabulating an organization's supplier -/

/-- A true test of the organization's decider names one of its blobs. -/
theorem decider_test_whole (O : Org) {k : Key} {b : Nat} (h : O.decider.test k b = true) :
    k.whole < O.n := by
  cases k with
  | constituent X =>
    by_contra hX
    have : O.blob? X = none := by simp only [Key.whole] at hX; simp [Org.blob?, hX]
    simp [Org.decider, this] at h
  | member X =>
    by_contra hX
    have : O.blob? X = none := by simp only [Key.whole] at hX; simp [Org.blob?, hX]
    simp [Org.decider, this] at h
  | inComponent X c =>
    by_contra hX
    have : O.blob? X = none := by simp only [Key.whole] at hX; simp [Org.blob?, hX]
    simp [Org.decider, this] at h
  | reaches Y ℓ =>
    by_contra hY
    have : O.blob? Y = none := by simp only [Key.whole] at hY; simp [Org.blob?, hY]
    simp [Org.decider, this] at h

/-- **The atom table of an organization** at the given keys and bearers: an incidence table with
no higraph in it. -/
def tabulate (O : Org) (keys : List Key) (bearers : List Nat) : AtomTable :=
  ⟨O.n, keys.flatMap fun k => (bearers.filter (O.decider.test k)).map fun b => (k, b)⟩

theorem tabulate_inVocabulary (O : Org) (keys : List Key) (bearers : List Nat) :
    (tabulate O keys bearers).InVocabulary := by
  intro e he
  simp only [tabulate, List.mem_flatMap, List.mem_map, List.mem_filter] at he
  obtain ⟨k, -, b, ⟨-, hb⟩, rfl⟩ := he
  exact decider_test_whole O hb

/-- At the tabulated keys and bearers the table says what the organization says. -/
theorem tabulate_holds (O : Org) (hc : O.H.acyclicCheck = true) {keys : List Key}
    {bearers : List Nat} {k : Key} {b : Nat} (hk : k ∈ keys) (hb : b ∈ bearers) :
    (tabulate O keys bearers).toAtoms.holds k b ↔ O.atoms.holds k b := by
  rw [← Org.decider_decides O hc k b]
  simp only [tabulate, AtomTable.toAtoms, Atoms.holds_ofHolds, List.mem_flatMap, List.mem_map,
    List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨k', -, b', ⟨-, h⟩, rfl, rfl⟩; exact h
  · intro h; exact ⟨k, hk, b, ⟨hb, h⟩, rfl, rfl⟩

/-- **The tabulated supplier gives the organization's verdict**: tabulated at the question's
relevant keys and at the candidate bearers, an acyclic organization's supplier and its table give
every question the same verdict. -/
theorem semanticAnswer_tabulate (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true) :
    semanticAnswerA (tabulate I.org (relevantKeys I.toA q) I.toA.candBearers).toAtoms I.toA q =
      semanticAnswer I q := by
  rw [Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congr fun k hk b hb => tabulate_holds I.org hc hk hb

/-- **The evaluator over the incidence table of an organization returns the higraph evaluator's
outcome.** -/
theorem runTable_tabulate (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) :
    Supplied.runTable I.toA (tabulate I.org (relevantKeys I.toA q) I.toA.candBearers) (.polar q) none =
      Reference.run I (.polar q) none := by
  have hwf' : Supplied.checkWF I.toA I.org.n = true := by
    rw [checkWF_eq, Bool.and_eq_true] at hwf; exact hwf.2
  have hq' : Supplied.checkQ I.toA I.org.n q = true := by
    have := checkQ_eq I q; rw [hq] at this; exact this.symm
  rw [Supplied.runTable_eq_semanticAnswerA _ _ q (tabulate_inVocabulary _ _ _) hwf' hq',
    semanticAnswer_tabulate I q (checkWF_acyclic hwf), Reference.run_eq_semanticAnswer I q hwf hq]

/-! ## Listed alternative organizations -/

/-- **Listed alternative organizations are a listed family of suppliers**: the verdict over the
alternatives is the verdict over the family of their suppliers. -/
theorem alternatives_eq_over (I : Input) (Os : List Org) (q : Question) :
    Alternatives.semanticAnswerF I Os q = semanticAnswerOver {A | ∃ O ∈ Os, A = O.atoms} I.toA q := by
  unfold Alternatives.semanticAnswerF semanticAnswerOver
  apply ofPoss_eq_of_has
  intro a
  rw [Alternatives.possSemF_has, possSemOver_has]
  simp only [Alternatives.PossibleF, PossibleAnsOver, PossibleAns]
  constructor
  · rintro ⟨O, hO, W, hW, h⟩
    exact ⟨O.atoms, ⟨O, hO, rfl⟩, W, (Organization.Atoms.admissible_iff _ W).1 hW,
      (Organization.Atoms.answerOf_eq _ q W).symm.trans h⟩
  · rintro ⟨_, ⟨O, hO, rfl⟩, W, hW, h⟩
    exact ⟨O, hO, W, (Organization.Atoms.admissible_iff (Alternatives.withOrg I O) W).2 hW,
      (Organization.Atoms.answerOf_eq _ q W).trans h⟩

end Organization.Supplier
