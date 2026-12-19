import Cascade.Answer.SuppliedScope

/-!
# B1-A06 (formalizer-1) — a supplied answer whose scope is `notAnalysed`

Target B: a concrete `SuppliedAsk`, tags and policy where `Setting.supplied.askWith` answers but
`Setting.askScoped suppliedCatalogue` reports `notAnalysed`.

**Mechanism: the state budget.**  Two descriptions, each with candidates bearer 0 or bearer 1; one
constraint `refIs d0 0` pins the first; the question "do d0 and d1 corefer?" over one fixed supplier.
With the constraint the largest frontier of the unbudgeted search is 3 states; without it, 6.  Under the
policy `⟨3, 16⟩` the question is answered, while the comparison run with the constraint removed (tagged
hypothetical, so the warranted-only question has no constraint) exceeds the budget and is refused; the
same refusal makes the single ablation `notRun`.

**Evidence grade.**  The witness is *computed* (`#guard`, compiled evaluation), not proved:
kernel and elaborator reduction of the evaluator gets stuck (at `Cascade.Supplied.compile` /
`allVars2`), so `decide`, `decide +kernel` and `rfl` do not close it.

**The open-entry allowance cannot produce `notAnalysed`** (proved): `relevantKeys` contains the keys of
the constraints, so keeping a subset of the premises never increases the relevant open entries
(`openCount_keep_le`).  The only refusal a kept question can meet that the full one escaped is therefore
the state budget.
-/

namespace B1A06F1.Supplied
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer

/-! ## Proved: keeping premises never increases the relevant open entries -/

theorem relevantOpen_keep_le (V : AtomInterval) (I : InputA) (q : Question) (K : ℕ → Bool) :
    (V.relevantOpen (keepInputPremises I K) q).length ≤ (V.relevantOpen I q).length := by
  unfold AtomInterval.relevantOpen
  apply List.Nodup.length_le_of_subset (List.nodup_dedup _)
  intro e he
  rw [List.mem_dedup, List.mem_filter] at he ⊢
  refine ⟨he.1, ?_⟩
  have h2 := he.2
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h2 ⊢
  refine ⟨?_, h2.2⟩
  have h1 := h2.1
  unfold relevantKeys at h1 ⊢
  simp only [keepInputPremises, List.mem_append, List.mem_flatMap] at h1 ⊢
  rcases h1 with ((h | h) | ⟨c, hc, hk⟩) | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr ⟨c, keepFrom_sublist 0 _ hc, hk⟩)
  · exact Or.inr h

/-- **Keeping premises never increases the relevant open entries** of a supplied question. -/
theorem openCount_keep_le (a : SuppliedAsk) (K : ℕ → Bool) :
    (suppliedCatalogue.keep a K).openCount ≤ a.openCount := by
  rcases a with ⟨I, F, q⟩
  cases F with
  | interval V => exact relevantOpen_keep_le V I q K
  | _ => exact Nat.le_refl _

/-! ## Computed: the witness -/

/-- Bearer 0 is in whole 0. -/
def T : AtomTable := ⟨1, [(.constituent 0, 0)]⟩

/-- Two descriptions, each bearer 0 or bearer 1; the constraint pins `d0` to bearer 0. -/
def I : InputA := ⟨2, [[some 0, some 1], [some 0, some 1]], [], [], [.refIs (.d 0) 0], []⟩

/-- "Do `d0` and `d1` corefer?" -/
def q : Question := ⟨.tt, .coref (.d 0) (.d 1)⟩

/-- The question over the fixed supplier `T`. -/
def a : SuppliedAsk := ⟨I, .fixed T, q⟩

/-- Three states per search, sixteen relevant open entries. -/
def p : SuppliedPolicy := ⟨3, 16⟩

/-- The one premise (the constraint) is a hypothesis. -/
def tags : List Status := [.hypothetical]

/-- The refusal of the comparison run. -/
def why : Refusal SuppliedRoute := .allDeclined [(.evaluator, .resource "frontier states" 3)]

theorem validate_a : validateSupplied a = none := by decide

-- largest frontiers of the unbudgeted searches: 3 with the constraint, 6 without
#guard (runPolar I T.decider q none).2.maxStates == 3
#guard (runPolar (keepInputPremises I (warrantedSet tags)) T.decider q none).2.maxStates == 6
-- answered under the policy
#guard Setting.supplied.askWith p a == .answered (.underdetermined ⟨true, true, false⟩) .evaluator
-- the comparison run is refused at the state budget
#guard Setting.supplied.askWith p (suppliedCatalogue.keep a (warrantedSet tags)) == .refused why
-- the scope report: answered, notAnalysed, the single ablation notRun
#guard Setting.askScoped suppliedCatalogue p a tags ==
  ⟨.answered (.underdetermined ⟨true, true, false⟩) .evaluator, .notAnalysed why, [(0, .notRun why)]⟩
-- boundary: at 2 states the question itself is refused (scope noAnswer); at 6 it is analysed
#guard (Setting.askScoped suppliedCatalogue (⟨2, 16⟩ : SuppliedPolicy) a tags).scope == .noAnswer
#guard (Setting.askScoped suppliedCatalogue (⟨6, 16⟩ : SuppliedPolicy) a tags).scope ==
  .restsOnAdded (.underdetermined ⟨true, true, false⟩) ||
  (match (Setting.askScoped suppliedCatalogue (⟨6, 16⟩ : SuppliedPolicy) a tags).scope with
   | .notAnalysed _ => false | .noAnswer => false | _ => true)

end B1A06F1.Supplied
