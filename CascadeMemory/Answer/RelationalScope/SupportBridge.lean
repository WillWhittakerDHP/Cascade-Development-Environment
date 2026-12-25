import CascadeMemory.Answer.Scope.Converse.Instances

/-!
# Supports of the exclusion of the other answers

The scope label of a relational report says where the supports of the reply's own exclusion lie, that of the answers
outside its field (`Cascade.Answer.Scope.Converse.label_iff` at `relationalFamCat`).  For a determined reply `x` this is
the exclusion of every answer other than `x`; for other replies the two differ.

* When a reply rests on added supply and the unadded premises alone determine `x`, a support of the exclusion of every
  answer other than `x` lies inside the unadded premises (`restsOnAdded_determined_support`), although no support of the
  reply's own exclusion does (`Cascade.Answer.Scope.Converse.restsOnAdded_not_suppIn`).  A recorded sentence with its
  hypothetical negation is an instance, where the reply is that no situation is admissible
  (`Examples.ReplyScopeSituations.qE_scope`, `qE_bridge`).
* An underdetermined reply leaves at least two answers, so for no answer `x` has the exclusion of every other answer a
  support (`underdetermined_no_support`).  The scope label can still be `onlyWarranted`
  (`onlyWarranted_underdetermined`, in `Examples/ReplyScopeSituations.lean`).
-/

set_option autoImplicit false

namespace Cascade.Answer.RelationalScope.SupportBridge
open Cascade Cascade.Answer Cascade.Language Cascade.Support Cascade.Answer.Scope.Converse

theorem restsOnAdded_determined_support {a : RelationalAsk} {p : RelationalPolicy} {tags : List Status}
    {v : Verdict} {r : RelationalRoute} {x : Cascade.Ans} (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .restsOnAdded (.determined x)) :
    ∃ T, IsSupport (relationalFamCat.base a) (relationalFamCat.prem a) a.q.answer {b | b ≠ x}
      ↑(Finset.range (relationalCatalogue.size a)) T ∧
      T ⊆ {i | i < relationalCatalogue.size a ∧ unaddedSet tags i = true} := by
  refine (excludes_iff_support_in relationalFamCat a (unaddedSet tags) {b | b ≠ x}).2 ?_
  rw [relational_keptField, (Question.verdict_determined_iff _ _ _).1
    ((keepPremises_correct_iff a _ _).1 (Setting.scope_restsOnAdded h hs).2.2).symm]
  exact Set.disjoint_left.2 fun _ hb hn => hn hb

theorem underdetermined_no_support {a : RelationalAsk} {p : RelationalPolicy} {P : Poss} {r : RelationalRoute}
    (h : Setting.relational.askWith p a = .answered (.underdetermined P) r) (x : Cascade.Ans) (T : Set ℕ) :
    ¬ IsSupport (relationalFamCat.base a) (relationalFamCat.prem a) a.q.answer {b | b ≠ x}
      ↑(Finset.range (relationalCatalogue.size a)) T := by
  intro hT
  have hf : a.q.field a.family.denote ⊆ {x} :=
    relational_fullField a ▸ (support_ne_iff relationalFamCat a x).1 ⟨T, hT⟩
  have hv : .underdetermined P = a.q.verdict a.family.denote := Setting.askWith_sound h
  rcases Set.subset_singleton_iff_eq.1 hf with h0 | h1
  · rw [(Question.verdict_noAdmissible_iff _ _).2 (Set.image_eq_empty.1 h0)] at hv; cases hv
  · rw [(Question.verdict_determined_iff _ _ _).2 h1] at hv; cases hv

end Cascade.Answer.RelationalScope.SupportBridge
