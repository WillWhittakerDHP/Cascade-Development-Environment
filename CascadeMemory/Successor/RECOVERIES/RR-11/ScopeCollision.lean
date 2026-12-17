import Cascade.AskScoped
import Research.B012.ScopeCollisionR8

open B012.ScopeCollisionR8 (allAdded one same_scope_report two yesOn)


/-! A fixed N scope report can identify a group dependence and all single
deletions while losing the whole family of minimal explanations. The two
listed relational inputs below have the same background, question and three
hypothetical positions. Their complete public reports agree. -/

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

namespace VersionNRecovery.ScopeCollision
open Cascade Cascade.Answer Cascade.Language

def arity : Nat → List Nat := fun _ => [0]


/-- All 2^3 subsets, in bit-mask order, not a sample of removals. -/
theorem different_support_profiles :
    (List.range 8).map (yesOn one) = [false,true,true,true,true,true,true,true] ∧
    (List.range 8).map (yesOn two) = [false,false,false,true,false,true,true,true] := by
  decide

/-- The fixed report does not determine even whether the first singleton suffices. -/
theorem no_singleton_decoder :
    ¬ ∃ decode : ScopeReport RelationalRoute Verdict → Bool,
        ∀ a : RelationalAsk, decode (askRelationalScoped a allAdded) = yesOn a 1 := by
  rintro ⟨d, h⟩
  have eq := (h one).symm.trans ((congrArg d same_scope_report).trans (h two))
  have ne : yesOn one 1 ≠ yesOn two 1 := by decide
  exact ne eq

/-- Deliberately varying the warranted set distinguishes these two catalogues. -/
theorem retagging_separates :
    (askRelationalScoped one [.recorded, .hypothetical, .hypothetical]).scope ≠
    (askRelationalScoped two [.recorded, .hypothetical, .hypothetical]).scope := by decide

end VersionNRecovery.ScopeCollision
