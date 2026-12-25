import CascadeMemory.Language.GapCodes.PairCode

/-!
# One Boolean test does not separate the three answers

For the answers *yes*, *no* and *inapplicable* and the negation that exchanges the first two and fixes the third, the
collapse of *no* and *inapplicable* to `false` does not commute with negation, whatever Boolean operation stands for
negation (`GapCodes.collapse_not_commute_neg`): *no* and *inapplicable* both collapse to `false`, while their
negations collapse to `true` and `false`.  The two tests "yes now" and "yes after negation" together separate the
answers (`GapCodes.code_injective`); no single Boolean test does (`no_single_bool_test`).
-/

set_option autoImplicit false

namespace Cascade.Language.Polarity.NeutralNegation

theorem no_single_bool_test : ¬ ∃ t : Ans → Bool, Function.Injective t := by
  rintro ⟨t, ht⟩
  have a := @ht .yes .no
  have b := @ht .yes .inapplicable
  have c := @ht .no .inapplicable
  cases hy : t .yes <;> cases hn : t .no <;> cases hg : t .inapplicable <;> simp_all

end Cascade.Language.Polarity.NeutralNegation
