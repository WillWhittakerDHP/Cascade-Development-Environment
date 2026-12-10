import Mathlib

/-!
# The atomic gap-to-false collapse and gap-preserving negation

Cards rpxv5m64 (retired) and mymygj47 §2 (B3-A07).  Atomic answers are yes, no or inapplicable;
neutral negation exchanges yes and no and fixes inapplicable; the collapse sends yes to `true` and
no and inapplicable to `false`.

* `collapse_neg_gap`, `bnot_collapse_gap`: on the gap, collapse after neutral negation is `false`,
  Boolean negation after collapse is `true`.
* `no_commuting_bool_op`: no `g : Bool → Bool` satisfies `collapse ∘ neg = g ∘ collapse`.
* `two_tests_injective`: the pair (collapse, collapse after negation) is injective on the three
  answers; `no_single_bool_test`: no single Boolean test is injective on them.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.NeutralNegation

inductive Ans
  | yes
  | no
  | gap
  deriving DecidableEq

open Ans

/-- Neutral negation: exchanges yes and no, fixes inapplicable. -/
def neg : Ans → Ans
  | yes => no
  | no => yes
  | gap => gap

/-- The collapse to a Boolean "is the answer yes?". -/
def collapse : Ans → Bool
  | yes => true
  | no => false
  | gap => false

theorem collapse_neg_gap : collapse (neg gap) = false := rfl

theorem bnot_collapse_gap : (!collapse gap) = true := rfl

/-- **The square does not commute for any Boolean operation.** -/
theorem no_commuting_bool_op : ¬ ∃ g : Bool → Bool, ∀ a, collapse (neg a) = g (collapse a) := by
  rintro ⟨g, hg⟩
  have h1 := hg no
  have h2 := hg gap
  simp only [neg, collapse] at h1 h2
  rw [← h1] at h2
  exact Bool.noConfusion h2

/-- The two tests (yes now, yes after negation) separate the three answers. -/
theorem two_tests_injective : Function.Injective (fun a => (collapse a, collapse (neg a))) := by
  intro a b h
  cases a <;> cases b <;> simp_all [collapse, neg]

/-- **One Boolean test cannot separate three answers.** -/
theorem no_single_bool_test : ¬ ∃ t : Ans → Bool, Function.Injective t := by
  rintro ⟨t, ht⟩
  have a := @ht yes no
  have b := @ht yes gap
  have c := @ht no gap
  cases hy : t yes <;> cases hn : t no <;> cases hg : t gap <;> simp_all

end RR18.NeutralNegation
