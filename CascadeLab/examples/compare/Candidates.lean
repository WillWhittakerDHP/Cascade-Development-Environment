import Cascade.Reference.Varying
import Cascade.Reference.Consequences
import Inquiry.Which
import Cascade.DescriptionCount

/-!
Candidates for `cascadelab dir compare` (Mode A, decision sheet B4), used by its tests and examples. Each is compiled
alongside the original it would replace; nothing is substituted. `lawsBelow_eq_sorry` is an adverse control and uses
`sorry` on purpose: this file is an example, never library mathematics.
-/

namespace CascadeLabCompareExample
open Cascade

/-- For `Cascade.Alternatives.has_join`: the same statement, proved by the `Poss` copy (a new reference). -/
theorem has_join_alt (p q : Poss) (a : Ans) : (Poss.join p q).has a = (p.has a || q.has a) :=
  Cascade.Poss.has_join p q a

/-- For `Inquiry.lawsBelow`: the `Reference` copy (a definition: never interchangeable on its type alone). -/
def lawsBelowAlt := @Cascade.Reference.callsBelow

/-- The two are equal as functions (the `--equiv` case). -/
theorem lawsBelow_eq_alt : Inquiry.lawsBelow = lawsBelowAlt := by
  funext n φ
  induction φ <;> simp_all [Inquiry.lawsBelow, Cascade.Reference.callsBelow, lawsBelowAlt]

/-- For `Cascade.Alternatives.has_join` again: the same statement through classical choice (an added axiom, and a
statement-level `defeq`-free proof). -/
theorem has_join_classical (p q : Poss) (a : Ans) : (Poss.join p q).has a = (p.has a || q.has a) := by
  have := Classical.em True
  cases a <;> rfl

/-- For `Cascade.DescriptionCount.intervalCounts_exact`, an agreement theorem of Cascade's route-independence audit: a
proof that also mentions the other description-count agreement theorem (the adverse case: independence would break). -/
theorem intervalCounts_exact_via_family : type_of% @Cascade.DescriptionCount.intervalCounts_exact :=
  (And.intro @Cascade.DescriptionCount.intervalCounts_exact @Cascade.DescriptionCount.familyCounts_exact).1

/-- A helper of the candidate file that mentions the other agreement theorem (the candidate below hides the dependency
behind it: the comparison must look through the file's own declarations). -/
theorem familyHelper : type_of% @Cascade.DescriptionCount.familyCounts_exact :=
  @Cascade.DescriptionCount.familyCounts_exact

/-- For `Cascade.DescriptionCount.intervalCounts_exact`, through the helper (adverse: independence would break). -/
theorem intervalCounts_exact_via_helper : type_of% @Cascade.DescriptionCount.intervalCounts_exact :=
  (And.intro @Cascade.DescriptionCount.intervalCounts_exact @familyHelper).1

/-- A claimed equality that is not proved (adverse: `--equiv` must not count it, whatever its type). -/
theorem lawsBelow_eq_sorry : Inquiry.lawsBelow = lawsBelowAlt := sorry

end CascadeLabCompareExample
