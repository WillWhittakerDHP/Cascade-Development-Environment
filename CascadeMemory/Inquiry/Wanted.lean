/-!
# Open statements

A constant of type `Cascade.Wanted` marks a statement the corpus wants settled.  A theorem whose type is its
`statement` settles it, and one whose type is the negation refutes it.  A result that needs it takes
`(h : S.statement)` as a hypothesis, and stands whichever way `S` is settled.
-/

namespace Cascade

/-- A statement the corpus wants settled. -/
structure Wanted where
  statement : Prop

end Cascade
