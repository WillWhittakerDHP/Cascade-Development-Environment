/-!
# The statement check of the maintained subjects

One checking device, shared by every subject's recovery module.  It is not mathematics and belongs to no
subject: a recovery module imports this file and writes
`example : SameStatement (@new) (@Inherited.name) := trivial` beside a theorem that proves an inherited
statement again; Lean then checks that the two statements are the same type.
-/

namespace Corpus

/-- Holds when its two arguments have the same type; elaboration fails otherwise. -/
def SameStatement {α : Sort _} (_ _ : α) : Prop := True

end Corpus
