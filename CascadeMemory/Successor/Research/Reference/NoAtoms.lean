import Cascade.Reference

/-!
# The atom supplier with no atoms

`Cascade.Reference.Atoms` imposes no law on its four families, so the supplier in which every family
is empty is a supplier of every setting.  Worked examples in several lines of research use it as the
alternative in which nothing is placed (beside a supplier that places one bearer).  It is declared
once, here; its natural home is beside `Atoms` in the adopted `Cascade/Reference.lean`.
-/

namespace CascadeResearch.Reference

/-- No organization at all: every atom family is empty. -/
def noAtoms : Cascade.Reference.Atoms :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩

end CascadeResearch.Reference
