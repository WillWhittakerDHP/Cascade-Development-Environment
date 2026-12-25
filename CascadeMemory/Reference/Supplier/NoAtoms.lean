import Cascade.Reference

/-!
# The atom supplier with no atoms

`Cascade.Reference.Atoms` imposes no law on its four families, so the supplier in which every family is empty is a
supplier of every setting: the alternative in which nothing is placed.
-/

namespace Cascade.Reference.Supplier

/-- No organization at all: every atom family is empty. -/
def noAtoms : Cascade.Reference.Atoms :=
  ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => False⟩

end Cascade.Reference.Supplier
