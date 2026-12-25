/-! SYNTHETIC conflicting assembly (CL-03 fixture): declares N's name `Cascade.Sufficiency.SuffOn` with a different
type, as a later draft might by accident.  The directory must report the conflict, never merge. -/
namespace Cascade.Sufficiency
def SuffOn : Nat := 0
end Cascade.Sufficiency
