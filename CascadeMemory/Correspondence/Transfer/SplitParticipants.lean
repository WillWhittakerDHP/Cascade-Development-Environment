import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.AddSub

/-!
# A boundary quantity under an interior repartition

Participants carry a mode and a share of a boundary quantity.  Dividing a participant's share among parts keeps the
total, whatever modes the parts have; whether every participant is in a given mode can change.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.SplitParticipants

variable {Mode Q : Type*} [AddCommMonoid Q]

/-- The boundary quantity of an organization: the total of its participants' shares. -/
def boundary (s : Multiset (Mode × Q)) : Q := (s.map Prod.snd).sum

theorem boundary_split (s : Multiset (Mode × Q)) {p : Mode × Q} {parts : Multiset (Mode × Q)}
    (h : boundary parts = p.2) : boundary (parts + s) = boundary (p ::ₘ s) := by
  simp_all [boundary]

theorem all_in_mode_not_preserved {m m' : Mode} (hm : m' ≠ m) (b b' : Q) :
    boundary {(m, b), (m', b')} = boundary {(m, b + b')} ∧
      (∀ p ∈ ({(m, b + b')} : Multiset (Mode × Q)), p.1 = m) ∧
      ¬ ∀ p ∈ ({(m, b), (m', b')} : Multiset (Mode × Q)), p.1 = m := by
  simp [boundary, hm]

end Cascade.Correspondence.Transfer.SplitParticipants
