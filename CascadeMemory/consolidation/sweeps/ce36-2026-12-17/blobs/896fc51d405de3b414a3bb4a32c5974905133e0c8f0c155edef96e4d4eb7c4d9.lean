import Cascade.Observation
import Mathlib.Tactic
import Mathlib.Order.UpperLower.Closure
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Minimal
#check @Cascade.Observation.resolves_iff_factor
#check @exists_minimal_le_of_wellFoundedLT
#check @Fintype.card_subtype_compl
#check @Set.Nat.card_coe_set_eq
example : WellFoundedLT (Finset (Fin 3)) := inferInstance
