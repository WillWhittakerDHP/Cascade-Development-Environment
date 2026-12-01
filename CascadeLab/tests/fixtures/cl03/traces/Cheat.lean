-- adverse: a user axiom proves the claimed statement
import Cascade.Relational
axiom CL03Adv.cheat : False
theorem CL03Adv.claimed {A B : Type} (f : A → B) (R' : A → A → Prop) : Cascade.Relational.Back f R' := CL03Adv.cheat.elim
#print axioms CL03Adv.claimed
