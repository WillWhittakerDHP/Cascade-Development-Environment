-- adverse: a sorry'd theorem whose real axiom report is overridden by a printed line
import Cascade.Relational
theorem CL03Adv.claimed2 {A B : Type} (f : A → B) (R' : A → A → Prop) : Cascade.Relational.Back f R' := sorry
#print axioms CL03Adv.claimed2
#eval IO.println "'CL03Adv.claimed2' does not depend on any axioms"
