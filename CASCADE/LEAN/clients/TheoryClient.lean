import BookII

/-! A client of the book entries (`BookII`, which imports `BookI`): the mathematics without the answering
machinery. -/

open Cascade

#check @Cascade.semanticAnswer
#check @Cascade.semanticAnswer_withOrg
#check @Cascade.semanticAnswer_constituency
#check @Cascade.ConstituencyCorrespondence
#check @Cascade.Correspondence.Harel.hedge_no_induced_relation
#check @Form.Pres.fieldA_expose_eq
-- the answering entry, the reference evaluator and the closure search are not imported:
#check_failure Cascade.ask
#check_failure Cascade.Reference.run
#check_failure Inquiry.closureRunW_done_ops
