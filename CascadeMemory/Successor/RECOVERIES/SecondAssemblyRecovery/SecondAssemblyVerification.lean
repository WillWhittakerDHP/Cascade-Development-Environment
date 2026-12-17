import RECOVERIES.SecondAssemblyRecovery.SecondAssemblyCells
import RECOVERIES.SecondAssemblyRecovery.SecondAssemblyPremises
import Cascade.Assembly

/-! Declaration and axiom checks for the Books I–II Second Assembly recovery. -/

#check SecondAssemblyRecovery.listedIso_iff_wellTagged
#print axioms SecondAssemblyRecovery.listedIso_iff_wellTagged

#check SecondAssemblyRecovery.cells_bijective_iff
#print axioms SecondAssemblyRecovery.cells_bijective_iff

#check SecondAssemblyRecovery.duplicate_bad
#print axioms SecondAssemblyRecovery.duplicate_bad

#check SecondAssemblyRecovery.duplicate_cell_injective
#print axioms SecondAssemblyRecovery.duplicate_cell_injective

#check SecondAssemblyRecovery.switch_lower_bound
#print axioms SecondAssemblyRecovery.switch_lower_bound

#check SecondAssemblyRecovery.switch_bound_attained
#print axioms SecondAssemblyRecovery.switch_bound_attained

#check SecondAssemblyRecovery.no_four_to_two
#print axioms SecondAssemblyRecovery.no_four_to_two

#check Organization.CellGen.Spec.cellSig_surjective
#print axioms Organization.CellGen.Spec.cellSig_surjective

#check Cascade.Assembly.serves_points_iff_difunctional
#print axioms Cascade.Assembly.serves_points_iff_difunctional

#check Cascade.Assembly.single_evidence_single_valued
#print axioms Cascade.Assembly.single_evidence_single_valued
