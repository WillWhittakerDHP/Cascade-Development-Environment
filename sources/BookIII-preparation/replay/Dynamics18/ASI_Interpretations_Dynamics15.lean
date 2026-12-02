import ASIDyn.Dynamics15.Interp.Basin
import ASIDyn.Dynamics15.Interp.Schedule
import ASIDyn.Dynamics15.Interp.Premises

/-!
# ASI_Interpretations_Dynamics15 — interpretation root of the Dynamics15 private candidate

STATUS: Private candidate of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).

Two declared-model tests: the Dynamics13 basin as the connected initiator of the Dynamics11 ideal level receiver
(`Interp/Basin`, with the premise tests of `Interp/Premises`), and Dynamics10's finite thermal schedule recovered as one actual history and passed through the
receiver and the regroup map (`Interp/Schedule`).
-/
