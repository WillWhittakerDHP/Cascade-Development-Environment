import ASIDyn.Dynamics10.Math.SchedWord
import ASIDyn.Dynamics10.Math.Assemble

/-!
# ASI_Dynamics10 — private root of the Dynamics10 mathematics

STATUS: Private candidate of the isolated ASI extension (Dynamics10; not accepted, not promoted; Cascade
unchanged).  Assembly and recovery of independently cut component histories across a finite schedule of
event times, each with an ordered list of typed operations, with every junction present named.

* `ASIDyn.Dynamics10.Math.SchedWord` — generic: `EvPath`, `SchedJoin`, `schedWord`; realization, time
  chain and run; recutting; splitting at a named junction; the Dynamics02 / 04 / 06 cases.
* `ASIDyn.Dynamics10.Math.Assemble` — a connected pair: `SFrame`, `SData`, `SParts`; assembly, recovery
  and their equivalence at fixed witnesses; recutting of component presentations; the splitting law; the
  inherited equivalences recovered.

Namespace `ASIMath.Dynamics.Schedule`.  The modules lie under `ASIDyn.Dynamics10.+`, outside every
accepted or inherited glob.
-/
