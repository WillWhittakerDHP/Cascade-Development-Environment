import ASIDyn.Dynamics10.Interp.ThermalSchedule
import ASIDyn.Dynamics10.Interp.ThermalUnshared

/-!
# ASI_Interpretations_Dynamics10 — private root of the Dynamics10 interpretations

STATUS: Private candidate of the isolated ASI extension (Dynamics10; not accepted, not promoted; Cascade
unchanged).  Tests of `ASI_Dynamics10` on the declared thermal junction pair (Dynamics01, Dynamics03).

* `ASIDyn.Dynamics10.Interp.ThermalSchedule` — three differently cut blocks, two scheduled times, three
  typed events; assembly, recovery, word, chain, run, recutting, splitting, an endpoint event.
* `ASIDyn.Dynamics10.Interp.ThermalUnshared` — every local piece witnessed, one junction present not
  shared under one retained key; the attempted fixed-witness assembly fails.
-/
