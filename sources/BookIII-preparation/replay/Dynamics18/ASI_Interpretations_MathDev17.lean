import ASI_MathDev17
import ASIInterp.TimedInputThermal
import ASIInterp.TimedInputBearing
import ASIInterp.TimedInputCompositionThermal
import ASIInterp.TimedInputCompositionBearing

/-!
# ASI_Interpretations_MathDev17 — private MathDev17 root (interpretations)

Candidate, not accepted.  v3 uses (`TimedInputThermal`, `TimedInputBearing`) and the composition uses: the heated
interface through the REFERENCE adapter with a separate heater account (`TimedInputCompositionThermal`) and the footing
through the FEEDBACK adapter with a separate supply account (`TimedInputCompositionBearing`), all on the SAME generic
`ASIMath.TimedInput` machinery.  Quasi-static qualifications of the inherited interpretations are retained.  Central
integration deferred.
-/
