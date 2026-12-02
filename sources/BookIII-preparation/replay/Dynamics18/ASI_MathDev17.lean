import ASIMath.TimedInput.Plan
import ASIMath.TimedInput.Feedback
import ASIMath.TimedInput.Translate
import ASIMath.TimedInput.Profile
import ASIMath.TimedInput.Joint
import ASIMath.TimedInput.Replace
import ASIMath.TimedInput.Env
import ASIMath.TimedInput.JointWords
import ASIMath.TimedInput.ContextRegroup

/-!
# ASI_MathDev17 — private MathDev17 root (generic mathematics)

Candidate, not accepted.  Timed realization of finite input histories and timed component composition/replacement:
`Plan` (generic contract, chosen-start realization, composition, cuts, duration, trace), `Feedback` (v3 ramp/admission
construction and corridor limit), `Translate` (state-dependent input translation), `Profile` (profile commands over any
`Driven` realizer: reference and feedback adapters; bearer-level adapter), `Joint` (two components on one clock:
compatibility throughout, aligned assembly, joint histories, environment-kept lifting, hiding, adverse case), `Replace`
(trace-machine abstraction with the environment concrete, exact replacement, substitution, boundary-reading contexts,
three-component wired regrouping), `Env` (separately specified external participant), `JointWords` (component realizations and words back from joint
realizations, word-carrying lifting, joint cuts), `ContextRegroup` (named boundary-reading contexts with exact
replacement, Cascade map, realization-level regrouping, three-component joint histories).  Consumers:
`ASI_Interpretations_MathDev17`.  Central ASI root integration is deferred.
-/
