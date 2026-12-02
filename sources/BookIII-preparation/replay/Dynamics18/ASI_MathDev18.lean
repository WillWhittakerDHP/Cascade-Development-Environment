import ASI_MathDev17
import ASIMath.TimedInput.ContextWords
import ASIMath.ResponseBoundary.Refine
import ASIMath.ResponseBoundary.Summary

/-!
# ASI_MathDev18 — private MathDev18 root (generic mathematics)

Candidate, not accepted.  Adds to the MathDev17 surface (imported unchanged):

* `ASIMath.TimedInput.ContextWords` — the transferred MathDev17 C-join: realization inside a boundary-reading context
  is realization of the bare joint whose pieces satisfy the context (`realizes_within_iff`); contextual word-carrying
  lifting (`ctx_lift_words`) and its refined-key form (`ctx_lift_words_refined`); piece agreement (`PAgree`).
* `ASIMath.ResponseBoundary.Refine` — a finer key under the same words: refined pieces read off a realization,
  word- and schedule-preserving refined replacement (`treal_refine_lift`), sound projection.
* `ASIMath.ResponseBoundary.Summary` — the response interface of the selected class: `RSum` (effective constitutive
  summary, admission update, class closure, response factorization), the response key and its fitting
  (`RSum.segFit`, `RSum.evFit`, constructed admission with the actual entrant), Cascade `StepsLiftAtTargets`, response-reading
  contexts, word-preserving replacement, constructive segments/admissions.

Consumers: `ASI_Interpretations_MathDev18`.  Central ASI root integration is deferred (MathDev16 active).
-/
