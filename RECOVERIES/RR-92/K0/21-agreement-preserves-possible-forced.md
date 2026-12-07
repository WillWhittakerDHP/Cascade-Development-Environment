---
id: rr92-k0-21-agreement-preserves-possible-forced
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.AgreeOn.possible_iff
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.AgreeOn.forced_iff
    build: 1.0.1+lean4.36.0
concepts: [agreement on the stratum, possible answer, forced answer, presentation invariance, procedure response]
relations:
  - depends_on: rr92-k0-20-agreement-on-stratum
    source: "Lean: both stated over Space.AgreeOn"
  - depends_on: rr92-k0-04-relative-field-sandwich
    source: "Lean: stated over Space.Possible / Space.Forced"
  - supports: rr92-k0-23-response-invariance
    source: "Lean: slotAdequacy_repackage uses ha.possible_iff / ha.forced_iff (with possibleB_iff, forcedB_iff)"
  - supports: rr92-k0-24-off-needed-supply-immaterial
    source: "Lean: slotAdequacy_supply_congr uses hagree.possible_iff / hagree.forced_iff"
---

# Possible and forced answers depend only on the stratum, the contracts there, the constraints and the answers

If two reading spaces agree on their stratum, each answer is possible in one iff in the other, and
forced in one iff in the other. Since the adequacy procedure decides the criterion by computing
exactly these two sets (and reports the contested answers, possible minus forced), the procedure's
inputs to the criterion — not merely its verdict — are invariant under agreement on the stratum.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 14, §14.4 — "For the *procedure's response* two further hypotheses
  are necessary … and within them equivalent lists receive responses of the same kind." Lean
  docstring: "Possible and forced answers depend only on the stratum, the contracts there, the
  constraints and the answers."
- Mechanical metadata: declaration names (note: declared in module `Form.JointPotential` under the
  `Cascade.Answer.Readings.Space.AgreeOn` namespace), version, anchor.
- Intellectual content: individuation as a claim about the *criterion's two pools*, separate from
  K0-20 (which is about outcomes); the explanation of why the procedure needs these and not just
  `AgreeOn.invariant_iff` (it computes possible/forced sets and contested answers, not invariance
  directly).
