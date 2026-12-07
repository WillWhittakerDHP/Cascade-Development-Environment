---
id: rr92-k0-23-response-invariance
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Form.Joint.JInput.slotAdequacy_repackage
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.RepackageAgree
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.repackageAgree_of
    build: 1.0.1+lean4.36.0
concepts: [presentation invariance, procedure response, refusal kinds, contested answers, culprits, latitude]
relations:
  - depends_on: rr92-k0-21-agreement-preserves-possible-forced
    source: "Lean proof of slotAdequacy_repackage"
  - depends_on: rr92-k0-22-equivalent-constraint-lists
    source: "Lean proof of slotAdequacy_repackage"
  - relates: 2026-12-01-n-oq-non-slot-needs
    source: "That record cites Form.JointPotentialDemo.malformed_written_form, one of the demos showing the second hypothesis below is needed (Book I §14.4)"
---

# The adequacy procedure responds alike to equivalent constraint lists that are equally well formed and equally interpreted outside the slots

If two constraint lists for a joint question are equivalent (K0-22), the two inputs are equally
well formed, and they agree on whether the needs that come from no slot are met, then
`slotAdequacy` gives outcomes of the same kind: the same adequate verdict, or the same kind of
refusal with the same culprit instances, the same contested answers and the same latitude
(compared as sets). The route that answers and the order of listed items may differ.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 14, §14.4 — "For the *procedure's response* two further hypotheses
  are necessary — the lists must be equally well formed, and they must agree on the needs that come
  from no slot … — and within them equivalent lists receive responses of the same kind."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: individuation of the procedural claim apart from the semantic one (K0-22);
  stating exactly what "same kind" includes per `RepackageAgree`.
- Grade note: `formal` for the positive statement. The *necessity* of the two hypotheses is shown
  in the library by `Form.JointPotentialDemo.malformed_written_form`, `membership_written_form`,
  `role_written_form` (cited by the Book); those are Chapter 14 demos outside this territory and are
  not recovered here.
