---
id: rr92-k0-05-contested-answer
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.contested
    build: 1.0.1+lean4.36.0
concepts: [contested answer, completion-relative reading, possible answer, forced answer, witness]
relations:
  - depends_on: rr92-k0-04-relative-field-sandwich
    source: "Lean: stated in terms of Space.Possible and Space.Forced"
  - supports: rr92-k0-06-invariance-criterion
    source: "Lean: the → direction of Space.invariant_iff is proved from Space.contested"
---

# An answer possible but not forced is realized by one relative reading and excluded by another

If `a` is possible and not forced in a reading space, there are completion-relative readings `M`
and `M'` with `a ∈ field M` and `a ∉ field M'`. The construction: `M'` chooses, at every stratum
member, a reading within the contract under which the member is not admitted with answer `a` (one
exists because `a` is forced nowhere); `M` agrees with `M'` except at one member where the witness
reading of possibility is used.

The witnessing pair is what the Chapter 14 procedure reports as a **contested answer** when it
refuses for an unresolved meaning.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, Invariance criterion box — "an answer possible but not
  forced is in the field of one relative reading and not of another." Applied in §14.5,
  "Diagnostics and cost" — "a refusal for unresolved meaning names the contested answers".
- Mechanical metadata: declaration name, version, anchors.
- Intellectual content: individuation separate from the criterion (it is the constructive half and
  is used on its own by `Form.Joint.JInput.slotAdequacy_unresolved` and
  `listedAdequacy_unresolved`, per `trace_dependencies` used_by); the description of the
  construction (uses classical choice per member).
