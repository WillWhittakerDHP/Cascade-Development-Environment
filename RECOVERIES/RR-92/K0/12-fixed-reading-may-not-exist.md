---
id: rr92-k0-12-fixed-reading-may-not-exist
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.fixed_may_not_exist
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.exFixed
    build: 1.0.1+lean4.36.0
concepts: [family-fixed reading, existence condition, contract]
relations:
  - refines: rr92-k0-11-fixed-weaker-than-relative
    source: "Book I §8.2: 'a contract may admit no family-fixed reading at all' (same bullet)"
---

# A contract may admit completion-relative readings but no family-fixed reading

In `exFixed` (members and readings `Bool`, the contract at `x` admitting only the reading `x`) the
identity reading is completion-relative, and no constant reading is within the contract at both
members. Family-fixed invariance then holds vacuously, so any standard based on family-fixed
readings needs a separate existence condition.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2, first bullet — "a contract may admit no family-fixed reading
  at all." Lean docstring: "FF needs an existence condition."
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: separate record because it is a distinct limit (existence, not
  invariance); the vacuity consequence links it to K0-10.
