---
id: rr92-k0-10-vacuous-invariance
kind: finding
grade: argued
version: 1.0.1
lean:
  - decl: Cascade.Answer.Readings.Space.Relative
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.Invariant
    build: 1.0.1+lean4.36.0
  - decl: Cascade.Answer.Readings.Space.Forced
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.SuppliedRelative
    build: 1.0.1+lean4.36.0
  - decl: Form.Joint.JInput.exists_adequate_iff
    build: 1.0.1+lean4.36.0
concepts: [vacuous invariance, empty contract, adequacy standard, supplied reading]
relations:
  - refines: rr92-k0-06-invariance-criterion
    source: "Module doc of Cascade.Answer.Readings, §'The exact criterion', paragraph 2; Book I §8.2"
  - motivates: rr92-k0-25-adequacy-theorem
    source: "Book I §8.2: 'so a standard of adequacy built on invariance must also ask that the supplied reading be relative'; Lean: exists_adequate_iff carries SuppliedRelative on both sides"
---

# If some stratum member admits no reading within its contract, invariance holds vacuously

If at some stratum member no reading lies within the contract, there is no completion-relative
reading at all; then `Invariant` holds vacuously, and so does `Forced a` for every answer `a` (at
that member the universal condition is empty). An adequacy standard built on invariance must
therefore separately require that some reading — in Cascade, the supplied one — be relative; this
is why `SuppliedRelative` appears on both sides of `exists_adequate_iff`.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.2 — "If at some member no meaning lies within the contract,
  there is no relative reading at all and invariance holds vacuously".
- Mechanical metadata: declaration names, version, anchor.
- Intellectual content: individuation of a remark that has no declaration of its own; the added
  observation that `Forced` is also vacuously satisfied (stated in the module doc, not in the Book).
- Grade note: `argued` — immediate from the definitions, but no declaration states it.
