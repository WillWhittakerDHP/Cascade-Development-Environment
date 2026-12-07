---
id: rr92-k0-02-meaning-supply-not-restriction
kind: finding
grade: formal
version: 1.0.1
lean:
  - decl: Cascade.Supply.meaning_change_not_restriction
    build: 1.0.1+lean4.36.0
concepts: [meaning supply, restriction, answer field, filter]
relations:
  - motivates: rr92-k0-03-reading-space
    source: "Book I §8.1, second sentence and the conclusion drawn from it"
---

# Changing a supplied meaning can move a field outside the old field

There are a family `Γ` and two readings `q₁, q₂` of one question on it (the question before and
after a meaning is supplied) such that `Field Γ q₂ ⊄ Field Γ q₁`. Witness: `Γ = univ : Set Unit`,
`q₁ = const true`, `q₂ = const false`.

Since restricting a family can only shrink its field, a meaning supply is not, in general, a
restriction (filter) of a fixed family with a fixed question.

## Experimental

- adopted: Cascade 1.0.1
- Book anchor: Book I, Chapter 8, §8.1 — "supplying a meaning can move a field outside the old
  field, so it is not a filter of a fixed family."
- Mechanical metadata: declaration name, build, version, anchor.
- Intellectual content: separation from K0-01 (two independent reasons for the parameter
  treatment: union fails, restriction fails); the explicit witness; the inference step "restriction
  only shrinks fields" (Book I Ch. 4 background). A relation to A07's
  `supply_not_family_operation` is proposed in K1.md (K1-07).
- Grade note: `formal` for the existence statement as written; the conclusion "not a filter" uses
  field monotonicity under restriction, which is not part of the cited declaration.
