import Cascade.Verdict
import Cascade.Answer.Field
import Cascade.Answer.Readings
import Cascade.Family
import Cascade.Bracket
import Cascade.Family.Hull
import Cascade.Supply
import Cascade.Agreement
import Cascade.Support
import Cascade.Approximation
import Cascade.Observation
import Cascade.Sufficiency
import Cascade.Substitution
import Cascade.Listed
import Cascade.Listed.Extension
import Cascade.TreeFamily
import Cascade.Decomposition
import Cascade.Abstraction

/-!
# BookI.Families — families of situations and their answer fields

Part I of Book I as one import: what an answer is over a family of admissible situations, and how it
changes when the family, the question or the representation changes.  It imports no syntax of
descriptions, no structure of situations and no answering procedure — its only executable parts are
evaluators of explicitly listed families, a tree separator, the deletion filter and two listed checks, each
proved equal to the semantics — so later work can reuse the family algebra over its own kind of situation.

* `Cascade.Answer.Field` — the answer field and its trichotomy (`Cascade.Answer.Field.trichotomy`), and the
  laws of the field: monotone, unions, the trace law, locality (`Field.mono`, `Field.union`,
  `Field.comp`, `Field.congr`), with comparison by every question (`Field.subset_iff_forall`).
* `Cascade.Family`, `Cascade.Supply` — operations and supply acts as instances of the laws: restriction,
  splitting, expansion, views, traces and their classes, record and admission, a report read both ways.
* `Cascade.Agreement` — sameness of situations relative to a question language.
* `Cascade.Support` — what an answer rests on: supports, essential and relevant premises.
* `Cascade.Bracket`, `Cascade.Approximation` — deciding at extremes, and bounds on a family: approximation
  is inquiry about the family.
* `Cascade.Observation`, `Cascade.Sufficiency`, `Cascade.Substitution`, `Cascade.Answer.Readings` — views,
  observations, sufficiency under update, replacement and indispensability, readings of an open parameter.
* `Cascade.Listed`, `Cascade.Listed.Extension`, `Cascade.Decomposition`, `Cascade.Abstraction`,
  `Cascade.TreeFamily` — the same over explicitly listed and tree-structured families.
-/
