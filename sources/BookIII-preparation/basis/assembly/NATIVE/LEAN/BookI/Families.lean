import Cascade.Verdict
import Cascade.Answer.Field
import Cascade.Answer.Readings
import Cascade.Family
import Cascade.Listed
import Cascade.Listed.Extension
import Cascade.Decomposition
import Cascade.Abstraction

/-!
# BookI.Families — families of situations and their answer fields

The smallest entry into the mathematics of inquiry: what an answer is over a family of admissible
situations, and what operations on families do to it.  It imports no syntax of descriptions, no
structure of situations and no answering procedure — its only executable parts are evaluators of
explicitly listed families, a chain separator and a hub test, each proved equal to the semantics — so
later work can reuse the family algebra over its own kind of situation.

* `Cascade.Answer.Field` — the answer field of a question over a family: empty exactly when the
  family is, one answer, or several (`Cascade.Answer.Field.trichotomy`); `Cascade.Verdict` classifies
  polar fields.
* `Cascade.Family` — restriction (`restrict_field_sub`, `restrict_comm`, `restrict_determined`),
  splitting (`split_field`), expansion (`expand_field`), pairing and its correlation loss
  (`pair_field_sub`, `pair_field_product`), the one-sided hull (`hull_gc`).
* `Cascade.Answer.Readings` — answer fields under readings of an open parameter, and the exact
  criterion for their invariance (`Cascade.Answer.Readings.Space.invariant_iff`).
* `Cascade.Listed`, `Cascade.Listed.Extension`, `Cascade.Decomposition`, `Cascade.Abstraction` — the
  same over explicitly listed families, with evaluators proved equal to the semantics.
-/
