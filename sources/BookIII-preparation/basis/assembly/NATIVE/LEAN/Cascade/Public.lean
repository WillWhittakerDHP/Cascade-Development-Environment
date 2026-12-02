import BookI
import BookII
import Cascade.Ask
import Cascade.Checked
import Cascade.Inquire
import Cascade.Answer.Coverage
import Cascade.Answer.Inventory

/-!
# Cascade.Public — the mathematics of both books, and asking a question

Importing this module gives the mathematics of both books (`BookI`, `BookII`) and the public way to
answer a question with it.

**To answer a question, use `Cascade.ask`** (`Cascade.Ask`).  A question is typed by its setting —
polar, `which`, request, stand-ins over named or candidate endpoints, listed organizations, an open
presentation, a joint question — and the reply is in the same setting: an answer proved correct for
that setting, with the certified route that produced it, or a refusal with every route's reason.
`noAdmissible` and `underdetermined` are answers; a refusal is not.  The correctness relation of
each setting and its soundness theorem are listed in `Cascade.Ask`; joint questions are answered
exactly when the supplies they need are in place and some verdict is adequate
(`Cascade.ask_joint_answers_iff`, `Form.Joint.JInput.NeededSupplied`).

* `Cascade.Checked` — validate an input once and ask it many questions, with replies equal to
  `Cascade.askWith`.
* `Cascade.inquire` (`Cascade.Inquire`) — what observation could settle a question; not an
  answering entry.
* `Cascade.Answer.Coverage` — which classes of question the live registries cover, computed from
  the registries; coverage is not a bound on cost.
* `Cascade.Answer.Inventory` — every route, procedure and reserved topic, named with its
  agreement theorem, class, procedure and refusals.

Lean imports are transitive: this module brings the procedures `Cascade.ask` uses into scope.  They
are documented, with their costs and limits, in `Cascade.Technical`; worked examples and
countermodels are `Cascade.Cases`.
-/
