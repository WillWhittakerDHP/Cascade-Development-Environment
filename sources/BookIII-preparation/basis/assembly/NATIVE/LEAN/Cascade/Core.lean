import Cascade.Verdict
import Cascade.Syntax
import Cascade.Semantics
import Cascade.Org
import Cascade.Ground
import Cascade.Frontier
import Cascade.Chain
import Cascade.Pipeline
import Cascade.Cost
import Cascade.EndToEndCost
import Cascade.Extension
import Cascade.Relations
import Cascade.Invariance
import Cascade.Exact
import Cascade.Json

/-!
# Cascade.Core — the general inference core over one interpreted organization

* `Cascade.Verdict`, `Cascade.Syntax`, `Cascade.Semantics` — answers and verdicts, the input and
  query language, and the declarative semantics (`semanticAnswer`).
* `Cascade.Org` — executable organization queries proved equal to their declarative relations.
* `Cascade.Ground`, `Cascade.Frontier`, `Cascade.Chain`, `Cascade.Pipeline` — grounding,
  frontier search and the reference evaluator `Cascade.Reference.run`, proved equal to the declarative
  answer (questions are asked through `Cascade.ask`, which uses it as a checked standard and an explicit
  fallback).
* `Cascade.Cost`, `Cascade.EndToEndCost` — counted work and its bounds.
* `Cascade.Extension` — extending the input vocabulary.
* `Cascade.Relations` — how π, co-reference, qualification, reports and answer partitions relate.
* `Cascade.Invariance` — what a formula can see: locality, token-blindness, bearer renaming.
* `Cascade.Exact` — computing the declarative answer from a finite answer-exact list of worlds.
* `Cascade.Json` — the JSON input/output format.
-/
