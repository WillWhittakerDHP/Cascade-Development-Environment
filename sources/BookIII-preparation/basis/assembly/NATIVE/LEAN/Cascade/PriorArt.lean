import Cascade.PriorArt.Harel
import Cascade.PriorArt.Partition
import Cascade.PriorArt.Incomplete

/-!
# Cascade.PriorArt — the external mathematics the books build on, as its sources define it

These modules import only Mathlib.  They state the cited definitions without Cascade's encoding
choices, so that every comparison with Cascade's own notions is an explicit, proved statement in
`Cascade.Correspondence`.

* `Cascade.PriorArt.Harel` — higraphs `H = (B, σ, π, E)`, strict and reflexive descendants,
  orthogonal components and Harel's (strict) disjointness clause, atomic blobs, models
  `M = (D, μ)`, the unordered product `⊗`, `E_M`, and the set-of-entries reading of the meaning
  of compound blobs [Harel 1988].
* `Cascade.PriorArt.Partition` — partitions and the refinement order [Stanley, EC1], questions
  as partitions [Groenendijk–Stokhof 1984].
* `Cascade.PriorArt.Incomplete` — semantics of incomplete objects, classical certain answers
  `cert∩`, Boolean certain answers and the information ordering [Libkin 2015].
-/
