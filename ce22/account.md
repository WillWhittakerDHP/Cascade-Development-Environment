# CE-22: two structural questions about Cascade's Lean

Build: active release 1.0.1 (`1.0.1+lean4.36.0-1657eb89fad5eb75`). All dependency counts come from the
served reference index (`trace_dependencies`, generated 2026-12-07, `complete: true`). Lean I wrote is in
`ce22/ChainSound.lean` and `ce22/WhichFunctional.lean`, both checked with `lean_check` (see the last section).

## About `ce22/structure.json`

One JSON object, schema `ce22-structure/1`:

- `build`, `source`: what the data was read from.
- `question_a`: the theorem, the hypothesis, `uses_of_hypothesis` (each place the proof touches it and its role),
  `counterexample_without_it`, `hypothesis_free_form` (the Lean names of the replacement statement), `direct_users`,
  `where_hypothesis_is_discharged`, `axioms`.
- `question_b`: the statement and proof text, `closure_total`/`closure_modules` (639/24), `partition_counts` and
  `partition_meaning` (four disjoint groups A–D that add up to 639), `D_by_setting_field_first_hop` (which field of
  the `Setting.which` value brings in each group-D declaration), `D_whichRoutes_by_route`,
  `modules_reached_only_via_D`, `example_path_chain_sound` (one path from the root to `chain_sound`),
  `proof_dependencies`, `axioms_reported`, `independence_checks_lean`, and `declarations_by_group_and_module`, which
  lists all 639 names grouped by A–D and then by module.
- `lean_files`: check status.

Field attributions follow the index's `through` tree, which records one parent per node. A declaration reachable
from two fields is counted once, under the field the index visited first.

---

## (a) `Cascade.Chain.chain_sound` and its hypothesis `gs ≠ []`

**What the theorem says.** `chain o i prev gs` is a list of Tseitin-style defining constraints. Each constraint
says that a new bit `aux j` equals the previous accumulator combined with the next part `g` by `or` (if `o`) or by
`and`. The first previous accumulator is `prev`, and after that it is `bit (aux (j-1))`. `chain_sound` says: if
every constraint holds under `w`, then the last bit, `aux (i + |gs| - 1)`, equals the left fold
`accB o (prev.eval w) (gs.map eval)`.

**Is the hypothesis needed? For the statement as written, yes.** When `gs = []` the chain is empty, so the
constraint premise holds trivially. The conclusion then says that `w (aux (i-1))` is nonzero exactly when `prev`
evaluates to true. Nothing links those two, so the claim is false in general. The counterexample is `gs = []`,
`i = 0`, `prev = tt`, `w = 0`: the left side is `false` and the right side is `true`. This is proved as
`CE22.chain_sound_nil_false : ¬ SoundNoHyp`, where `SoundNoHyp` is the statement with the hypothesis removed.

**Where the proof uses it.** In exactly one place: the first match arm `| [], _, _, h, _ => absurd rfl h`, which
closes the empty case by contradiction. The `[g]` arm and the `g :: g' :: gs` arm ignore it (it is bound as `_`).
In the recursive call `chain_sound o w (g' :: gs) … (by simp)` the hypothesis is supplied anew, and `simp` proves
it because the list is visibly non-empty. So the recursion never reaches the `[]` arm. The hypothesis does not
help the induction. It only rules out a top-level call on the empty list.

**The hypothesis is an artefact of how the output is named, not of the mathematics.** The conclusion reads the
answer off `aux (i + |gs| - 1)`, which is the right variable only when the chain has a last bit. If the output is
named honestly, the hypothesis goes away:

```lean
def lastG : Nat → G → List G → G
  | _, prev, [] => prev
  | i, _, _ :: gs => lastG (i + 1) (.bit (.aux i)) gs

theorem chain_sound' (o w) : ∀ gs i prev,
    (∀ c ∈ chain o i prev gs, c.eval w = true) →
    (lastG i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w))
```

This form has no hypothesis, and its proof is a plain structural induction with one case per constructor. The
original theorem follows: `lastG_of_ne` shows that `lastG i prev gs = bit (aux (i + |gs| - 1))` when `gs ≠ []`,
which gives `CE22.chain_sound_of_sound'`. (I could also have kept the original variable and replaced the hypothesis
by "`gs = []` → `prev = bit (aux (i-1))`". `CE22.chain_sound_nil_of_prev_aux` checks that the `[]` case holds
under that condition. That condition is all the recursion ever supplies, but it is a less natural statement.)

So, to answer the question as asked: the hypothesis cannot be dropped from `chain_sound` without making the
statement false. It can be dropped from the mathematics. Without it, the statement becomes "the last
accumulator, or `prev` if there is none, reads the fold", and the non-empty case is a corollary.

**Where the hypothesis goes downstream.** `chain_sound` has one direct user, `Cascade.chain_equiv`
(`Cascade.Reference.Search`, line 112). That theorem carries its own `hne : gs ≠ []` and passes it straight
through, twice. There the hypothesis is genuinely needed: with `gs = []`, the replaced answer constraint reads
`aux (0 - 1) = aux 0`, which nothing constrains. The callers discharge it from a guard in the compiler: in
`Cascade.Supplied.ground2_iff_semantic` (`Reference/Evaluator.lean`, lines 537–578), `chainParts` returns a chain
only on the branch where the filtered list of parts is non-empty, and `hne'` is derived from that branch
condition. I did not read the parallel `Cascade.Input.ground2_iff_semantic` (`Cascade.Pipeline`). The index shows
it is the other distance-2 user and goes through `chain_equiv`.

**A small documentation defect.** The module docstring of `Cascade.Chain` cites `chain_equiv` as if it were in that
file. It is actually `Cascade.chain_equiv` in `Cascade.Reference.Search`.

*For a teacher:* this is the familiar "fold with a seed" lemma. Its empty case is excluded only because the
statement names the output by an index, `n - 1`, that does not exist when `n = 0`.
*For a formalizer:* prefer `chain_sound'`. It needs no hypothesis, its induction is simpler, and it can be dropped
into `chain_equiv` unchanged (`chain_equiv` still needs `gs ≠ []`, for its own reason).

---

## (b) What `Cascade.Answer.which_functional` depends on

**The statement and the proof.**

```lean
theorem which_functional : Setting.which.Functional := whichCorrect_functional
-- Setting.Functional S := ∀ q a b, S.Correct q a → S.Correct q b → a = b
-- Setting.which.Correct := WhichCorrect
-- WhichCorrect a st := st = (List.range a.I.nDesc).map fun x => (x, statusSem a.I a.qual a.body x)
theorem whichCorrect_functional : ∀ a s t, WhichCorrect a s → WhichCorrect a t → s = t := by
  intro a s t h1 h2; rw [h1, h2]
```

`WhichCorrect` is defined as an equation `st = F a`. Any relation of that form is functional: two answers equal to
the same `F a` are equal. **The argument depends on nothing in Cascade. It uses only the symmetry and transitivity
of `Eq`.** `CE22.functional_of_graph : ∀ F, (a = F q) → (b = F q) → a = b` uses no axioms at all.
`CE22.which_functional'` re-proves `which_functional` from it, and `CE22.functional_any_status` shows the same
holds with `statusSem` replaced by an arbitrary function. So the content of `statusSem` plays no part.

**Why the closure has 639 declarations anyway.** The reference index records every constant that the compiled
statement and value mention, transitively, through definition bodies. `which_functional`'s type mentions the
value `Setting.which`, a `@[reducible] def` whose body is a whole structure: routes, a policy, validation,
documentation info, a distinctness proof and, above all, `registry := whichRoutes`. That registry contains two
`Route` values (`whichStatusRoute`, `whichReferenceRoute`), each of which stores its correctness proof (`agree`)
as a field. Those proofs are the whole relevance-closure and reference-search soundness development. None of them
is read by `Setting.Functional`, which looks only at `Q`, `A` and `Correct`.

The 639 split into four disjoint groups (counts from the index; names in `structure.json`):

| group | count | what it is | role in `which_functional` |
|---|---:|---|---|
| A. statement meaning | 82 | closure of `whichCorrect_functional`: `WhichCorrect`, `statusSem`, `Admissible`, `fsem`, `Inquiry.WhichHolds`, `Verdict`/`Poss`/`Ans`, `Fml`/`Tm`/`Law`, `Input`/`Org`/`World`, the higraph notions `Walk`/`SubStar`/`component`/`OrdMeans` | needed to know what the theorem says; the argument uses none of it |
| B. setting interface | 5 | `Setting`, `.Q`, `.A`, `.Correct`, `Setting.Functional` | the shape of the statement |
| C. direct references | 2 | `Setting.which`, `whichCorrect_functional` | the roots |
| D. setting value only | 550 | reached only by unfolding the body of `Setting.which` | irrelevant |

Of group D, 503 arrive through `registry := whichRoutes`: 351 under the status route (relevance closure:
`Inquiry.Closure`, `Inquiry.Apparent`, `Inquiry.Locality`, `Cascade.Frontier`, the ground compiler and the
chain machinery) and 150 under the reference route (`Reference.Search`, `Pipeline`). Another 22 come through
`validateWhich` (well-formedness checks such as `Input.checkWF`, `Org.wellFormed`, `FinHigraph.acyclicCheck`), and
the remainder are route identifiers, documentation info and instances. **Fourteen of the 24 modules occur only in
group D**: `Answer.Contract`, `Answer.Search`, `Chain`, `Frontier`, `Ground`, `Org`, `Pipeline`, `Reference.Ground`,
`Reference.Search`, `Inquiry.Apparent`, `Inquiry.Basic`, `Inquiry.Closure`, `Inquiry.Locality`, `Inquiry.Schema`.
Question (a)'s `chain_sound` sits in group D at distance 10:
`Setting.which → whichRoutes → whichStatusRoute → whichStatus_agree → closureStatus_verdict → closureRun_sound →
closureCore_sound → Input.ground2_iff_semantic → chain_equiv → chain_sound`.

**Lean evidence that group D is irrelevant.** `CE22.whichNoRoutes` is a `Setting` with the same `Q`, `A` and
`Correct` but an empty registry, `Unit` policy and trivial validation. `whichNoRoutes_functional` is proved by the
very same term, `whichCorrect_functional`.

**Axioms.** `which_functional` reports `propext, Classical.choice, Quot.sound`. The `Classical.choice` comes from
the statement, not the argument: `statusSem` decides existential propositions with `Classical.propDecidable`.
`functional_of_graph` reports no axioms.

**What to take away, by reader.**

- *Teacher:* "the `which` answer is unique" is true because the contract *defines* the answer as one specific
  list. Uniqueness says nothing about the procedures or their correctness. The interesting theorems are the route
  agreements (`whichStatus_agree`, `whichReference_agree`), which say a computed answer equals that list.
- *Formalizer:* the 639 are an artefact of putting proof-carrying route values inside a `@[reducible]` setting
  value that the statement mentions. If you want a closure that reflects the mathematics, state the theorem about
  `WhichCorrect` (82 declarations, all for the statement) or about any graph-of-a-function relation (none).
- *Archivist:* do not record "which_functional rests on the relevance closure, the chain encoding, …". Its
  compiled closure includes them, but the proof does not use them. Record that it rests on equality, and that its
  statement needs the 82 group-A declarations to be read.
- *Investigator who wants to use it:* `which_functional` gives you, via `Setting.answers_agree`, that two policies
  that both answer give the same answer. That consequence also follows from `WhichCorrect` alone. Using it
  commits you to nothing about the routes, and it guarantees nothing about them: whether a route *answers* is a
  separate claim (`Setting.Account.which`, `whichStatus_declines_resource`).

**General lesson for reading the closure tool.** A transitive "uses" closure measures what you must load to
*elaborate* a declaration, not what its *argument* depends on. Two things inflate it: definition bodies of
structure values mentioned in a statement, and proofs stored as fields of those values. Split the closure into
what states the theorem, what its proof term actually inspects, and what is only carried along.

---

## Lean written and its check

| file | result |
|---|---|
| `ce22/ChainSound.lean` | `lean_check` ok: 0 errors, 0 warnings. `chain_sound'`, `chain_sound_of_sound'`: `propext, Quot.sound`. `chain_sound_nil_false`: `propext, Classical.choice, Quot.sound` (from `simp`). |
| `ce22/WhichFunctional.lean` | `lean_check` ok: 0 errors, 0 warnings. `functional_of_graph`: no axioms. `which_functional'`, `whichNoRoutes_functional`: `propext, Classical.choice, Quot.sound` (from `statusSem` in the statement). |
| `ce22/Axioms.lean` | a placeholder comment only (the axiom prints are at the end of the two files above); not checked |

Checks are fresh elaboration against the cached 1.0.1 foundation, not a re-check of the foundation.

## What I did not establish

- I did not read `Cascade.Input.ground2_iff_semantic` (`Cascade.Pipeline`), so I have not seen how that second
  path discharges `chain_equiv`'s `gs ≠ []`. I expect the same `chainParts` guard, but I have not checked it.
- The `used_by` closure of `chain_sound` reached the 200-row limit I set, so I do not have its full count.
- The A/B/C/D split is exact (four disjoint sets adding up to 639). The split of group D by field and by route
  depends on the index's single-parent `through` tree, so those counts are attributions, not disjoint reachability
  sets.
- No independent review or case-bank draws were made. These are structural findings proved in Lean, not conclusions
  accepted under the commission's resolution rule.
