# CE-22: two structural questions about Cascade's Lean

Workspace `ce22-76b08e` (unpublished). Build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Depth: full (modes TRACE, CRITIQUE, APPLY).

## Short answers

**(a) Is `gs ≠ []` needed in `Cascade.Chain.chain_sound`?** Yes, for the statement as written. Deleting it makes the
statement false, and Lean proves this (`CE22.chain_sound_nil_false`). The proof uses the hypothesis once, to rule out
`gs = []` (line 49, `| [], _, _, h, _ => absurd rfl h`). The other two cases ignore it, and the recursive call
re-establishes it for the tail with `by simp`. The hypothesis is needed only because of how the conclusion names the
last bit, `aux (i + gs.length - 1)`. When `gs = []`, Nat subtraction makes that index `aux (i-1)` (or `aux 0`), a bit
the empty chain never constrains. It is not needed by the mathematics of the accumulator. Two hypothesis-free
restatements are proved:
- over `g :: gs`, reading `aux (i + gs.length)` (`CE22.chain_sound_cons`, also proved by its own induction as `CE22.chain_sound_cons_direct`);
- for every list, reading `lastG i prev gs`, which is `prev` when the list is empty (`CE22.chain_sound_total`).

The only direct user, `Cascade.chain_equiv`, carries the same hypothesis, and needs it for the same reason
(`CE22.chain_equiv_nil_false`). The hypothesis disappears when it reads `lastG` (`CE22.chain_equiv_total`). Today
nobody discharges it by hand: the compiler step `Cascade.Input.chainParts` returns `none` on an empty part list, so
both `ground2_iff_semantic` theorems obtain it from that branch.

**(b) What does the mathematics of `Cascade.Answer.which_functional` depend on?** On one fact: `WhichCorrect a` is
defined as equality with a value computed from `a`, and equality to a function's value has at most one solution.
That is `CE22.graph_functional`, a two-line theorem that uses no Cascade notion and no axiom. Of the 639 declarations
in the closure, 634 are reached through the *statement*, by way of the value `Setting.which`. That value bundles the
correctness relation with the setting's two certified answering routes, their resource policy, validation and
documentation. `Setting.which.Functional` reads only the `Correct` field, and it unfolds definitionally to the
`WhichCorrect` statement (`CE22.which_functional_iff := Iff.rfl`). The closure splits as follows (computed):

| part | decls | what it is |
|---|---|---|
| contract | 82 | what `WhichCorrect` *means*: `statusSem`, `Admissible`, `fsem`, formulas, organizations, verdicts (9 modules) |
| routes | 525 | the two routes' computations and soundness proofs (closure search, reference search, grounding, Tseitin chains, frontier) |
| setting frame | 31 | `Setting`, `SearchPolicy`, `RouteInfo`, route ids, `validateWhich`, `whichRoutes`, `whichRoutes_ids` |
| proof | 1 | `whichCorrect_functional` (`rw [h1, h2]`) |

The 525 route declarations, and the 12 modules reached only through them (`Cascade.Chain` among them, so `chain_sound`
from (a) sits at distance 10), are packaging: the result does not need them (**proved**: the result follows without
reading the registry). The 82 contract declarations are needed to *state* the result about `which` questions, but the
proof uses none of their content. The axioms `Classical.choice`/`propext`/`Quot.sound` reported for
`which_functional` also come from the statement (the classical `decide` in `statusSem`), not from the argument.

---

## 0. Schema of `ce22/structure.json`

One JSON object:
- `provenance`: build id, source archive and manifest hashes, reference index id and time, workspace, date.
- `declarations`: `{name, kind, module, lines, role}` for the declarations this account discusses.
- `edges.extracted`: `{id, from, to, kind, call}`. `kind` ∈ `statement | proof | body` (e28 is a transitive
  reference, labelled as such). `call` is the tool call whose output contains the edge. These are instrument facts.
- `edges.interpreted`: `{id, from, to, relation, evidence, argument, rests_on}`. `relation` is a mathematical judgment
  (`needs`, `precondition`, `specializes`, `common-generalization`, `discharges`, `instance-of`, `does-not-need`,
  `warrant`). `evidence` ∈ `proved | computed | argued`. `argument` names the paragraph of §5 below. `rests_on` lists
  extracted edge ids or the Lean file and theorem. Draw the two lists differently; never merge them.
- `counts`: every count in this account.
- `lean`: the `lean_check` result for each file.
- `reproduce`: the calls and the partition rule.
- `which_functional_closure`: all 639 declarations, grouped by `part → module → names`. A leading `Cascade.` is
  dropped; names beginning `Inquiry.` are given in full.

`ce22/check_structure.py` checks the file: it parses, there are 639 distinct names over 24 modules, the part counts
match, and every edge id cited exists. It printed `distinct names 639 modules 24 parts {'contract': 82, 'routes': 525,
'setting_frame': 31, 'proof': 1}` and then `ok`.

## 1. Provenance

- Build `1.0.1+lean4.36.0-1657eb89fad5eb75`, Lean 4.36.0 (611c117bfaf7).
- Source archive sha256 `aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2`; native manifest sha256
  `385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6`.
- Reference index `CASCADE-REF-INDEX-1`, generated 2026-12-07T20:33:22Z (served; every trace reported `complete: true`).
- Files read: `LEAN/Cascade/Chain.lean` (sha256 `49d732ac…`), `LEAN/Cascade/Answer/Which.lean` (sha256 `323f5ce5…`).
- Research memory: read once (`research_on`); memory head not recorded. Nothing written. Date 2026-12-15.

## 2. Declarations

See `declarations` in the JSON. The central ones:

| name | module, lines | role |
|---|---|---|
| `Cascade.Chain.chain_sound` | Cascade.Chain 45–65 | reading the last Tseitin accumulator |
| `Cascade.Chain.chain` | Cascade.Chain 38–40 | defining constraints `aux i ↔ (prev ∘ gᵢ)` |
| `Cascade.chain_equiv` | Cascade.Reference.Search 112–168 | chain form preserves the possible answers; only direct user of `chain_sound` |
| `Cascade.Input.chainParts` | Cascade.Pipeline 131–137 | returns `none` on an empty part list (discharges `gs ≠ []`) |
| `Cascade.Answer.which_functional` | Cascade.Answer.Which 325 | `Setting.which.Functional := whichCorrect_functional` |
| `Cascade.Answer.whichCorrect_functional` | Cascade.Answer.Which 72–73 | `rw [h1, h2]` |
| `Cascade.Answer.WhichCorrect` | Cascade.Answer.Which 68–70 | `st = (List.range a.I.nDesc).map (fun x => (x, statusSem …))` |
| `Cascade.Answer.Setting.which` | Cascade.Answer.Which 307–323 | the setting value (Correct + routes + policy + validation + registry) |
| `Cascade.Answer.Setting.Functional` | Cascade.Answer.Setting 120–121 | `∀ q a b, S.Correct q a → S.Correct q b → a = b` |
| `Cascade.which_answers_agree` | Cascade.Ask 471–475 | the only user of `which_functional` |

## 3. Edges

In `ce22/structure.json` (`edges.extracted` e1–e28, `edges.interpreted` i1–i14).

## 4. Reproduce

Every call was made with `commission="CE-22", participant_id="investigator-17"`.
- `inspect_definition` on each name in §2 (statement refs, value refs, source lines).
- `trace_dependencies(name="Cascade.Answer.which_functional", direction="uses", transitive=true, limit=2000)` → 639, complete, 24 modules, 768 external constants.
- `trace_dependencies(…"Cascade.Answer.whichCorrect_functional"…, transitive=true)` → 82.
- `trace_dependencies(…"Cascade.Answer.Setting.which"…, transitive=true, limit=2000)` → 633.
- `trace_dependencies(…"Cascade.Answer.whichStatusRoute"…)` → 571; `…whichReferenceRoute…` → 523 (489 shared, 82 status-only, 34 reference-only).
- `trace_dependencies(…"Cascade.Answer.Setting.Functional"…)` → 4 (`Setting`, `Setting.A`, `Setting.Correct`, `Setting.Q`).
- `trace_dependencies(name="Cascade.Chain.chain_sound", direction="used_by", transitive=true)` → 269 users. The listing was truncated at 200; the count is from the reply's `count`.
- `trace_dependencies(name="Cascade.Answer.which_functional", direction="used_by", transitive=true)` → 1 (`Cascade.which_answers_agree`).
- Partition rule: contract = closure(`whichCorrect_functional`); routes = (closure(`whichStatusRoute`) ∪ closure(`whichReferenceRoute`) ∪ the two routes) minus contract; setting frame = the remainder minus `whichCorrect_functional`. The parts are disjoint and sum to 639 (computed).
- `lean_check` on the three files in §8.

## 5. Interpretation

**§1 (proved) `chain_sound` needs `gs ≠ []` as stated.** Delete the hypothesis and instantiate at `gs = []`, `i = 0`,
`prev = .tt`, `w = 0`. `chain o 0 .tt []` is `[]`, so the constraint hypothesis holds vacuously. The left side is
`w (aux (0+0-1)) != 0 = (0 != 0) = false`; the right side is `accB o true [] = true`. `CE22.chain_sound_nil_false :
¬ CE22.ChainSoundNoHyp` elaborates.

**§2 (argued; the reading is mechanical) Where and why the proof uses it.** The proof is a recursion with three
cases. `[]` (line 49) is the only use: `absurd rfl h`. `[g]` and `g :: g' :: gs` bind it as `_`; the recursive call on
`g' :: gs` supplies it again with `(by simp)`. So the hypothesis does no work in the argument for any non-empty list.
It exists to exclude the one list for which the conclusion's index `i + gs.length - 1` names no bit of the chain. It
is a precondition of the *formulation* (truncated subtraction used to name "the last bit") rather than of the
accumulator mathematics. For `gs = []` the honest "last accumulator" is `prev` itself.

**§3 (proved) What the statement becomes without it.** There are two correct forms, each with no non-emptiness
hypothesis:
- `CE22.chain_sound_cons (o w g gs i prev) (hc : ∀ c ∈ chain o i prev (g :: gs), c.eval w = true) : (w (.aux (i + gs.length)) != 0) = accB o (prev.eval w) ((g :: gs).map (·.eval w))`.
  Here the obligation is carried by the list's shape and the `- 1` is gone. It is derived from `chain_sound`, and
  independently proved by its own induction (`CE22.chain_sound_cons_direct`). So the hypothesis-free form does not
  rest on the release theorem.
- `CE22.lastG i prev : List G → G` (`[] ↦ prev`, `g :: gs ↦ .bit (.aux (i + gs.length))`) and
  `CE22.chain_sound_total … : (lastG i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w))` for every `gs`.
  The release theorem is the non-empty case of this one.

**§4 Who discharges the obligation, and is it needed upstream?** *(argued, read from the proofs)*
`Cascade.chain_equiv` passes its own `hne : gs ≠ []` to both of its calls of `chain_sound`. Its callers,
`Cascade.Input.ground2_iff_semantic` (Pipeline 545–585) and `Cascade.Supplied.ground2_iff_semantic` (Evaluator
537–578), obtain it from the `else` branch of `chainParts`. That definition returns `none` when the filtered list
`isEmpty`, so the chained encoding is never built for an empty list. The obligation is discharged *by the definition*,
not by any user. *(proved)* `chain_equiv` also needs `hne` as stated (`CE22.chain_equiv_nil_false`). The witness:
`vs = []`, all domains `[0,1]`, `o = false`, `P = B = .tt`, `gs = rest = []`, `k = 1`. The original constraint forces
answer code 0, while the chain form reads the free bit `aux 0` and allows code 1. Reading `lastG 0 (unitG o) gs`
instead gives `CE22.chain_equiv_total`, proved for every `gs`. In the empty case `unitG o` evaluates to `B` by `hB`.
So the empty case is mathematically trivial: with no qualifying description, the answer bit is the fold's unit.

**§5 (proved) The mathematics of `which_functional`.**
`WhichCorrect a st := st = F a`, where `F a = (List.range a.I.nDesc).map (fun x => (x, statusSem a.I a.qual a.body x))`.
Any relation of the form `s = F a` is functional: `CE22.graph_functional (F : α → β) : ∀ a s t, s = F a → t = F a →
s = t`, proved by `h1.trans h2.symm`, with **no axioms** (`#print axioms`). `CE22.whichCorrect_functional'` is
`graph_functional` applied to that `F`, and `CE22.which_functional'` follows. Nothing about `statusSem`, admissibility,
formulas or verdicts enters the argument. They enter only the *statement*, as the definition of `F`. The release's
`rw [h1, h2]` is the same argument. Its proof-term references to `statusSem` (e15) appear because `rw` writes out the
unfolded type, not because any property of `statusSem` is used.

**§6 (proved for the statement edge; computed for the counts) Packaging.** `which_functional`'s type is
`Setting.which.Functional`. `Setting.Functional` reads only `Q`, `A`, `Correct` (closure 4, computed), and
`Setting.which` is `@[reducible]` with `Correct := WhichCorrect`. So `Setting.which.Functional ↔ ∀ a s t, WhichCorrect
a s → WhichCorrect a t → s = t` holds by `Iff.rfl` (`CE22.which_functional_iff`). The reference index nonetheless
follows the statement edge e11 into the whole value `Setting.which`. That value includes `registry := whichRoutes`,
whose routes carry their procedures and soundness proofs as fields, together with `validate`, `info` and the
`distinct` proof. Hence 633 of the 639. 525 belong only to the routes. 12 modules are reached only through them:
`Cascade.Chain`, `Cascade.Frontier`, `Cascade.Ground`, `Cascade.Org`, `Cascade.Pipeline`, `Cascade.Reference.Ground`,
`Cascade.Reference.Search`, `Inquiry.Apparent`, `Inquiry.Basic`, `Inquiry.Closure`, `Inquiry.Locality`,
`Inquiry.Schema`. In particular, `Cascade.Chain.chain_sound` is in the closure (distance 10, first hop
`Setting.which`), yet `which_functional` does not need it.

**§7 (argued) What the routes are for, and where they are needed.** In the closure there are two structures, and they
meet in the `Route` record:
- *computation*: `whichExec` / `whichReferenceExec` → `statusExec` over per-description searches (`Inquiry.closureRun`, `Reference.runPolar`);
- *warrant*: `whichStatus_agree` → `statusExec_correct` + `closureStatus_verdict` → `Inquiry.closureRun_sound`; and
  `whichReference_agree` → `status_verdict_eq` → `Reference.run_sound` → … → `ground2_iff_semantic` → `chain_equiv`
  → `chain_sound`.

Both warrants conclude `WhichCorrect a st`. The routes are needed by the setting's *use*: the only user,
`Cascade.which_answers_agree`, combines `Setting.answers_agree` with `which_functional`. Two policies that both answer
give the same list, because each returned list is correct (route soundness, through the registry inside `askWith`) and
correct lists coincide (functionality). The heavy part of the mathematics therefore belongs to `which_answers_agree`,
and to the route soundness theorems, rather than to `which_functional`.

## 6. Findings

**TRACE / CRITIQUE (a).**
1. *Unnecessary only in the formulation.* `gs ≠ []` is required by the conclusion's index expression
   `i + gs.length - 1`, not by the argument. Alternatives: (i) state over `g :: gs` (no hypothesis, no truncated
   subtraction); (ii) state with `lastG` for every list. Option (ii) also lets `chain_equiv` drop `hne` and lets
   `chainParts` stop filtering empty lists *for soundness*. It may still filter them for economy, since an empty chain
   adds nothing. Consequences: `chain_equiv`'s statement changes (`.bit (.aux (gs.length - 1))` becomes
   `lastG 0 (unitG o) gs`, which is equal for non-empty `gs`), and the two `ground2_iff_semantic` proofs would lose
   their `hne'` step. Exposure: `chain_sound` has 269 transitive users (computed), all through `chain_equiv` (the only
   direct user). Recommendation: **no change is required** for correctness. The present obligation is discharged by
   definition at the only call site, so nobody carries it by hand. Change it only if the chain is re-used elsewhere,
   where option (i) is the cleaner statement.
2. The distinction that must survive: `chain_sound` is about *reading* an assignment that already satisfies the
   chain. `ext_chain` is about *constructing* one. `chain_equiv` needs both directions. Neither form above merges them.

**TRACE / CRITIQUE / APPLY (b).**
3. *Closure from packaging.* 634 of the 639 declarations come from stating functionality through the setting value
   rather than through its correctness relation. The present organization is right for its purpose: `Setting.Functional`
   is the property `Setting.answers_agree` consumes, so it must be stated of the `Setting`. The cost is only an
   apparent one, paid by anyone who reads the closure as the result's requirements.
4. *Entry points for a user.*
   - To know "correct `which` answers are unique": use `Cascade.Answer.whichCorrect_functional`. Its closure is 82
     (computed), all of them contract definitions. You carry no hypothesis.
   - To know the general fact: use `CE22.graph_functional` (workspace only), with no Cascade content and no axioms; or
     `CE22.functional_of_correct_graph (S) (F) (h : ∀ q a, S.Correct q a ↔ a = F q) : S.Functional`, which every
     graph-defined setting instantiates.
   - To know "two policies' answers agree": use `Cascade.which_answers_agree`. That one genuinely needs the routes.
   These are the smallest of these alternatives (compared), not proved minimal.
5. Four economies, kept apart. *Declaration closure*: 639 → 82 by using `whichCorrect_functional` (computed).
   *Mathematical assumptions*: none in either; the obligation-free entry is the same. *Computational work*: none;
   this is a `Prop`, nothing executes. *Observed performance*: unmeasured. *Import closure*: not computed (§7).

## 7. Coverage

- Workspace declarations (`CE22.*`) are in no reference index, so I could not compute their closures. That
  `graph_functional` uses no Cascade constant is visible from its statement (it is generic in `α β F`) and its
  zero-axiom report, not from a trace.
- Module *import* closures were not computed. The "24 modules" and "12 modules" are modules of *referenced
  declarations*, which is a different relation.
- `trace_dependencies(used_by)` for `chain_sound` was truncated at 200 of 269. The partition used only `uses` traces,
  all complete.
- The `inspect_proof_goals` instrument was not needed: the case structure of `chain_sound` makes the single use
  visible in the source. I did not inspect the elaborated term for the auxiliary (`via`) references of `chain_sound`'s
  matcher.
- I did not trace Mathlib/core internals (768 external constants; leaves).

## 8. Lean written (all in `ce22/`, all `lean_check` ok on build 1.0.1+lean4.36.0-1657eb89fad5eb75)

| file | contents | result |
|---|---|---|
| `ChainHyp.lean` | `ChainSoundNoHyp`, `chain_sound_nil_false`, `chain_sound_cons`, `lastG`, `chain_sound_total`, `chain_sound_cons_direct` | ok; module axioms propext, Classical.choice, Quot.sound; one linter warning (unused name `g` in `lastG`'s pattern) |
| `ChainEquivHyp.lean` | `ChainEquivNoHyp`, `chain_equiv_nil_false`, `chain_equiv_total` | ok; same axioms |
| `WhichFunctional.lean` | `graph_functional`, `which_functional_iff`, `whichCorrect_functional'`, `which_functional'`, `functional_of_correct_graph`, `which_functional''` | ok; `graph_functional` and `functional_of_correct_graph`: no axioms; the `which`-specific theorems and the release's `which_functional`: propext, Classical.choice, Quot.sound |

The first `ChainEquivHyp.lean` check failed on a parenthesis error in an auxiliary `have` (`unexpected token ')';
expected ','`). After that `have` was rewritten, it passed.

## 9. Directions

**Teacher.** For (a), start with `chain` (one `iff` constraint per gate), then the picture of the accumulator bits
`aux i, …, aux (i+n-1)` with `prev` in front. The point to draw: the last bit exists only if `n ≥ 1`, and for `n = 0`
the "last accumulator" is `prev`. Show `chain_sound_nil_false` as the example where `aux (i-1)` is a bit nobody
constrained. Edges e1–e4 are extracted; i1–i4 are interpreted. For (b), draw two pictures and never one. The first is
*statement* (`which_functional → Setting.which → {Correct, routes, policy, …}`); the second is *argument*
(`which_functional → whichCorrect_functional → "s = F a, t = F a ⇒ s = t"`). The 639 is a picture of the first. The
example that makes it visible is `which_functional_iff := Iff.rfl`. Where the picture would mislead: e28 (a path from
`which_functional` to `chain_sound`) is a real compiled reference, but not a dependency of the mathematics.

**Formalizer.** Optional, if the chain is re-used:
`theorem Cascade.Chain.chain_sound_cons (o : Bool) (w : GV → Nat) (g : G) (gs : List G) (i : Nat) (prev : G) (hc : ∀ c ∈ chain o i prev (g :: gs), c.eval w = true) : (w (.aux (i + gs.length)) != 0) = accB o (prev.eval w) ((g :: gs).map (·.eval w))`.
It is done when it elaborates in the release next to `chain_sound`; it is already proved in `ce22/ChainHyp.lean`. A
generic `Setting.functional_of_correct_graph` (statement in §6.4) would let every graph-defined setting take
functionality in one line.

**Archivist.** (1) Where a card cites `which_functional` as resting on the `which` routes or on `chain_sound`,
redirect it to "rests on the definition of `WhichCorrect` as a graph" (warrant: §5–§6, proved). The distinction that
must survive: `which_answers_agree` *does* rest on the routes. (2) Do not merge "the hypothesis is needed"
(statement-level, proved) with "the result needs it" (false at the level of the accumulator mathematics); record both,
with §1 and §3.

**Critic.** Claim worth attacking: "`Cascade.Answer.which_functional` needs none of the 525 route declarations in its
closure, and `Cascade.which_answers_agree` needs both route soundness theorems (`whichStatus_agree`,
`whichReference_agree`)." The second half is argued, not proved. Could one route suffice, for example under the strict
policy?

**Investigator.** To use (b): cite `whichCorrect_functional` (82-declaration closure, no hypotheses). Use
`which_answers_agree` only if you need agreement of *executed* answers. To use (a): the chain encoding is sound
whenever the compiler builds it; the empty case is excluded by `chainParts` and is mathematically trivial
(`chain_equiv_total`).

**Lexicographer.** "needs" in "`chain_sound` needs `gs ≠ []`": the statement needs it; the accumulator argument does
not. A reader who says "the chain lemma only works for non-empty lists" has slid from the first to the second.

## 10. Not checked

- I did not compute import closures, or the declaration closure of `which_answers_agree`.
- I did not check whether any card asserts the readings criticised in §9. The memory was consulted only by one
  `research_on` call.
- I did not try to prove that both routes are needed for `which_answers_agree` (§9, Critic).
- No case-bank draws and no independent review: every conclusion here is provisional under the repository's rule on
  conclusions.
