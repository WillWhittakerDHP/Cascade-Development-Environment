# CE-22: two structural questions about Cascade's Lean

Build: Cascade 1.0.1 (`1.0.1+lean4.36.0-1657eb89fad5eb75`). Workspace `ce22-67c2cb`; files are under `ce22/`.
Status: **provisional.** This is one investigator's reading, checked in Lean. It has had no independent review and no case-bank draws.

## How to read `structure.json`

`ce22/structure.json` (schema `ce22-structure/1`) has one top-level object per question.

* `a`: the theorem, the hypothesis, `needed` (boolean), `uses_of_hypothesis` (each place the proof uses it), the counterexample (`counterexample`, with the Lean name that proves it), the hypothesis-free restatement (`hypothesis_free_form`), and `callers` (who supplies the hypothesis, and how).
* `b`: the statement and the proof, the `mathematical_content`, the closure size, and `layers`. The layers partition the 639 declarations:
  * `L0_reasoning`: what the argument itself uses. This is empty in Cascade.
  * `L1_top`: the theorem's own statement and proof.
  * `L2_meaning`: what the statement *says*. All 82 names are listed, by module.
  * `L3_packaging`: what the statement *carries along*. There are 551 names, given as counts per module plus the query that regenerates them. Attribution counts come from the reference index's shortest-path tree, so they do not mark exclusive dependencies.
  * `identities` holds the set equations behind the partition. `chain_sound_in_closure` gives the path by which (a)'s theorem enters (b)'s closure.
* `lean_files`: hashes and `lean_check` results.

Edges come from `trace_dependencies`, the served reference index. An edge means "the compiled term mentions this constant". It is not an import, and it does not mean a fact about the constant is used.

---

## (a) Is `gs ≠ []` needed in `Cascade.Chain.chain_sound`?

**The statement** (`Cascade/Chain.lean:45`). Suppose every defining constraint `aux i ↔ (prev ∘ g₁)`, `aux (i+1) ↔ (aux i ∘ g₂)`, … of the chain holds under `w`. Then the last auxiliary bit, `aux (i + |gs| − 1)`, equals the fold `accB o (prev) [g₁, …, gₙ]`.

**Answer: yes, it is needed.** Without it the theorem is false.

**Why.** When `gs = []`, `chain o i prev [] = []`, so the hypothesis "every constraint holds" is vacuous. The conclusion then reduces to (`CE22.ChainHyp.empty_instance`)

    (w (aux (i − 1)) != 0) = prev.eval w

This says that an unconstrained variable has the same value as an arbitrary formula. At `i = 0`, natural-number subtraction makes the left side read `aux 0`. Counterexample: `gs = []`, `i = 0`, `w = fun _ => 0`, `prev = tt`. The left side is `false` and the right side is `true` (`CE22.ChainHyp.not_unhypothesized`). More generally, the statement fails at `[]` whenever the bit `aux (i−1)` differs from `prev` (`fails_whenever`).

**Where the proof uses it.** The hypothesis is used in two places, and both serve the same purpose:
1. The equation `| [], _, _, h, _ => absurd rfl h` disposes of the empty list. This is the only place where the hypothesis does logical work.
2. The recursive call for `g :: g' :: gs` supplies `(by simp) : g' :: gs ≠ []` to itself.
The singleton case `[g]` ignores it. The proof uses two base cases (`[g]`, then `g :: g' :: gs`) instead of `[]` and `g :: gs` precisely so that it never has to prove the false empty case.

**What a hypothesis-free statement would look like.** You can remove the hypothesis only by changing what "the last accumulator" means when there is none. Let `lastAcc i prev gs` be `prev` if `gs = []`, and otherwise `.bit (.aux (i + |gs| − 1))`. Then

    (∀ c ∈ chain o i prev gs, c.eval w) → (lastAcc i prev gs).eval w = accB o (prev.eval w) (gs.map (·.eval w))

holds for every list (`CE22.ChainHyp.chain_sound_total`, derived from `chain_sound`). The empty case holds without a special reading only when `prev` already *is* the bit `aux (i−1)`, which is the shape of every recursive call (`empty_ok_of_prev_bit`).

**Who supplies it.** The only direct user is `Cascade.chain_equiv` (`Reference/Search.lean`), which takes `hne : gs ≠ []` as a hypothesis of its own and passes it on. `Cascade.Input.ground2_iff_semantic` (`Pipeline.lean`) discharges it from an executable guard. `Input.chainParts` returns `none` when no part is left after filtering (`if gs'.isEmpty then none`), and `constraintsG2` then uses the unchained constraints. So the program itself never builds an empty chain, and the hypothesis is the proof-side mirror of that guard. I did not inspect the second caller, `Cascade.Supplied.ground2_iff_semantic`.

*For a teacher:* "reading the last register of an empty chain" has no meaning. The theorem has to either exclude that case or say what the reading is.
*For a formalizer:* the hypothesis also prevents the truncated `0 − 1 = 0`, which would make the formula read `aux 0`, a bit that no constraint touches.

---

## (b) What does the mathematics of `Cascade.Answer.which_functional` depend on?

**Answer: only on the fact that the graph of a function is functional.** If correctness is defined as "the answer *equals* `F q`", then two correct answers are equal: `a = F q → b = F q → a = b`. Nothing about `F` is used. None of the 639 declarations in the closure carries any weight in the argument.

**The evidence.**
* The statement `Setting.which.Functional` unfolds by definition to `∀ q s t, WhichCorrect q s → WhichCorrect q t → s = t`. `WhichCorrect a st` is *defined* as `st = (List.range nDesc).map (fun x => (x, statusSem … x))`. The proof is `whichCorrect_functional := by intro a s t h1 h2; rw [h1, h2]`.
* `CE22.WhichFunctional.graph_functional` proves the abstract fact with **no axioms and no Cascade declarations**. `which_functional'` re-derives the theorem from it alone.
* `whichCorrect_shape_functional` replaces `statusSem` by an **arbitrary** function `f : WhichAsk → Nat → Verdict` and is still proved with no axioms. So nothing about admissibility, `WhichHolds`, verdicts, search or the closure algorithm is used.
* `whichNoRoutes_functional` builds a setting with the same correctness relation and **no routes at all**, and proves it functional by the same `whichCorrect_functional`. So the registry, the routes and their soundness proofs are not used.

**Why the closure has 639 declarations anyway.** The closure counts what the *terms mention*, and the statement mentions `Setting.which`. `Setting` is a structure that bundles a correctness relation with a registry of routes, and each route carries a procedure and a proof (`agree`) that the procedure is sound. Mentioning the setting therefore mentions everything needed to build and verify its two search procedures. The 639 split exactly as follows:

| layer | count | what it is | used by the argument? |
|---|---:|---|---|
| L0 reasoning | 0 (core `Eq.trans`/`Eq.symm`) | the proof's logic | yes, this is all of it |
| L1 top | 6 | `Setting.Functional`, `Setting.which`, the projections `Setting.Q/A/Correct`, `whichCorrect_functional` | as the statement |
| L2 meaning | 82 (9 modules) | the semantics that *define* the correct answer: `WhichCorrect`, `statusSem`, `Admissible`, `fsem`, `Inquiry.WhichHolds`, `Fml`/`Tm`/`Law`, `Input`/`Org`, `World`, `Verdict`/`Poss`/`Ans`, the higraph notions `fsem` mentions | no. It fixes *what* is claimed functional, but any table would do |
| L3 packaging | 551 (24 modules; 15 appear only here) | the registry inside `Setting.which`: the status route's soundness `whichStatus_agree` (328 first-reached), the reference route's soundness `whichReference_agree` (147), validation (22), procedures (22), ids, info and policy (32) | no |

Check: `closure(which_functional) = L1 ∪ closure(Setting.which)`, with `|closure(Setting.which)| = 633`, and `closure(whichCorrect_functional)` is exactly the 82 of L2, which lie inside it. All 24 modules appear because of L3. The 15 modules `Answer.Contract`, `Answer.Search`, `Answer.Setting`, `Chain`, `Frontier`, `Ground`, `Org`, `Pipeline`, `Reference.Ground`, `Reference.Search` and the five `Inquiry.Apparent/Basic/Closure/Locality/Schema` occur *only* in the packaging layer.

**Axioms.** `#print axioms` reports `propext, Classical.choice, Quot.sound` for `which_functional`. `Classical.choice` comes from the *meaning* layer, from `statusSem`'s `decide (∃ W, …)` under `Classical.propDecidable`, not from the argument. Evidence: the same report appears for the route-free `whichNoRoutes_functional`, and the version over an arbitrary `f` has no axioms.

**What this means for each reader.**
* *Teacher:* "The `which` answer is functional" is true **by definition**: the contract says the answer *is* a particular list. The content lies elsewhere. `whichStatus_agree` and `whichReference_agree` show that the procedures produce that list, and `whichCorrect_rejects_inapplicable` shows what the contract excludes.
* *Formalizer:* a statement about a bundled `Setting` value inherits the dependency closure of every proof field in the bundle. To make the closure reflect the argument, state the result on the relation (`∀ a s t, WhichCorrect a s → …`, which is `whichCorrect_functional`, with 82 dependencies), or generically (`setting_functional_of_graph`).
* *Archivist:* record `which_functional` as definitional, with dependencies "equality". Do not record it as resting on the relevance closure, the reference search, `Chain` or `Frontier`. Those are present only because they are mentioned.
* *Investigator using the result:* `Setting.answers_agree` turns `which_functional` into "any two policies that answer give the same answer". That consequence is exactly as strong as `WhichCorrect`'s definition. It tells you nothing about whether any route answers, or whether `statusSem` is the right status. For that, use the routes' agreement theorems and the account `Setting.Account.which`.

**Link to (a).** `Cascade.Chain.chain_sound` is in this closure at distance 10, by the path `Setting.which → whichRoutes → whichStatusRoute → whichStatus_agree → closureStatus_verdict → Inquiry.closureRun_sound → closureCore_sound → Input.ground2_iff_semantic → chain_equiv → chain_sound`. That is in L3: (b)'s theorem mentions (a)'s theorem but does not depend on it.

---

## Lean written, and its check

| file | contents | `lean_check` |
|---|---|---|
| `ce22/ChainHyp.lean` | `Unhypothesized`, `empty_instance`, `not_unhypothesized`, `fails_whenever`, `empty_ok_of_prev_bit`, `lastAcc`, `chain_sound_total` | **ok**, 0 errors, 0 warnings. Module axioms: `propext, Classical.choice, Quot.sound` (from imported Cascade/Mathlib; no `sorry`) |
| `ce22/WhichFunctional.lean` | `graph_functional`, `setting_functional_of_graph`, `which_functional'`, `whichCorrect_shape_functional`, `whichNoRoutes`, `whichNoRoutes_functional`, `#print axioms` lines | **ok**, 0 errors, 0 warnings. `graph_functional` and `whichCorrect_shape_functional`: no axioms. `whichNoRoutes_functional`, `which_functional'`, `Cascade.Answer.which_functional`: `propext, Classical.choice, Quot.sound` |

Check id `1f433835fa15463d9880a2001934dff9`, against foundation `1.0.1+lean4.36.0-1657eb89fad5eb75`. Fresh elaboration of these files; the foundation is a cached build.

## What I did not establish

* The partition rests on the reference index's notion of "mention". The per-branch counts in L3 are first-reached attributions, not exclusive dependencies.
* I did not inspect how `Cascade.Supplied.ground2_iff_semantic` discharges `gs ≠ []`.
* I did not check whether `chain_equiv` itself would fail for `gs = []`. The statement suggests it could, because `ansG P (bit (aux 0))` would read an unconstrained bit.
* No independent review and no case-bank draws. Both conclusions are provisional under the guidance's conclusion rule.
