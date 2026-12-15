# `Cascade.Reference.run_sound`: what it rests on, what rests on it, and how it sits among Cascade's other answering routes

Build: release 1.0.1, `1.0.1+lean4.36.0-1657eb89fad5eb75`. Every declaration named here was read from that build (`inspect_definition`, `source_read`, `trace_dependencies` index method, reported complete). New Lean is in `ce22/` in this workspace, and §9 gives its check results.

**Status of the claims.** Each theorem marked *(Lean, this workspace)* was freshly elaborated with no `sorry`. Everything else is reading and interpretation: provisional, not reviewed independently, and not tested against case-bank draws. Under Cascade's rule on conclusions, none of it is an accepted conclusion yet.

---

## 0. How to read this, and the schema of `structure.json`

Each reader can start in a different place:

* **Teacher**: start with §1, §2 and §3. §3 is a proof sketch you can teach from.
* **Formalizer**: go to §4 (what was proved here) and §8 (statements to prove).
* **Archivist**: go to §7 (how these findings relate to existing records) and §9 (provenance).
* **Application investigator**: go to §6 (how to use it and what it doesn't promise).

`ce22/structure.json` (schema id `ce22.dependency-structure/1`, compact JSON) has these keys:

| key | content |
|---|---|
| `schema` | id, description, and `edge_kinds` with the meaning of each edge label |
| `root` | the theorem: module, lines, statement, axioms, upstream count (460) and per-module counts, downstream count (192), and a caveat on reading downstream reach |
| `layers` | the six-layer upstream spine (§3), each with its key declarations and a note |
| `gates` | for each conjunct of the validation gates `checkWF` and `checkQ`: whether the proof uses it (§4) |
| `consumers` | the 11 direct users, each classified by how it uses `run_sound` (§5) |
| `routes` | Cascade's other answering procedures, whether each rests on `run_sound`, on the grounding bridge, and how many declarations it shares with `run_sound` (§6) |
| `edges` | labelled triples `[from, kind, to]` for the relations this account argues for (`uses`, `specializes`, `bridges`, `shares_kernel`, `duplicates`, `detours_through`) |
| `lean_results` | the theorems proved here, by file, with the check id |
| `open` | the statements in §8 (O1–O3) |
| `upstream_by_module` | module → names (leading `Cascade.` dropped). Lists 374 of 460 declarations; the 86 omitted are Lean-generated auxiliaries |
| `downstream_by_module` | module → full names of all 192 transitive users, sorted by distance |
| `upstream_all_note` | how to regenerate distances, `through` links and the omitted auxiliaries |

`ce22/validate_structure.py` checks the counts. It was run with `python_script`, exit 0, and reported 374 upstream and 192 downstream.

---

## 1. The statement

```lean
theorem Cascade.Reference.run_sound (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : run I (.polar q) budget = .verdict v) : v = semanticAnswer I q
```
(`LEAN/Cascade/Pipeline.lean` 628–648; axioms `propext`, `Classical.choice`, `Quot.sound`.)

In words: whatever input and question, and whatever state budget, **if the reference evaluator returns a verdict, that verdict is the declarative answer.** The theorem has no hypotheses. The evaluator's own gates do the filtering: on malformed input or an out-of-scope question it returns `unsupported`, and under a budget it may return `exhausted`. Neither is a verdict, so the theorem says nothing about them (`unsupported_ne_verdict`, `exhausted_ne_verdict`).

The two sides:

* `semanticAnswer I q := Verdict.ofPoss (possSem I q)` (`Cascade.Semantics`) is noncomputable and classical. An answer `a ∈ {yes, no, inapplicable}` is *possible* when some admissible world `W` gives it (`PossibleAns I q a := ∃ W, Admissible I W ∧ answerOf I q W = a`). `Verdict.ofPoss` classifies the set of possible answers:
  * no possible answer → `noAdmissible`;
  * exactly one → `determined a`;
  * more than one → `underdetermined p`.

  `Admissible I W` collects four conditions:
  * each description's referent is among its candidates;
  * referents exist;
  * constraints hold under `fsem`;
  * reports hold under their source's policy.
* `Reference.run` (same module) is executable. It validates, grounds the question into Boolean/finite-domain constraints, chooses a variable order, solves with an exact frontier dynamic program, and classifies the possible values of the answer variable.

Its siblings in the same module:
* `run_complete`: no budget plus validated input gives some verdict.
* `run_eq_semanticAnswer`: this is "THE CENTRAL END-TO-END THEOREM", run's verdict equals `semanticAnswer I q`. It is proved *from* `run_sound` and `run_complete`.
* `run_budget_cases`: under any budget, the outcome is the verdict or `exhausted`.
* `run_which`, `run_malformed`, `run_outOfScope` and their `_reason` forms: the refusal cases.

---

## 2. Three findings

1. **Of all the validation, the proof uses one thing: the organisation's higraph is acyclic.** It doesn't use the question's scope check `checkQ`. Of `checkWF` it uses only `Org.wellFormed ⇒ acyclicCheck`, not the candidate-table, report or constraint/law-scope conjuncts.
   * I proved the factored form *(Lean, this workspace)*: `runPolar_sound_of_acyclic` (any question, any budget, acyclicity only) and `runPolar_none_eq` (unbudgeted exactness, acyclicity only).
   * I then re-derived `run_sound` from it (`run_sound'`).
   * So the out-of-scope refusal is **policy, not a soundness requirement** (`outOfScope_is_policy`). The gates protect the *adequacy of the specification*: out of scope, `semanticAnswer` returns verdicts manufactured by representation conventions (record `e78cqmnj`). They don't protect *the agreement of procedure and specification*, which holds regardless.
2. **`run_sound` is a thin wrapper over a kernel it shares with routes that don't cite it.**
   * The mathematical content sits in two lemmas:
     * `Input.ground2_iff_semantic`: ground solutions with `ans = a` ⇔ `PossibleAns I q a`.
     * `Frontier.Problem.run_output`: the solver's final states are exactly the output projections of all consistent assignments.
   * The relevance-closure route (`Inquiry.closureRunW_sound`) never mentions `run_sound`. Even so, it shares **424 of `run_sound`'s 460** upstream declarations, including both kernel lemmas.
   * So `Cascade.Answer.Polar`'s claim that "no agreement theorem uses another" is literally true but should not be read as *independent evidence*. Four of the seven polar routes stand or fall with one grounding bridge and one solver theorem: reference, mentioned, separated and closure. Only the free-family routes have separate arguments. I traced `oneDescriptionRoute`, which shares only the semantic and organisation layers.
3. **Cascade has two reference evaluators, proved sound separately.**
   * The two:
     * `Reference.run`, over an `Input`, in `Cascade.Pipeline`.
     * `Supplied.run`, over an `InputA` plus a `Decider` for the structural atoms, in `Cascade.Reference.Evaluator`.
   * The grounding code is duplicated: `existG`, `reportG`, `constraintsG`, `gdom`, …
   * `Supplied` is already factored the way finding 1 suggests: `Supplied.runPolar_sound` needs no gate.
   * The bridge is in the library: `Organization.Atoms.semanticAnswer_eq` (unconditional) and `Org.decider_decides` (acyclic). With it I proved *(Lean, this workspace)*:
     * `supplied_org_sound`: a second, independent derivation of soundness for the organisation's own decider.
     * `run_eq_supplied_org_none`: the two evaluators agree on validated input without a budget.
   * They are not definitionally equal (`rfl` fails; see `ce22/Probe.lean`). Outcome equality under a budget is open (O2).

---

## 3. Upstream: what `run_sound` rests on (teachable proof sketch)

The trace reaches 460 Cascade declarations in 14 modules:

| module | count |
|---|---|
| `Reference.Ground` | 76 |
| `Frontier` | 66 |
| `Syntax.Core` | 58 |
| `Pipeline` | 42 |
| `Verdict` | 42 |
| `FinHigraph` | 35 |
| `Reference.Search` | 33 |
| `FinHigraph.Meaning` | 29 |
| `Chain` | 16 |
| `Syntax` | 15 |
| `Ground` | 14 |
| `Semantics` | 13 |
| `Org` | 13 |
| `Reference` | 8 |

Beyond Cascade it reaches 632 external constants (Lean core and Mathlib). The shape is six layers.

**L0, the specification** (`Cascade.Semantics`, `Cascade.Verdict`):
* `fsem` is the meaning of a formula in a world. It reads organisational atoms through declarative relations (`ConstituentOf` via `ReflTransGen`, `OrdMeans`, `Walk`), not through executable code.
* `Admissible`, `answerOf`, `PossibleAns`, `possSem` and `semanticAnswer` build on it.
* `possSem_has` (`(possSem I q).has a ↔ PossibleAns I q a`) is the only L0 lemma the proof needs.
* `fsem` is total. An unbound term variable `.v k` evaluates to description `0` (`Tm.eval`), and a law call out of range is `False`. Remember these conventions for §4.

**L1, organisation semantics** (`Cascade.Org`, `Cascade.FinHigraph*`):
* `Org.mem_constSet`, `Org.memAtom_iff`, `Org.compMember_iff` and `Org.mem_reachSet` say the executable organisation queries compute the declarative relations.
* **Each needs `acyclicCheck`**, through ranks: `rankOK_of_check`, `rank_lt_of_subPlus`. This is where the one used hypothesis enters.

**L2, grounding** (`Cascade.Ground`, `Cascade.Reference.Ground`, `Cascade.Pipeline`, `Cascade.Chain`):
* `compile_correct`: for an acyclic organisation and any in-domain assignment `w`, `(compile I L env φ).eval w = true ↔ fsem I (decode w) L env φ`, **for every formula φ**. There is no scope hypothesis; out-of-range blobs and laws compile to `ff` and match `fsem`'s conventions.
* `reportG_correct`, `existList_correct` and `ansG_correct` do the same for reports, existence and the answer constraint.
* `ground_iff_semantic` assembles these into the bridge:
  `(∃ w in-domain on vs, all constraintsG hold, w ans = a.code) ↔ PossibleAns I q a`.
  It uses `normalize` to force undeclared descriptions to "non-denoting" and `encode`/`decode` for the converse.
* `ground2_iff_semantic` carries the bridge to the *solved* constraint list `constraintsG2`. In it, a top-level qualified quantifier becomes an accumulator chain of auxiliary variables (`chain_equiv`, `body_eval`, `parts_filter`).

**L3, the solver** (`Cascade.Frontier`, `Cascade.Reference.Search`):
* `Frontier.Problem.run` processes variables in a given order, keeping a frontier of still-needed variables and the list `S` of their value vectors.
* The invariant `Inv` (`loop_inv`): `s ∈ S` iff `s` is the frontier projection of an assignment that is in-domain on the processed prefix and satisfies every constraint lying within it.
* `run_spec` gives this at the end. `run_output` reads one output variable off the final states, and `possOf_has` turns that into a possible-answer set.
* Correctness holds for **any** `pos`/`lastPos` meeting `PosOK`: no duplicates, coverage, positions, last-use bounds.

**L4, orderings** (`Cascade.Reference.Search`):
* The fast ordering (`chooseOrder`, built on hash maps) is not trusted. It is *checked* at run time by `fastOK`, and `posOK_of_fastOK` turns a passed check into `PosOK`.
* On failure, a fallback ordering (`dedup` of all variables, `slowPos`, `slowLast`) is *proved* `PosOK` (`posOK_slow`).
* The width estimate `estWidth` is a heuristic and never enters a proof.

**L5, assembly** (`Cascade.Pipeline`):
* `runPolar_ordering`: for any ordering with `PosOK` and coverage, a `done` run's classified states equal `semanticAnswer`. It combines L2 and L3 and compares three Booleans.
* `run_sound` itself unfolds `run` and splits:
  * malformed → `unsupported`, so the hypothesis is false;
  * out of scope → likewise;
  * in scope → split on `fastOK`, and in either branch `finishRun_fst_verdict` extracts the `done` result before `runPolar_ordering` applies.
* The budget is irrelevant: a budget only produces `exhausted`, which `finishRun` never reports as a verdict.

The full chain: `run_sound → runPolar_ordering → {ground2_iff_semantic → ground_iff_semantic → compile_correct → Org.*_iff → FinHigraph rank lemmas} ∪ {possOf_has → run_output → run_spec → loop_inv → inv_step} ∪ {posOK_of_fastOK | posOK_slow}`, plus `checkWF_acyclic → Org.acyclic_of_wellFormed`.

---

## 4. What the hypotheses actually do (new Lean)

`ce22/RunSoundCore.lean` *(Lean, this workspace; 7 declarations; axioms `propext`, `Classical.choice`, `Quot.sound`)*:

| theorem | statement (abridged) | meaning |
|---|---|---|
| `Cascade.CE22.runPolar_sound_of_acyclic` | `acyclicCheck → (runPolar I q b).1 = .verdict v → v = semanticAnswer I q` | soundness of the search stage, for **every** question and budget, with no scope or well-formedness check |
| `runPolar_none_complete` | `∃ v, (runPolar I q none).1 = .verdict v` | the unbudgeted search stage always returns a verdict (no hypothesis) |
| `runPolar_none_eq` | `acyclicCheck → (runPolar I q none).1 = .verdict (semanticAnswer I q)` | exactness of the search stage under acyclicity alone |
| `run_sound'` | the statement of `run_sound` | re-derived from the factored lemma: factoring loses nothing |
| `outOfScope_is_policy` | `checkWF → checkQ q = false → (∃ r, run … = .unsupported r) ∧ (runPolar I q none).1 = .verdict (semanticAnswer I q)` | the evaluator declines a question whose declarative answer exists and which its own search computes correctly |
| `run_eq_semanticAnswer_iff` | validated: `run … none = .verdict v ↔ v = semanticAnswer I q` | both directions in one statement, convenient for users |
| `runPolar_sound_of_checkWF` | `checkWF → (runPolar I q b).1 = .verdict v → v = semanticAnswer I q` | the form needed by the four callers in §5 that currently detour through `checkQ` |

**Interpretation, and my disagreement with a reading in the research memory.**
* Record `mddw8rc3` says the evaluator "returns the semantic verdict only inside its scope checks".
* Record `e78cqmnj` (an experimental version, on the `Supplied` variant) says the end-to-end theorems are conditioned on `checkWF`/`checkQ` "because, outside them, the classical semantics would report verdicts produced by representation conventions".

The second record's reason is correct. Its placement is not:
* Soundness has no such condition.
* The search stage is exact outside the checks too. It is exactly as right as the specification, conventions included.

So what the gates buy is that the specification is *meaningful* where an answer is given. Without them, an unbound variable means description 0 and an unsupplied law in a constraint certifies inconsistency. **Correctness of the procedure doesn't need them.** The practical consequences:
* A route that validates differently, or not at all, inherits soundness with respect to `semanticAnswer` for free. That is how `closureRoute` can take acyclicity as its whole class test.
* An argument that a route is "safe because gated" is arguing about adequacy, not soundness.

Two conjuncts of `checkWF` are still unexplained: the candidate-table length and the reports' descriptions. Neither the proof nor the adequacy story in `e78cqmnj` uses them. I haven't determined what they protect. I guess that `cands.length == nDesc` keeps `candOf` on undeclared descriptions at `[none]`, but this is unverified.

---

## 5. Downstream: what rests on `run_sound`

There are 11 direct users. The 192 transitive users sit in 33 modules; the largest are:

| module | users |
|---|---|
| `Cascade.Ask` | 59 |
| `Cascade.Answer.Polar` | 21 |
| `Cascade.Answer.Coverage` | 10 |
| `Cascade.Answer.Which` | 9 |
| `Cascade.Examples.Inference` | 9 |
| `Cascade.Answer.Request` | 8 |
| `Cascade.AskScoped` | 8 |
| `Audit` | 7 |

**Read downstream reach carefully.** It counts compiled reference, not logical necessity. Every `Cascade.ask_*` theorem reaches `run_sound` because the registry value `polarRoutes p` contains `referenceRoute`, whose `agree` field is `reference_agree`. When a question is answered by another route, the verdict's correctness rests on that route's agreement theorem.

The direct users fall into five **modes of use**:

1. **Direct, same input and question.**
   * `run_eq_semanticAnswer`, `run_budget_cases`: the same module.
   * `Answer.reference_agree`: the reference route of `ask`, via `runWStats_verdict`, which says a counted-work allowance only adds stops.
   * `Inquiry.inspect_verdict_sound`: uses `run_sound` only on the branches where the gates fail, where it holds vacuously.
   * Through `run_eq_semanticAnswer`, the **preprocessing pipelines** depend at distance 2: `Prep.prepare_then_run`, `Reduce.prepareR_then_run`, `Ops.prepareRS_then_run`, `Combined.Public.*`, `Cascade.Reference.run_ext_eq`, `Form.Joint.core_bridge_run` and `Organization.Supplier.runTable_tabulate`. Each transforms the input, shows the semantic answer unchanged, and then calls the evaluator.
2. **Transformed input, then transfer.** `Answer.mentioned_agree` runs the evaluator on `mentionView` (only the mentioned descriptions) after a global guard. It transfers the answer back by `semanticAnswer_mentionView`.
3. **Consistency oracle.** `Inquiry.local_eq_semanticAnswer` applies `run_sound` to the fixed question `guardQ` to learn whether *any* admissible world exists, then answers the real question on a separated component. Here `run_sound` certifies satisfiability, not the user's answer.
4. **Encoding other question kinds as polar questions.** `Reference.run` refuses `which` questions outright (`run_which`), yet `which` questions are answered through it:
   * `Inquiry.whichStatus_sound` and `Answer.status_verdict_eq` ask, for each description `x`, the polar question `whichQ I x` on the extended input `withWhich I κ p`.
   * `Inquiry.whichFamily_correct` asks `exactQ I S` for each subset `S` of a candidate list.
   * `Alternatives.runF_sound` runs once per listed organisation and combines the verdicts.
5. **Detour.** Four users want soundness of `runPolar`, not of `run`: `Inquiry.polarSolver_sound`, `Inquiry.whichStatus_sound`, `Answer.status_verdict_eq` and `Inquiry.whichFamily_correct`. Each first proves `run = runPolar` (`Inquiry.run_eq_runPolar`), which needs `checkQ` of the encoded question (`checkQ_whichQ`, `checkQ_exactQ`), and then applies `run_sound`. `runPolar_sound_of_checkWF` (§4) removes the need for those `checkQ` lemmas in these proofs.

---

## 6. Other routes to the same answers, and how to use this mathematics

**The polar registry of `Cascade.ask`** (`Cascade.Answer.polarRoutes`, in precedence order; all target `PolarCorrect a v := v = semanticAnswer a.I a.q`):

| route | rests on `run_sound`? | rests on the grounding bridge and solver? | shared upstream with `run_sound` |
|---|---|---|---|
| `oneDescriptionRoute` | no | no (own argument `semanticAnswer_oneDescription`, global guard) | 176 of its 238 (semantics, organisation, datatypes) |
| `unaryQuantifierRoute` | no | not traced | — |
| `qualifiedRoute` | no | not traced | — |
| `mentionedRoute` | yes (mode 2) | yes | ⊇ all |
| `separatedRoute` (only if the policy asks) | yes (mode 3) | yes | ⊇ all |
| `closureRoute` | no | **yes** (`closureRunW_sound`) | 424 of 460 |
| `referenceRoute` (only if `fallback`) | yes (mode 1) | yes | all |

Since `PolarCorrect` is functional, the order changes which route answers and what it costs, never the answer. The registry is a **cost** structure over a *shared* correctness kernel, not a set of independent certifications. If you doubt `fsem` (the specification), route agreement gives no evidence either way: every route is proved against the same `semanticAnswer`.

**The parallel evaluator `Supplied.run`.** This is the reference evaluator for inputs whose structural atoms come from a certified `Decider` (atom tables, varying suppliers). For an `Input`, take the decider `I.org.decider`; its supplier is `I.org.atoms`, and `Organization.Atoms.semanticAnswer_eq` identifies the two specifications. §2.3 gives what follows. Over an incidence table, `Organization.Supplier.runTable_tabulate` already equates the two evaluators' unbudgeted outcomes on validated input.

**For an application.**
* To answer polar questions about your own organisation and evidence, call `Cascade.ask` (route chosen for cost). Call `Reference.run` only when you want the reference behaviour itself, as a diagnostic or standard.
* What you may rely on:
  * any verdict is `semanticAnswer` (`run_sound`, or `ask_sound_polar`);
  * without a budget, validated input always gets the verdict (`run_eq_semanticAnswer`);
  * with a budget, you get the verdict or `exhausted`, never a wrong verdict (`run_budget_cases`).
* If you validate inputs yourself or build a new route, use `runPolar_sound_of_acyclic` / `runPolar_none_eq`. Acyclicity of the organisation is the only obligation. You are then responsible for the adequacy of `semanticAnswer` on your questions: outside `checkQ`, verdicts follow `fsem`'s conventions (`e78cqmnj`).
* Not promised:
  * **cost**: the budget counts frontier states per variable step and bounds nothing else (see the module doc of `Cascade.Pipeline`);
  * any answer to a `which` question from `run` itself; use the `Inquiry.Which` encodings or `ask`;
  * anything about `unsupported` or `exhausted` beyond "not a verdict".
* `semanticAnswer` is defined over all admissible worlds, which are arbitrary functions. "Determined" means certain given the input's closed candidate lists and constraints, nothing more.

---

## 7. For the archivist: relations to existing records (nothing was written)

* **Refines `mddw8rc3`** ("returns the semantic verdict only inside its scope checks"). Exactness is conditioned on the checks, but soundness is not, and the search stage is exact under acyclicity alone. Evidence: `Cascade.CE22.runPolar_none_eq`, `outOfScope_is_policy`.
* **Relates to `e78cqmnj`** (out-of-scope inputs answered by convention). It supplies the missing half: the gates guard adequacy, not agreement. Note that `e78cqmnj` is an experimental version stated for `Supplied`; I checked the `Input` side on 1.0.1.
* **A candidate opportunity:** retire the duplicate grounding of `Reference.run` by proving O2 below; `Reference.run_sound` then follows from `Supplied.run_sound`. It relates to `be9bz9t5` and `cmzs5t57`, which already put the core setting at "the organisation's supplier". It also relates to `bc8kc7tv`, on stating per-setting soundness as generic theorem plus named ingredient.
* **A candidate caution** on the docstring of `Cascade.Answer.Polar` ("no agreement theorem uses another"): it is true of agreement theorems but not of their foundations. Evidence: the shared-upstream counts in §6.
* **Records consulted:** `research_on("reference evaluator soundness run_sound")`, then `research_get` on `mddw8rc3` and `e78cqmnj`. No record cites `Cascade.Reference.run_sound` exactly; `inspect_definition` reported count 0.

---

## 8. For the formalizer: statements left open

* **O1 (necessity of acyclicity).** Decide `∃ I q v, I.org.H.acyclicCheck = false ∧ (Reference.runPolar I q none).1 = .verdict v ∧ v ≠ semanticAnswer I q`, or prove soundness without it.
  * This is the only hypothesis left. `fsem` is meaningful on cyclic organisations (`ReflTransGen`); the executable `Org.constSet`/`memAtom`/`reachSet` are proved correct only under the rank check.
  * A counterexample needs a cyclic `Org` on which some atom query disagrees with its declarative relation, plus a question reading that atom. Start from `Cascade.Org.mem_constSet`'s proof to see where ranks are used.
* **O2 (one evaluator).** `∀ I Q b, I.org.wellFormed = true → Reference.run I Q b = Supplied.run I.toA I.org.decider Q b`.
  * The `wellFormed` hypothesis is needed because `Input.checkWF = org.wellFormed && Supplied.checkWF …` (`Organization.Supplier.checkWF_eq`).
  * It is not `rfl` (`ce22/Probe.lean`).
  * The likely route: show `Cascade.compile I = Supplied.compile I.toA I.org.decider` pointwise as ground formulas. Equality of `G` terms, not just evaluation, is needed so that the orderings and frontier runs coincide. Then `constraintsG2`, `allVars2` and `chooseOrder` agree.
  * If only evaluation-equivalence holds, the weaker target is equality of `Outcome` up to the `exhausted` index. That probably fails, since step counts depend on the term shapes.
* **O3 (name the kernel).** State and prove a generic lemma: any procedure returning `Verdict.ofPoss P`, where `P.has a ↔ ∃ w in-domain satisfying (I.problemWith2 q vs).cs with w ans = a.code`, returns `semanticAnswer I q` (acyclic organisation, coverage of `allVars2`).
  * `runPolar_ordering` is an instance, and `closureRunW_sound` probably factors through it too.
  * This would make the shared foundation explicit, and route-independence claims checkable.

---

## 9. Lean written, and its check

All three files sit in workspace `ce22-c1b089` on build `1.0.1+lean4.36.0-1657eb89fad5eb75`. `lean_check` run `5397a68ab31f43d19945e90706d694ac` came back `ok: true`; each file is a fresh elaboration with no `sorry`.

| file | declarations | axioms | result |
|---|---|---|---|
| `ce22/RunSoundCore.lean` | 7 | `propext`, `Classical.choice`, `Quot.sound` | ok |
| `ce22/TwoEvaluators.lean` | 2 (`supplied_org_sound`, `run_eq_supplied_org_none`) | `propext`, `Classical.choice`, `Quot.sound` | ok |
| `ce22/Probe.lean` | 0 new (one `example` restating `checkWF_eq`) | none | ok |

`ce22/Probe.lean` records a failed probe in a comment: `Reference.run I Q b = Supplied.run I.toA I.org.decider Q b := by rfl` fails with "not definitionally equal" (check `8f4b69a1735541418c7d735d143b6d17`). The failure is the finding.

---

## 10. What I could not establish

* Whether acyclicity is necessary (O1).
* Outcome equality of the two evaluators under a budget or for all well-formed inputs (O2).
* The detailed foundations of `unaryQuantifierRoute` and `qualifiedRoute`. Their declared agreement theorems don't use `run_sound` (they are absent from its users), but I didn't trace what they share with the grounding kernel.
* What the `cands.length` and report-description conjuncts of `checkWF` protect (§4).
* Whether `Inquiry.closureRunW_sound` literally factors through a lemma like O3. I only showed that it shares the kernel declarations.
* No case-bank draws or independent review were made. The interpretive claims in §2, §4 and §6 are provisional.

## Provenance

* Tools: `inspect_definition`, `source_read` (`Pipeline.lean`, `Semantics.lean`, `Reference/Search.lean`, `Frontier.lean`, `Answer/Polar.lean`, `Reference/Evaluator.lean`), `trace_dependencies` (uses/used_by, transitive, index method, complete), `search_theorems`, `research_on`, `research_get`, `lean_check`.
* Participant `investigator-4`, commission CE-22.
* Nothing was written to the research memory, library or case bank. Nothing was published.
