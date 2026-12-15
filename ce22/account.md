# The dependency structure of `Cascade.Reference.run_sound` (release 1.0.1)

Build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Every claim below is tagged by how it was obtained:
**[index]** means a compiled-reference trace (`trace_dependencies`, served index of this build);
**[read]** means read from proof or definition text; **[proved]** means proved in this workspace with
`lean_check` ok; **[argued]** means my interpretation. "Uses" always means compiled reference,
not import.

## 0. How to read `structure.json`

`ce22/structure.json` (schema `ce22-structure/1`) contains:

- `layers`: the seven strata used below (L0–L5, plus G for the generic twin).
- `nodes`: one per declaration, with `id` (the full Lean name), `kind`, `layer`, `module` and, where
  useful, `statement`/`summary`, `hypotheses`, `sole_user` and `pattern` (how a user consumes
  `run_sound`). Nodes with `"new": true` are this workspace's Lean (namespace `CE22`).
- `edges`: `{from, to, kind, source}`. `from` *uses* `to`. `kind` is one of `proof-uses`,
  `statement-uses` or `equal-as-functions`. `source` is `index`, `read` or `ce22`, as above.
- `counts`: sizes of the transitive traces.
- `hypothesis_audit`: which gate hypotheses soundness actually consumes.
- `findings`: F1–F3, which correspond to §6 here.

The architect's route comparison is in `ce22/architect/routes.md`. It keeps extracted edges
(E1–E28) apart from interpreted edges (I1–I6).

## 1. The statement

```lean
theorem Cascade.Reference.run_sound (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : run I (.polar q) budget = .verdict v) : v = semanticAnswer I q
```
(`Cascade/Pipeline.lean:628`; axioms `propext`, `Classical.choice`, `Quot.sound`.)

In words: whatever the budget, if the public reference evaluator gives a polar question a *verdict*,
that verdict is the declarative one. It promises nothing when the evaluator refuses (`unsupported`)
or runs out of budget (`exhausted`). Those are separate constructors of `Outcome`
(`unsupported_ne_verdict`, `exhausted_ne_verdict`).

**The two sides.**

- `semanticAnswer I q` (`Cascade/Semantics.lean`) is classical and involves no procedure.
  `PossibleAns I q a := ∃ W, Admissible I W ∧ answerOf I q W = a`. `possSem` packages
  the three answers `yes`/`no`/`inapplicable` as three Booleans by `decide`, and `Verdict.ofPoss`
  classifies them: no answer possible gives `noAdmissible`, exactly one gives `determined a`, and
  two or more give `underdetermined p`.
- `Reference.run` is executable. It is the first component of `runStats`:
  - a `which` question gives `unsupported`;
  - a polar question on an input with `¬checkWF` gives `malformed`;
  - with `¬checkQ q` it gives `outOfScope`;
  - otherwise it calls `runPolar I q budget`.

## 2. What it rests on (downward)

The transitive trace reaches 460 Cascade constants in 14 modules **[index]**. Without the
generated auxiliaries, the theorem skeleton is as follows (distance in brackets):

```
run_sound
├─ checkWF_acyclic [1]  ── checkWF → org.wellFormed → H.acyclicCheck (Org.acyclic_of_wellFormed)
├─ finishRun_fst_verdict [1] ── a verdict came from a `done F S …` search, classified ofPoss(possOf F S)
├─ ordering obligations [1]: fastOK_cover, posOK_of_fastOK, allVars2_cover   (checked fast order)
│                            posOK_slow, List.nodup_dedup/mem_dedup           (proved fallback order)
└─ runPolar_ordering [1]  ── for ONE ordering: done search ⇒ ofPoss(possOf F S) = semanticAnswer
     ├─ possOf_has [2] → Frontier.Problem.run_output [3] → run_spec [4] → loop_inv/inv_step… [5–8]
     │      "search output values = values of `.ans` over all in-domain ground solutions"
     ├─ Input.ground2_iff_semantic [2]
     │      "ground solutions of constraintsG2 with ans=a.code ⇔ PossibleAns I q a"
     │   ├─ chain_equiv [3] (accumulator-chain form of a top-level some/all quantifier)
     │   └─ Input.ground_iff_semantic [3]
     │        ├─ compile_correct [4]  (needs acyclicCheck) → Org.memAtom_iff, mem_constSet,
     │        │      compMember_iff, mem_reachSet [5] → FinHigraph rank/descendant lemmas [6–10]
     │        ├─ existList_correct, reportG_correct, ansG_correct [4]
     │        └─ normalize / normalize_agree [4]  (undeclared descriptions forced non-denoting)
     └─ possSem_has [2]
```

The proof composes three independent exactness results:

1. **Grounding is exact** (L1): `compile_correct`, lifted to the whole ground problem
   (`ground_iff_semantic`) and to its chained form (`ground2_iff_semantic`).
2. **Search is exact** (L2): `run_output` holds for *any* problem and *any* position function
   satisfying `PosOK`. It is generic frontier-search mathematics that knows nothing of Cascade's
   semantics.
3. **The ordering is admissible** (L3). The heuristic `chooseOrder` is never trusted. `fastOK`
   checks it, and on failure a proved fallback ordering is used. `run_sound` therefore calls
   `runPolar_ordering` twice, once per branch, with different `PosOK` witnesses **[read]**.

`runPolar_ordering` glues the results: the possible answers read off the search are the possible
answers of the semantics, so both classify to the same `Verdict`.

**Only one semantic hypothesis enters: organisational acyclicity.** It is needed because
`compile_correct` reads the four organisational atoms (`constituent`, `member`, `inComponent`,
`reaches`) through the *executable* relations (`constSet`, `memAtom`, `compMember`, `reachSet`).
Those relations agree with the declarative ones (`ConstituentOf`, `OrdMeans`, `Walk`) only on
acyclic higraphs **[read]**.

## 3. What rests on it (upward)

The theorem has 192 transitive users at distances 1–8 **[index]** and 11 direct users. By how they
*consume* it **[read/argued]**:

| pattern | direct users | what they do |
|---|---|---|
| packaging | `run_eq_semanticAnswer` (with `run_complete`), `run_budget_cases` (Pipeline); `Inquiry.polarSolver_sound` | restate it as an equality, as a case split, or as an instance of the `Inquiry.Solver.Sound` schema |
| route registration | `Answer.reference_agree` | registers the reference evaluator as one `PolarCorrect` route |
| composition | `Alternatives.runF_sound` (one run per listed organisation, then join possible-answer sets); `Answer.mentioned_agree` (run on `mentionView`, then `semanticAnswer_mentionView`); `Inquiry.inspect_verdict_sound`; `Answer.status_verdict_eq` | call the evaluator on a *derived* input and transport the result |
| reduction | `Inquiry.whichStatus_sound`, `Inquiry.whichFamily_correct` | reduce membership of `x` in a `which` answer to a polar question `whichQ I x` on `withWhich I κ p` |
| oracle | `Inquiry.local_eq_semanticAnswer` | runs the evaluator on the *guard* question `guardQ` only, to decide whether any admissible world exists; the actual answer comes from a separate local search |

At distance 2 the users widen to `Prep.prepare_then_run(_budget)`, `Reduce.prepareR_then_run`,
`Reduce.assessR_sound`, `Ops.prepareRS_then_run`, `Organization.Supplier.runTable_tabulate`,
`Form.Joint.core_bridge_run`, `Cascade.Reference.run_ext_eq`, `Cascade.inquire_verdict_sound` and nine
`Cascade.Examples.Inference.*_run` examples. At distances 5–7 they reach the public entry
(`Cascade.ask_sound_polar`, `askWith_sound_*`, `ask_*`) and the audit tables (`Audit.agreementTheorems`).
The edges at distance 3 and beyond are mostly *registry* edges: route lists and settings mention a
theorem, but no mathematical argument passes through it.

## 4. The two layers inside `run`: gate and core

Read together, the statement and the proof show that `run` is a gate followed by a core, and that
the core carries all the mathematics. I proved this **[proved, `ce22/RunSoundCore.lean`]**:

| declaration | statement |
|---|---|
| `CE22.run_polar_verdict_iff` | `run I (.polar q) b = .verdict v ↔ checkWF ∧ checkQ q ∧ (runPolar I q b).1 = .verdict v` |
| `CE22.runPolar_sound_of_acyclic` | `I.org.H.acyclicCheck → (runPolar I q b).1 = .verdict v → v = semanticAnswer I q` |
| `CE22.runPolar_none_verdict` | `∃ v, (runPolar I q none).1 = .verdict v` (no hypotheses) |
| `CE22.runPolar_eq_of_acyclic` | `acyclicCheck → (runPolar I q none).1 = .verdict (semanticAnswer I q)` |
| `CE22.run_sound'` | `run_sound`, re-derived as gate then core |
| `CE22.outOfScope_core_exact` | `checkWF ∧ checkQ q = false →` `run` declines **and** `runPolar` still returns `semanticAnswer` |

**Consequence.** Neither soundness nor unbudgeted exactness of the evaluator uses `checkQ`, or any
conjunct of `checkWF` other than the acyclicity it implies. Those checks are *policy*: they make the
evaluator refuse questions whose declarative meaning is an artefact. Example: an unbound variable
`Tm.v k` evaluates to description `0` by `List.getD … 0`, and an out-of-range blob makes an atom
`False`. Correctness does not require them. The module doc says only that "neither `checkWF` nor the
polar restriction mentions answers or the procedure", which is weaker. Research card `be9bz9t5`
says "returns exactly the semantic verdict *inside its checks*". That is true, but it suggests the
checks are needed for exactness, and only acyclicity is.

**Practical cost today.** Three Inquiry users (`polarSolver_sound`, `local_eq_semanticAnswer`,
`whichStatus_sound`) hold a statement about `runPolar`. To apply `run_sound` they detour through
`Inquiry.run_eq_runPolar`, which forces them to discharge `checkQ` (`checkQ_guard`, `checkQ_whichQ`)
and full `checkWF` on derived inputs (`checkWF_withWhich`). With `runPolar_sound_of_acyclic` those
obligations shrink to acyclicity of the derived input's organisation **[argued]**. I did not rewrite
those proofs.

## 5. Other routes to the same questions

The architect's comparison is in `ce22/architect/routes.md`; I checked its central claims against
the traces above.

**(a) The generic twin: same procedure, duplicate proof.** `Cascade.Supplied.runPolar`
(`Reference/Evaluator.lean`) is the same pipeline parameterised by a `Decider` for the four atom
kinds. `Cascade.Supplied.runPolar_sound` has, line for line, the same proof as `run_sound`'s inner
part, running through generic copies of the bridge (`Supplied.compile_correct`,
`Supplied.ground2_iff_semantic`, `Supplied.runPolar_ordering`) **[read/index]**.
`Organization.Supplier.runPolar_eq` shows that the higraph `Reference.runPolar` *equals*
`Supplied.runPolar I.toA I.org.decider` for every budget. `Org.decider_decides` shows that this
decider decides `I.org.atoms` on acyclic organisations, and `Organization.Atoms.semanticAnswer_eq`
identifies the two semantics. The release uses these to re-derive only the *unbudgeted equality*
(`run_eq_semanticAnswer_generic`).

I re-derived the *budgeted soundness* the same way **[proved, `ce22/RunSoundGeneric.lean`]**:
`CE22.runPolar_sound_generic` and `CE22.run_sound_generic`. They use none of `compile_correct`,
`ground_iff_semantic`, `ground2_iff_semantic` or `runPolar_ordering`. `semanticAnswer_eq`'s
transitive trace is free of them **[index]**. In the release, `compile_correct` has exactly one
user (`ground_iff_semantic`) and `runPolar_ordering` has exactly one user (`run_sound`)
**[index]**. **The higraph-specific correctness chain under `run_sound` is therefore redundant.**
This is the budgeted base case of opportunity card `bc8kc7tv`, which asks for each per-setting
soundness theorem as "generic theorem + named ingredient". Here the ingredients are `runPolar_eq`
and `decider_decides`.

There is a reorganisation obstacle **[read]**. `Organization.Supplier` imports `Cascade.Alternatives`,
which consumes `run_sound`. To make the generic proof *the* proof, `runPolar_eq` and its
`*_eq` lemmas would have to move below `Cascade.Alternatives` in the import order. The `Supplier`
lemmas need only `Pipeline`, `Reference.Evaluator` and `Organization.Atoms`, so this looks feasible.
I have not attempted it.

**(b) The closure route: different procedure, shared bridge.** `Inquiry.closureRun_sound`
(sound at any budget) and `closureRun_complete` take `acyclicCheck` as a caller hypothesis. They
reuse `ground2_iff_semantic`, `compile_correct` and `run_output` but not `run_sound`. They diverge
after the bridge: certified fixing (`reduce_iff`), then `sol_split` into two blocks, each searched
separately. `Answer.preparedClosureRun_sound` layers `Prep.prepare_fidelity` on top. The architect
found that `closureCore_sound` (per block) and `runPolar_ordering` both instantiate by hand the same
missing lemma: "for a variable list covering the constraints, frontier `possOf` = `possSem`"
**[argued]**.

**(c) Closed-form and listed routes: no shared proof.** `Cascade.semanticAnswer_of_exact` and
`semanticAnswer_listedEval` (under `AnswerExact`) enumerate listed worlds and use no search.
`Answer.oneDescription_agree`, `unaryQuantifier_agree` and `qualified_agree` each prove agreement
on a syntactic class by a closed form. `Correspondence.Incomplete.semanticAnswer_eq_ofField` holds
by unfolding.

**Is the reference the standard?** In the formal sense it is not. In `Cascade.Answer.Polar` the
standard is `PolarCorrect a v := v = semanticAnswer a.I a.q`, and every route proves its own
agreement theorem against it. `referenceRoute` is registered only as a *fallback*, and only under a
policy with `fallback` set. The strict policy has none (`polar_strict_directed`). Routes agree with
one another only through `polarCorrect_functional` **[read, architect]**. The Pipeline module doc
("the standard against which every question-directed route is checked") describes intent, not the
proof architecture: no route's correctness is proved *from* the reference. Two Polar routes do
depend on `run_sound`: `reference_agree` and `mentioned_agree`.

## 6. Findings

- **F1 — the gate is policy, the core is mathematics.** `run_sound` = gate (`checkWF`, `checkQ`)
  followed by core (`runPolar`). Core soundness and unbudgeted exactness need only
  `org.H.acyclicCheck` (§4, proved).
- **F2 — the higraph bridge under `run_sound` is redundant.** `run_sound` follows from the
  supplier-generic evaluator (§5a, proved). In the release, the chain `compile_correct →
  ground_iff_semantic → ground2_iff_semantic → runPolar_ordering` has `run_sound` as its only
  consumer. The closure route also uses `ground2_iff_semantic`, so removing the chain would mean
  moving the closure route onto `Supplied.ground2_iff_semantic` as well **[argued]**.
- **F3 — users pay for unused hypotheses.** The Inquiry detour through `run_eq_runPolar` imposes
  `checkQ` and full `checkWF` obligations that soundness never consumes (§4).
- **F4 — the reference is a peer route, not a foundation.** No other route's correctness is
  derived from it. The 192 dependents are packaging, compositions, reductions, one oracle use, and
  registry edges (§3, §5).

## 7. For each reader

**Teacher.** Explain the theorem as three exactness lemmas and one gate:
1. compile formulas to Boolean constraints exactly (this needs an acyclic organisation);
2. search the constraints exactly (generic, for any admissible variable order);
3. never trust the order heuristic (check it, or fall back to a proved order);
4. refuse on syntactic grounds before any of this.

The punchline is §4: the refusals are a choice about *meaning*, not a correctness requirement.
`semanticAnswer` is classical, so the theorem connects a computation to a non-computable
specification, and that is why `run_complete` is a separate result.

**Formalizer.** Proved here (`ce22/`, both files `lean_check` ok, no warnings, axioms
`propext`/`Classical.choice`/`Quot.sound`, no `sorryAx`): eight declarations in §4–5. Still open:
- (i) Move `Organization.Supplier.runPolar_eq` (with `compile_eq`, `chooseOrder_eq`,
  `problemWith2_eq`, `constraintsG2_eq`, `allVars2_eq`) below `Cascade.Alternatives`. Then make
  `run_sound := run_sound_generic` and delete `Input.ground_iff_semantic`,
  `Input.ground2_iff_semantic`, `compile_correct` and `runPolar_ordering`, after moving the closure
  route to the `Supplied` bridge.
- (ii) State the shared lemma "covering variables + `PosOK` + done ⇒ `ofPoss (possOf F S) = ofPoss`
  of the ground possible-answer set". Both `runPolar_ordering` and `closureCore_sound` would then
  instantiate it.
- (iii) Restate `Inquiry.polarSolver_sound`, `local_eq_semanticAnswer` and `whichStatus_sound`
  through `CE22.runPolar_sound_of_acyclic`, and drop `checkQ_guard` and `checkQ_whichQ` from their
  proofs.
- (iv) The budgeted analogue of `runPolar_eq_of_acyclic` for `runPolarW` follows from
  `runPolarW_verdict`; it is not stated.

**Archivist.**
- `be9bz9t5`: "inside its checks" should be refined to "only organisational acyclicity is needed;
  the other checks are scope policy" (F1).
- `bc8kc7tv`: F2 is a partial realisation, for the budgeted core polar case. It is not filed
  anywhere: this study forbids writes, and these are provisional results without bank draws or
  independent review.
- The architect's two openings (a single generic bridge; the shared frontier = semantics lemma)
  belong under the same opportunity.

**Applied investigator.** To get correct polar answers for your own structure:
- **If you can supply a `Decider` that decides your atoms**, use the generic entry,
  `Cascade.Supplied.run`/`runPolar` with `Supplied.runPolar_sound` and
  `Supplied.run_eq_semanticAnswerA`. It needs no higraph and no `checkWF`-style organisation
  conditions, only `D.Decides A`.
- **If you use an interpreted organisation**, the only thing you must guarantee for correctness is
  `acyclicCheck`. Use `CE22.runPolar_sound_of_acyclic` (or `run_sound` if you also want scope
  refusals).
- **Budgets** only ever turn answers into `exhausted`, never into a wrong verdict.
- **Cost**: the reference searches the whole admissible family, whatever the question reads. For
  large inputs prefer the closure route (`Inquiry.closureRun_*`), which is sound under the same
  acyclicity hypothesis.

## 8. What I could not establish

- I did not check whether the import reorganisation in Formalizer (i) actually elaborates without
  cycles. I only read the module headers.
- I did not re-prove the three Inquiry users with the weaker hypothesis (F3). The claim that they
  simplify is argued from their proof text.
- The architect read neither the proof of `Supplied.run_eq_semanticAnswerA` nor the header of
  `qualified_agree`. The "no shared proof" cells in §5c mean only that the index shows no compiled
  reference.
- The routing data under `Cascade.Ask` (distances 5–8) was classified by name and module, not read.
- None of this has been through case-bank draws or independent review. Under the project's rule,
  every finding here is provisional.

## Lean check record

- `ce22/RunSoundCore.lean`: ok, 6 declarations, no errors or warnings, axioms
  [propext, Classical.choice, Quot.sound].
- `ce22/RunSoundGeneric.lean`: ok, 2 declarations (checked together with its local import), same
  axioms.
