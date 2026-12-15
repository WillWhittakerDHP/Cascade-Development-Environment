# The reference evaluator's soundness theorem: how it is built and what rests on it

Subject: `Cascade.Reference.run_sound` (release 1.0.1, `LEAN/Cascade/Pipeline.lean` lines 628–648):

```lean
theorem run_sound (I : Input) (q : Question) (budget : Option Nat) (v : Verdict)
    (h : run I (.polar q) budget = .verdict v) : v = semanticAnswer I q
```

The account below covers what the theorem rests on, what rests on it, and how it relates to Cascade's other routes for answering the same polar questions. It covers three modes: TRACE, COMPARE and CRITIQUE, plus APPLY for a generic application.

**The three findings that matter most.** Each is proved in Lean in this workspace.

1. **The theorem is a corollary of the generic evaluator's theorem, and its own proof duplicates that one.** The evaluator's solving stage is *equal*, with no hypothesis and under every budget, to the supplier-generic evaluator taken at the organization's decider (`Organization.Supplier.runPolar_eq`). So `run_sound` follows in about ten lines from `Cascade.Supplied.runPolar_sound`, `Cascade.Org.decider_decides` and `Organization.Atoms.semanticAnswer_eq` (`CE22.run_sound_generic`). The release instead carries a second, line-for-line copy of the grounding and correctness development in `Cascade.Pipeline`.
2. **Soundness needs one fact about the input: the organization is acyclic.** The proof uses validation only through `checkWF_acyclic`. It never uses `checkQ`, nor the other conjuncts of `checkWF` (σ⁺ and atomic disjointness, table length, scope checks). These serve completeness and refusal, not soundness. An evaluator that validates only acyclicity is still sound (`CE22.runAcyclicOnly_sound`).
3. **The release lacks the lemma "the solving stage is sound from acyclicity", so downstream theorems take a detour and over-state their hypotheses.** Eight Inquiry and Answer results reach `run_sound` from `Reference.runPolar` through `Inquiry.run_eq_runPolar`, which demands `checkWF ∧ checkQ`. Three such results are re-proved here with weaker hypotheses:
   - `Cascade.Alternatives.runF_sound` carries a `checkWF ∧ checkQ` hypothesis that its proof never uses.
   - `Inquiry.local_eq_semanticAnswer` needs only acyclicity instead of `checkWF`.
   - `Inquiry.polarSolver_sound`'s soundness content needs only acyclicity.

---

## 0. Schema of `ce22/structure.json` (how to read the machine form)

- `provenance`: the build, hashes, reference index, memory head and date. Every count reproduces against these.
- `calls`: a table `C1…C13` of the exact instrument calls. Every extracted edge names one.
- `declarations`: rows `[name, kind, module, source lines (when read), role in one phrase]`. Names prefixed `CE22.` are workspace Lean (§Lean below), not release declarations.
- `edges.extracted`: rows `[id, from, to, kind, callKey]`, where `kind` is `statement` (`type_refs`), `proof` (`value_refs` of a theorem, or a transitive `uses` reach), `body` (a definition body read in source), `import` or `auxiliary`. These are instrument facts. **They are not theorems relating the two ends.** A "proof" edge from a transitive trace means "reached through proof terms", with the `through` declaration given in the call note.
- `edges.interpreted`: objects `{id, from, to, relation, evidence, argument, rests_on}`. Each `relation` is a judgment of mine: `computation`, `warrant`, `precondition`, `discharges`, `shares-argument`, `specializes`, `instance-of`, `common-generalization`, `needs`, `does-not-need` or `reverse-to`. Each `evidence` is one of the contract's words. `argument` points to a numbered paragraph below, and `rests_on` lists extracted edge ids. Draw the two lists differently.
- `closures`: computed transitive closure counts, each with its call.
- `lean`: the `lean_check` results of the workspace files.

The extracted list is a curated subset of the instrument output: the edges the argument uses. It is not the whole closure, which is 460 declarations. The closure counts are the full numbers.

## 1. Provenance

- Build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Source archive sha256 `aef6620e…968bf2`. Native manifest sha256 `385de380…6188e6`.
- Reference index `CASCADE-REF-INDEX-1`, generated 2026-12-07T20:33:22Z, served (`answered_from: index`, `complete: true` on every trace used).
- Research memory head `8b89b7028924547b33f9e23a7e2712260b41cc29` (read only).
- Workspace `ce22-6ec62d`, base `main` at `597c53f3…`, not published. Date 2026-12-15.

## 2. Declarations

The full list with roles is in the JSON. The spine, top to bottom:

| layer | declaration | module | role |
|---|---|---|---|
| statement | `Cascade.Reference.run_sound` | Cascade.Pipeline | every verdict of `run` is `semanticAnswer`, any budget, no hypothesis |
| meaning | `Cascade.semanticAnswer`, `Cascade.PossibleAns`, `Cascade.Admissible`, `Cascade.fsem` | Cascade.Semantics | classical, declarative; defined without any procedure |
| validation | `Cascade.Input.checkWF`, `Cascade.Input.checkQ`, `Cascade.checkWF_acyclic`, `Cascade.Org.acyclic_of_wellFormed` | Pipeline, Org | `run` refuses bad input; soundness uses only acyclicity |
| solving | `Cascade.Reference.runPolar`, `Cascade.chooseOrder`, `Cascade.fastOK`, `Cascade.slowPos/slowLast`, `Cascade.Frontier.Problem.run`, `Cascade.Reference.finishRun`, `Cascade.Reference.possOf` | Pipeline, Reference.Search, Frontier | the computation |
| stage warrant | `Cascade.Reference.runPolar_ordering` | Pipeline | the solving stage is correct for any ordering that satisfies `PosOK` |
| bridge | `Cascade.Input.ground2_iff_semantic` ← `ground_iff_semantic` ← `Cascade.compile_correct`, `reportG_correct`, `existList_correct`; `Cascade.chain_equiv` | Pipeline, Ground, Reference.Search | ground solutions ↔ admissible worlds with that answer |
| search warrant | `Cascade.Reference.possOf_has` ← `Cascade.Frontier.Problem.run_output` ← `run_spec` (loop invariant) | Reference.Search, Frontier | final states carry exactly the solutions' output values |
| ordering certificates | `Cascade.posOK_of_fastOK` (checked), `Cascade.posOK_slow` (proved) | Reference.Search | discharge `PosOK` |
| organization | `Cascade.Org.mem_constSet`, `memAtom_iff`, `compMember_iff`, `mem_reachSet` | Cascade.Org | executable org queries = declarative relations, **under acyclicity** |

## 3. Edges

The edges are in `ce22/structure.json`: 84 extracted and 18 interpreted.

## 4. Reproduce

- `inspect_definition(name="Cascade.Reference.run_sound")` gives the statement, the 11 `type_refs`, the 100 `value_refs` and the source.
- `source_read(path="LEAN/Cascade/Pipeline.lean")`, plus `LEAN/Cascade/Reference/Search.lean`, `LEAN/Cascade/Reference/Evaluator.lean`, `LEAN/Organization/Supplier.lean` and `LEAN/Cascade/Semantics.lean`, for the proofs read below.
- `trace_dependencies(name="Cascade.Reference.run_sound", direction="uses", transitive=true, limit=600)` gives 460 Cascade declarations in 14 modules, 632 external constants and a maximum distance of 11. Not truncated.
- `trace_dependencies(name="Cascade.Supplied.runPolar_sound", direction="uses", transitive=true, limit=800)` gives 374 declarations in 10 modules, 287 of them shared with the above.
- `trace_dependencies(name="Cascade.Org.decider_decides", direction="uses", transitive=true)` gives 99 declarations.
- `trace_dependencies(name="Inquiry.closureRun_sound", direction="uses", transitive=true, limit=1000)` gives 499 declarations, 424 shared with `run_sound`'s closure.
- `trace_dependencies(name="Cascade.Reference.run_sound", direction="used_by")` gives 11 direct users. With `transitive=true, limit=400` it gives 192 users in 33 modules (by distance 1:11, 2:33, 3:25, 4:17, 5:28, 6:38, 7:35, 8:5), with `Cascade.Ask` the largest module (59).
- `trace_dependencies(name="Inquiry.run_eq_runPolar", direction="used_by")` gives 8 direct users.
- `search_theorems(query="semanticAnswer", match="statement", limit=120)` gives 158 matches (120 shown). This is how the other routes were found.
- Set comparisons of closures: Python over the saved JSON of the calls above. Name sets were intersected; nothing else was done.
- Lean: `lean_check(workspace="ce22-6ec62d", files=["ce22/RunSound.lean"])` and `files=["ce22/Weakenings.lean"]`.

## 5. Interpretation

**§1. Computation and warrant, and where they meet** (proved, from the release statements).

- **Computation.** The computation of `run I (.polar q) b` unfolds as:
  - `runStats` validates (`checkWF`, then `checkQ`).
  - `runPolar` does the rest: it builds the ground problem `problemWith2` from `constraintsG2` (compilation via `compile`, the chain form via `Chain.chain`). It picks an ordering with `chooseOrder` (hash maps, width estimate) and tests it with `fastOK`, falling back to `slowPos/slowLast`. It runs the frontier program `Problem.run`, then classifies with `finishRun` and `possOf`.
- **Warrant.** The warrant is a separate tower, and it meets the computation at exactly four points:
  1. `Frontier.Problem.run_output` licenses the search, for any budget, given `PosOK`.
  2. `posOK_of_fastOK` turns the *runtime* check `fastOK` into the premise `PosOK`. This is a checked certificate: the computation produces the evidence the warrant consumes. `posOK_slow` proves it outright for the fallback.
  3. `ground2_iff_semantic` (via `compile_correct` and `chain_equiv`) licenses the grounding.
  4. `finishRun_fst_verdict` and `possOf_has` license the classification.

  `runPolar_ordering` assembles these four. `run_sound` itself only case-splits the two validation branches and the two ordering branches.
- **Heuristics in the closure.** `chooseOrder`, `estWidth`, `refKeyMax/Min` and `nubFast` appear in the closure (extracted edge x18) only because the statement mentions `run`, whose body contains them. The warrant never inspects them. See §5.

**§2. Obligations** (proved).

- **`run_sound`.** It has no hypothesis. Its only mathematical precondition, acyclicity, is discharged *by the evaluator itself*: on the `checkWF = false` branch `run` returns `unsupported`, so a verdict implies `checkWF = true`, hence `acyclicCheck = true` (`checkWF_acyclic`, `Org.acyclic_of_wellFormed`, first conjunct). The caller carries nothing.
- **`checkQ`.** It is never used by the soundness proof. The `checkQ = false` branch is closed by `simp` (the outcome is `unsupported`), and the true branch never consults it.
- **Other conjuncts.** The other conjuncts of `checkWF` (σ⁺ and atomic disjointness inside `Org.wellFormed`, candidate-table length, report and constraint scope) are also unused by soundness.
- **Proof.** `CE22.runPolar_sound` proves the solving stage sound from `acyclicCheck` alone. `CE22.runAcyclicOnly_sound` proves that an evaluator that validates only acyclicity is sound. Both pass `lean_check`.
- **Where `checkQ` is used.** It enters only through `run_complete`, and hence `run_eq_semanticAnswer` and `run_budget_cases`. Its role is to guarantee that the evaluator does not *refuse* what it can answer. That is a completeness obligation, not a soundness one.

**§3. Where the hypothesis enters** (proved; read in source).

- Inside `compile_correct` (Ground.lean 131–258), `hc : I.org.H.acyclicCheck = true` is used in exactly four of its 19 cases: `constituent` (`Org.mem_constSet _ hc`), `member` (`Org.memAtom_iff _ hc`), `inComponent` (`Org.compMember_iff _ hc`) and `reaches` (`Org.mem_reachSet _ hc`). Each use is once per case. The other 15 cases pass it only to recursive calls.
- The same four lemmas, and nothing else on the organization side, constitute `Cascade.Org.decider_decides` (extracted x60–x63).
- So acyclicity is exactly the condition under which the executable organization queries agree with the declarative relations (`ConstituentOf` via `ReflTransGen`, `OrdMeans`, `Walk`).
- No other part of the warrant tower mentions the organization: search, chain form, reports, existence and classification are all organization-free.

**§4. Necessity of acyclicity** (argued, open). "The proof uses acyclicity" is a fact about the present proof. Whether *soundness of `runPolar` needs it* is a separate claim, and I have no evidence for it. It would need a cyclic organization on which `constSet`, `memAtom`, `compMember` or `reachSet` disagrees with its declarative relation, *and* a question on which that disagreement changes the verdict. A disagreement on cycles is plausible, since the executable queries recurse by rank (`rankF`, `RankOK`). But I did not construct one. This is posed as Formalizer F4 and Critic K2.

**§5. Packaging versus mathematics** (computed and proved).

- **What makes the closure large.** The closure of `run_sound` holds 460 Cascade declarations in 14 modules. Two things inflate it.
  - *Packaging:* the statement names `run`. That drags in the validation code (`checkWF`, `fmlOK`, `tmOK`, `checkQ`) and the ordering heuristics, none of which the warrant needs except `acyclicCheck`.
  - *The higraph:* `Cascade.FinHigraph` and `FinHigraph.Meaning` contribute 64 declarations, `Cascade.Org` 13 and `Cascade.Semantics` 13. The higraph is genuinely needed by the meaning of the four organizational atoms, but by nothing else.
- **What the generic route shows.** The generic stage theorem `Supplied.runPolar_sound` has a closure of 374 declarations in 10 modules with **no** FinHigraph, Org, Semantics or Pipeline module. The higraph re-enters only through the 99-declaration certificate `Org.decider_decides`.
- **The mathematical decomposition** (proved by `CE22.runPolar_sound_generic`):

  > run_sound = [validation implies acyclicity] ∘ [solving stage = generic solving stage at `I.org.decider`] ∘ [generic soundness for any decider that decides a supplier] ∘ [acyclic org's decider decides `Org.atoms`] ∘ [`semanticAnswer` = the supplier-semantics at `Org.atoms`].

  Only the fourth factor is about higraphs.
- **Ordering.** The ordering heuristic is irrelevant to correctness. `runPolar_ordering` is stated for every `vs` covering `allVars2` and every `pos, lastPos` with `PosOK`, so `chooseOrder` is proved not to matter (i5).

**§6. The budget** (proved). The budget is universally quantified and is never inspected by the warrant. `run_output` holds for any budget, given a `.done` result, and `finishRun_fst_verdict` shows a verdict only comes from `.done`. A budget can only replace a verdict by `exhausted`; it never changes one. Consumers exploit this:
- `Answer.reference_agree` applies `run_sound` at `some n` after `runWStats_verdict` strips a work allowance.
- `run_budget_cases` gives the dichotomy verdict-or-exhausted.

## 6. Findings

### COMPARE

**C1. Pipeline versus the generic evaluator (`Cascade.Reference.Evaluator`).** They are the same mathematics, and one is the specialization of the other. (Proved.)

- **The evidence.**
  - `Evaluator.lean` restates, with a decider `D` in place of the organization, the whole correctness development: `reportG_correct`, `existList_correct`, `constraintsG_vars`, `mem_cG_*`, `normalize`, `ground_iff_semantic`, `body_eval`, `bodyParts_vars`, `restG_vars`, `ground2_iff_semantic`, `allVars2_cover` and `runPolar_ordering`. The text is identical up to `I.` → `I D` and `hc` → `hD`.
  - `Organization.Supplier` proves the computations equal *as functions*: `compile_eq`, `constraintsG2_eq`, `chooseOrder_eq`, and `runPolar_eq : Reference.runPolar I q b = Supplied.runPolar I.toA I.org.decider q b`. These hold with no hypothesis and for every budget.
  - With `decider_decides` (acyclic) and `Atoms.semanticAnswer_eq` (no hypothesis), `run_sound` follows (`CE22.run_sound_generic`, 10 lines).
- **The first inference that does not transfer.** None does. The only point where the specialization adds a premise is `decider_decides`, which needs `acyclicCheck`. That is exactly the premise `compile_correct` needs.
- **What the generic side has that Pipeline lacks.** The generic evaluator has `Supplied.runPolar_sound`, a solving-stage soundness theorem with no validation hypothesis. Pipeline has no counterpart (finding C3).
- **What is not compared.** I compared statements and proof structure by reading, and the equality of computations is a release theorem. I did not run `lab dir compare`.

**C2. `Inquiry.closureRun_sound` (relevance-closure route) versus `run_sound`.** They share the argument at the bridge and the search warrant, and diverge at the problem that is solved. (Computed, plus argued.)

- **Shared.** Both reach `Cascade.Input.ground2_iff_semantic` and `Reference.possOf_has` → `Frontier.Problem.run_output` (x64, x65). Their closures share 424 declarations.
- **Different.** `closureRun` solves a *reduced and partitioned* ground problem (`certifiedFixing`, `reduceG`, `partOf`). It needs its own argument (`closureCore_sound`) that the reduction preserves possible answers. It does not use `runPolar_ordering` or `run_sound`.
- **Hypothesis.** Its hypothesis is `acyclicCheck` alone, the same as `CE22.runPolar_sound`. This supports the claim that acyclicity, not `checkWF`, is the natural hypothesis of solving-stage soundness.
- **First inference that does not transfer.** The step "`constraintsG2` solved as is" from `runPolar_ordering` does not carry over. In closure, what is solved is `reduceG (certifiedFixing …)`, and the passage back to `constraintsG2` is the closure's own content. I did not read `closureCore_sound`'s proof inference by inference.

**C3. The `run_eq_runPolar` detour: a missing intermediate result.** Eight release declarations go through `Inquiry.run_eq_runPolar` (extracted x47–x54):
- `Inquiry.polarSolver_sound` and `Inquiry.local_eq_semanticAnswer`;
- `Inquiry.whichFamily_correct`, `Inquiry.whichStatus_sound` and `Inquiry.whichStatus_complete`;
- `Inquiry.localSolver_complete`, `Inquiry.run_cond_eq` and `Cascade.Answer.status_verdict_eq`.

The detour works like this. To use `run_sound` on `Reference.runPolar`, they first prove `checkWF ∧ checkQ` in order to rewrite `run` to `runPolar`. For the soundness users, that hypothesis is an artifact of the detour. With `CE22.runPolar_sound` (solving stage sound from acyclicity):
- `polarSolver_sound`'s soundness holds from acyclicity (`CE22.polarSolver_sound_acyclic`, proved);
- `local_eq_semanticAnswer` holds with `checkWF` weakened to `acyclicCheck` (`CE22.local_eq_semanticAnswer_acyclic`, proved; the release proof with one line replaced).

I did not re-prove `whichFamily_correct`, `whichStatus_sound` or `status_verdict_eq`. That they weaken likewise is argued only.

### CRITIQUE

**C4. An unnecessary hypothesis.** `Cascade.Alternatives.runF_sound` assumes `h : ∀ O ∈ Os, (withOrg I O).checkWF = true ∧ (withOrg I O).checkQ q = true`. Its proof (Alternatives.lean 411–430) never mentions `h`. `CE22.runF_sound_noWF` is the same proof with `h` deleted, and it passes `lean_check` (proved). The consequence: callers of `runF_sound` discharge, by hand, an obligation that buys nothing for soundness.

**C5. Duplicated reasoning, and a dependency to reverse** (proved that a reversal exists; module re-organization argued).

- **The problem.** The Pipeline copy of the correctness development (C1) is about 300 lines that re-prove what the generic evaluator proves.
- **The alternative.**
  1. Move `Org.decider` and `Org.decider_decides` next to `Cascade.Org`. They need only the four `Org` lemmas and the `Decider` and `Atoms` types from `Cascade.Reference.Supplier` / `Cascade.Reference`.
  2. Move `compile_eq` … `runPolar_eq` next to Pipeline's definitions.
  3. Prove `Reference.run_sound` as `CE22.run_sound_generic` does.
  4. Retire Pipeline's `ground_iff_semantic`, `ground2_iff_semantic`, `runPolar_ordering`, `reportG_correct`, `existList_correct`, `constraintsG_vars`, `mem_cG_*`, `normalize*`, `body_eval`, `bodyParts_vars`, `restG_vars` and `not_aux_of_allowed`. `Cascade.compile_correct` would become `Supplied.compile_correct ∘ compile_eq`.
- **What becomes simpler.** One correctness development instead of two, and the higraph isolated in one certificate.
- **What must be re-proved.** The bridge lemmas have external users: at least `Inquiry.closureRun_sound` uses `Input.ground2_iff_semantic`. Those users need either the generic lemma transported by `constraintsG2_eq`, or a one-line wrapper kept under the old name.
- **Exposure.** `run_sound` has 192 transitive users. Its statement is unchanged by this reversal, so nothing above it is exposed. Only the direct users of the retired bridge lemmas are; I did not enumerate them (see Coverage).
- **Order.** The present import order puts `Organization.Supplier` (which imports `Cascade.Alternatives`, which uses Pipeline) *after* Pipeline. The reversal therefore requires moving declarations, not just re-proving them.
- **The distinction that must survive.** `semanticAnswer` (declarative, over `World`, with organizational atoms read through `FinHigraph` relations) and `semanticAnswerA` (over a supplied `Atoms`) are different definitions, related by `Organization.Atoms.semanticAnswer_eq`. The reversal must route through that theorem. It must not identify the two definitions.

**C6. "No change" judgments.**
- The `fastOK`/fallback split is right as it is. The fast path's correctness is a *checked* certificate, so trust in the hash-based ordering is never needed.
- The hypothesis-free form of `run_sound` is right as it is. It is what lets `mentioned_agree` apply `run_sound` to a transformed input (`mentionView I q`) without re-validating it (i17).

### APPLY: for an investigator who wants "a verified exact answer to a polar question" in their own application

- **A1. Entry points**, found by `search_theorems(statement, "semanticAnswer")`, reading the direct users, and closure measurement. They are the smallest among these listed alternatives, not proved minimal.

  | entry | what you get | obligations you carry | closure (computed) |
  |---|---|---|---|
  | `Cascade.Reference.run_sound` | any verdict is right | none (run validates) | 460 decls / 14 modules |
  | `Cascade.Reference.run_eq_semanticAnswer` | unbudgeted run always answers, correctly | `checkWF = true`, `checkQ = true`: both executable (`decide`/`rfl` or run them) | ⊇ above |
  | `Cascade.Supplied.run_sound` | same, for **your own structural relations** given as a `Decider` | `D.Decides A`: you prove your decider correct; `semanticAnswerA` replaces `semanticAnswer` | `Supplied.runPolar_sound`: 374 decls / 10 modules, no higraph |
  | `Cascade.Supplied.runTable_eq_semanticAnswerA` | same, for a finite incidence table | `T.InVocabulary` plus the two checks | not measured |
  | `Inquiry.closureRun_sound` | a faster route on separable problems (observed performance not measured) | `acyclicCheck = true` by hand | 499 decls |

- **A2.** If your structure is not a higraph, enter at `Supplied.run_sound` with your own `Decider`. That spares the whole `FinHigraph` and `Org` theory. Your only mathematical obligation is `Decides`, a per-key, per-bearer equivalence.
- **A3.** If you transform inputs before asking (restrict, add candidates, retract sources), use the pattern of `mentioned_agree`: apply `run_sound` to the transformed input, then a semantic-invariance theorem (`semanticAnswer_mentionView`, `Inquiry.semanticAnswer_congr`, `Cascade.semanticAnswer_withOrg`).
- **Economies kept apart.**
  - Closure: computed above.
  - Assumptions: acyclicity is the only mathematical one; the rest are completeness obligations.
  - Computational work: frontier search, exponential in frontier width; argued from the definitions, not counted.
  - Observed performance: unmeasured. I made no `evaluate_expression` timings.

## 7. Coverage

- **Workspace Lean.** The `CE22.*` declarations are in no reference index. Their edges (x76–x84) are taken from my own source and checked by `lean_check`, not extracted by an index.
- **Mathlib internals.** These are leaves in every trace (632 external constants for `run_sound`, not followed).
- **Not read inference by inference.**
  - `Frontier.Problem.run_spec` and its invariant lemmas: I relied on the statement of `run_output`.
  - `closureCore_sound`.
  - The four `Org` lemmas' proofs, and therefore *how* acyclicity is used inside them.
  - `whichStatus_sound`, `whichFamily_correct`, `status_verdict_eq` and `inspect_verdict_sound`, beyond their reference edges.
- **Not enumerated.** The users of the bridge lemmas I propose to retire (C5).
- **Truncation.** `search_theorems` returned 120 of 158 statement matches, so other routes may exist among the remaining 38.
- **Timeouts.** Several parallel `inspect_definition` calls timed out after 60 s. All were repeated singly and succeeded except `Organization.Supplier.runPolar_eq`, which I read in source instead.
- **Research memory.** Read only: `research_on("reference evaluator soundness run_sound")`. Relevant cards: `be9bz9t5`, `cmzs5t57`, `mddw8rc3`, `dkff8c3t`, and the opportunity `bc8kc7tv` ("state each per-setting soundness theorem … as the generic setting theorem plus a named new ingredient"), which C1 and C5 bear on directly.

## Lean written (workspace `ce22-6ec62d`)

- `ce22/RunSound.lean` passes `lean_check`: 5 declarations, axioms `propext, Classical.choice, Quot.sound`, no warnings. It contains `CE22.runPolar_sound`, `CE22.runPolar_sound_generic`, `CE22.run_sound_generic`, `CE22.runAcyclicOnly` / `runAcyclicOnly_sound`, and a closing `example` equating the two stage theorems as terms of one type, which elaborates by proof irrelevance.
- `ce22/Weakenings.lean` passes `lean_check`: 6 declarations, standard axioms. It has 4 deprecation warnings (`if_pos`/`if_neg`), copied from the release proof of `local_eq_semanticAnswer`. It contains `CE22.runF_sound_noWF`, `CE22.polarSolver_sound_acyclic` and `CE22.local_eq_semanticAnswer_acyclic`.

## 8. Directions

### Teacher
- **Where to begin.** Begin with the *meaning*, not the procedure: `semanticAnswer` collects the answers given by all admissible worlds (`PossibleAns`) and classifies them.
- **Spine 1, the computation** (extracted body edges x66–x71): validate → ground → order → search → classify.
- **Spine 2, the warrant** (extracted proof edges x21–x35): `run_output` (search), then `possOf_has` (classification), then `ground2_iff_semantic` (grounding = meaning), then `runPolar_ordering`.
- **Where they meet.** Mark the meeting points (§1) as the idea:
  - `fastOK` → `posOK_of_fastOK`: a runtime check that *produces* a proof premise;
  - `finishRun` → `finishRun_fst_verdict`: only a finished search yields a verdict, which is why the budget is harmless.
- **The example that makes it visible.** The budget: the same theorem holds for every budget, because a budget can only cut the search before `.done`.
- **Where the picture misleads.**
  - The extracted edges from `run_sound` to `chooseOrder` and `checkQ` (x18, x10) look like dependencies. They are packaging (interpreted i5, i6: does-not-need).
  - The FinHigraph block looks central. It enters only at four atoms (§3).
- **The second picture.** Draw the generic factorization (§5) as a separate figure, labelled with which edges are interpreted (i11, i12).

### Formalizer (exact targets; "done" means `lean_check` passes on the active release)
- **F1.** Add to `Cascade.Pipeline`. This is proved in the workspace, so it can be carried over as stated:
  ```lean
  theorem Reference.runPolar_sound (I : Input) (q : Question) (hc : I.org.H.acyclicCheck = true)
      (budget : Option Nat) (v : Verdict) (h : (Reference.runPolar I q budget).1 = .verdict v) :
      v = semanticAnswer I q
  ```
  Then re-prove `run_sound` through it, and re-prove `Inquiry.polarSolver_sound`, `local_eq_semanticAnswer`, `whichStatus_sound`, `whichFamily_correct` and `status_verdict_eq` without `run_eq_runPolar`. "Done" means each of these elaborates with `checkWF` replaced by `acyclicCheck` wherever the proof used `checkWF` only for that.
- **F2.** Remove `h` from `Cascade.Alternatives.runF_sound` (proof: `CE22.runF_sound_noWF`). Check its direct users, which I did not enumerate; the transitive trace of `run_sound` shows at least `Cascade.Answer.listedOrganizations_agree` reaching it. Run `trace_dependencies(name="Cascade.Alternatives.runF_sound", direction="used_by")` first.
- **F3.** Carry out the reversal of C5. Target statement unchanged: `Cascade.Reference.run_sound`. Retire the Pipeline bridge lemmas, or keep each as a one-line corollary under its name. "Done" means the release builds with `Cascade.compile_correct` and `Input.ground2_iff_semantic` derived from their `Supplied.` counterparts via `compile_eq` and `constraintsG2_eq`.
- **F4.** Settle necessity of acyclicity:
  ```lean
  theorem runPolar_unsound_without_acyclic :
      ∃ (I : Input) (q : Question) (v : Verdict),
        I.org.H.acyclicCheck = false ∧ (Reference.runPolar I q none).1 = .verdict v ∧
        v ≠ semanticAnswer I q
  ```
  The proof should give an explicit two-blob cyclic organization. Alternatively, prove `Reference.runPolar_sound` without `hc`, which would refute the conjecture. Either counts as done.

### Archivist (DIGEST)
1. **Relate.** Relate the cards on the reference evaluator (`be9bz9t5`, `cmzs5t57`) as *instance-of* the generic-evaluator finding: the higraph evaluator is the generic one at `I.org.decider`. The warrant is `runPolar_eq` (release) plus `CE22.run_sound_generic` (workspace, unpublished). The distinction that must survive: `semanticAnswer` ≠ `semanticAnswerA` as definitions. They are related by `Organization.Atoms.semanticAnswer_eq`. Nothing is exposed, since this is a relation, not a retirement. A carry-over "as stated" needs F1/F3 in a release.
2. **Record a narrowing.** Record that the soundness of the reference evaluator rests on acyclicity alone, while `checkQ` and the remaining `checkWF` conjuncts are completeness/refusal conditions. Evidence: `CE22.runPolar_sound`, `CE22.runAcyclicOnly_sound`. Do *not* record "acyclicity is necessary" (§4 is open).
3. **Answer, in part, opportunity `bc8kc7tv`** for the reference route: the "named new ingredient" is `Org.decider_decides`.
4. **Do not merge.** Do not merge the closure route (`dkff8c3t`) into the reference route. They share the bridge and the search warrant but solve different problems (C2).

### Lexicographer
- The word "well-formed" (`checkWF`, Pipeline docstring: "organisation acyclic + printed σ⁺ disjointness + atomic disjointness …") is used by end-to-end theorems as if it were the soundness condition. The inference at stake: "every verdict on well-formed input is correct" invites the reading that well-formedness is *what makes* verdicts correct. In fact only acyclicity does (§2). Passages: the Pipeline module docstring ("Neither `checkWF` nor the polar-question restriction mentions answers or the procedure") and `run_eq_semanticAnswer`'s docstring.
- "Supported" (`checkQ`) similarly licenses completeness only.

### Critic (claims to attack, without my reasoning)
- **K1.** The soundness of `Cascade.Reference.runPolar` requires, of the input, only `I.org.H.acyclicCheck = true` (`CE22.runPolar_sound`).
- **K2.** Acyclicity is necessary: some cyclic organization makes `Reference.runPolar` return a wrong verdict.
- **K3.** `Cascade.Reference.run_sound` is a corollary of `Cascade.Supplied.runPolar_sound`, and no inference in Pipeline's own development is needed (`CE22.run_sound_generic`).

### What each consumer can now do
- **Teacher:** draw two spines and their four meeting points, with packaging edges marked.
- **Formalizer:** start F1 and F2 immediately, since both are proved in the workspace. F3 is a re-organization with known exposure. F4 is an open target.
- **Archivist:** add relations 1–3 and avoid merge 4.
- **Investigator:** choose an entry by the table in A1. Enter generically to skip the higraph theory, with `Decides` as the only proof obligation.
