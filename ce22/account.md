# How `Combined.Public`'s T-declarations and `Ops` are organized relative to each other (release 1.0.1)

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Workspace `ce22-25843e`, files under `ce22/`.

## 0. Reading guide and the schema of `structure.json`

`ce22/structure.json` is one JSON object with these keys:

| key | content |
|---|---|
| `release`, `build`, `scope` | what was read |
| `relations_vocabulary` | the six relation words used throughout (defined in §2 below) |
| `layers` | L0–L5, the layered picture of §1; each layer has a `relation` and names its declarations or groups |
| `pairs`, `pairs_format`, `pair_note_legend` | all 95 name-paired declarations as `[T name, Ops name, relation, note key]` (T-side in `Combined.Public`, Ops-side in `Ops`); the note keys are expanded in `pair_note_legend` |
| `layers[L5].groups` | the 200 T-side declarations with no Ops counterpart, in 10 named groups |
| `proved_in_this_workspace` | each Lean file I wrote, its `lean_check` result and its main declarations |
| `dependency_facts` | `trace_dependencies` results that bear on the organization |
| `open` | what is not established, stated so a formalizer can take it up (O1–O4; O5 is in §6 here only) |
| `notes` | a disambiguation of the two different counts of 17 |

Who should read what: **teacher** §1 and §3; **formalizer** §4 and §6; **archivist** §5 and §7; **application investigator** §3.4 and §6.

## 1. The picture in one paragraph

`Ops` solves one restricted request shape ("is there a link of length ≤ ℓ from x's referent to y's referent?") exactly. It does this by cutting the organization down to a reduced edge list, compiling the gates of the kept edges into Boolean circuits over a few unsettled variables, and enumerating the choices and masks. `Combined.Public` solves the same request in the same way, with one mathematical change: it keeps the edges with a different, sharper filter, the combined cone `T` (`Combined.tcone`, giving `Combined.es2T`) instead of the route cone `C` (`Reduce.cone`, giving `Ops.es2`). Around that change it adds a costing and admission layer that `Ops` does not have. The T-suffixed declarations are mostly **the `Ops` kit written out a second time, with `es2` replaced by `es2T`**. A minority of them restate `Ops` facts unchanged, and some repeat `Ops` code with deliberate cost-accounting corrections. The new mathematics is the view `es2T` and its link bridge, together with the large public-contract layer, which has no `Ops` counterpart.

Layers (bottom to top):

- **L0 Shared, not copied.** The T body uses `Ops` directly for the request shape (`Shape`, `shapeOf`), regions, settlement, gate compilation and its correctness (`compile`, `compile_correct`, `cg_mono`), masks (`maskW`), witness worlds (`mkWorld`, `mkWorld_admissible`), `DPlan`, `choices`, `anyNat`, the `Ready` record, `classB`, `solveC`, `traceC`, `NE` and `cap`. About 50 declarations, listed in `structure.json`.
- **L1 The view: genuinely different.** `Ops.es2 = cone …` versus `Combined.es2T = tcone …` (`Combined/Request.lean:33`). The release proves `es2T ⊆ es2` (`Combined.es2T_sub_es2`). On its own control `Combined.diamond99`, `tcone` drops an edge that `cone` keeps (`Combined.classFixed_view_dependence`).
- **L2 The link bridge: genuinely different proof, same shape.** `Ops.linkSem_iff_route` versus `Combined.linkSem_iff_routeG_cap`. This is the only view-specific ingredient the upper layers need.
- **L3 The semantic kit: template copy.** These are the 25 T-declarations of `Combined.Public` §1 (`gdsT UT cgT cesT routeT routeOptT ansAtT occT ClassT mem_UT UT_fbs agree_worldT agree_mkT rAnswer_eq_ansAtT possible_iffT yesTestT noTestT evalPossT DPlan.OKT occT_lt routeT_mono routeOptT_mono extremesT_yes extremesT_no evalPossT_correct`).
- **L4 The counted path: corrected copy, plus template copy, plus restatement.** `prepT`, `rdTOf`/`rdT_*`, `classBT_sound`, `solveCT_val`, `selectT`, `runT`/`runCore` against `prepC`, `rdOf`/`rd_*`, `classB_sound`, `solveC_val`, `selectC`, `runC`.
- **L5 T-only, about 200 declarations.** These are the clamp of ℓ, formula and organization admission in the primitive model P, request admission (the `blocked` outcomes), guarded (saturating) certificate arithmetic, NE expression mirrors of the certificate formulas, shape position counting, the run envelope, catalogue-tail invariance, the public resource contract (`publicT`, `PubOut`, retry/monotonicity) and delegation to the general route (`generalT`).

## 2. Shared, copied or different: the classification and its evidence

Relation words (also in `structure.json`):

- **template-copy**: the same definition or proof text after renaming, instantiated on `es2T` instead of `es2`. The statements are *not* definitionally equal.
- **restated-identical**: the same fact. The values are equal by `rfl`, so the T declaration is redundant.
- **corrected-copy**: the same code except for stated cost-accounting changes or admission.
- **expression-mirror**: an `NE` expression tree whose `eval` is a closed-form bound.
- **T-only**: no counterpart in `Ops`.
- **shared**: an `Ops` declaration that the T body uses directly.

Counts over the 295 named declarations of `Combined/Public.lean`:

| relation | number | where |
|---|---|---|
| template-copy | 59 | L3 (25), es2-dependent `rdT_*`, `classBT_sound`, `solveCT_val` and friends, length lemmas, costed views `tX`/`vX` |
| restated-identical | 17 | `rdT_{K, es1, regs, Sx_get, Ty_get, Sx_size, Ty_size, ld, SL, ax, ay, chs, feas, consOK, rankOK}`, `regOfT_val`, `isoBH` |
| corrected-copy | 19 | `prepT` (+ work lemmas, `prepBoundT`, `pbTcone`), `selectT` (+4), `runT`/`TOut` (+2), `preTE` (+1), `shapeT` (+1), `paramsT` |
| T-only | 200 | L5; about 45 of them are expression mirrors |

**Evidence for "template copy" (L3).** I applied a mechanical renaming (`es2→es2T, Uof→UT, cgOf→cgT, ces→cesT, route→routeT, …, ClassOK→ClassT`) to `Ops/Direct.lean:425–779` and diffed the result against `Combined/Public.lean:84–356`. Outside docstrings, the only differences are:
1. the bridge lemma (`linkSem_iff_route` becomes `linkSem_iff_routeG_cap … (cgT I sh)`);
2. one `unfold` (`reach` becomes `routeGCap`);
3. `compile_correct` becomes `Ops.compile_correct` (a namespace qualifier);
4. `DPlan.OKT` is moved and `p.OK` becomes `DPlan.OKT I sh p`.

Helpers that are *not* duplicated (`maskW*`, `presupOK_iff`, `DPlan`, `choices`, `anyNat(_iff)`, `mem_choices`, `compile_occ_lt`) are taken from `Ops`. The same diff over `Ops/Certified.lean:414–790` against `Combined/Public.lean:482–760` shows the same pattern. The two diff outputs were kept only in my scratchpad and are not in the workspace; the commands are reproducible from these line ranges.

**Evidence for "restated identical" (answers the open research question `ems42gcz`: yes).** `ce22/Checks.lean` elaborates `(rdTOf I sh CT).X = (rdOf I sh CT).X := rfl` for all 17 fields of `Ops.Ready` that the cone stage does not touch: `hgt K es0 es1 cbx cby regs Sx Ty ld SL ax ay chs feas consOK rankOK`. It also proves `isoBH I T = isoB I T := rfl`, and uses `Ops.rd_Sx_get` and `Ops.rd_feas` directly as proofs of the T statements. Note that `feas` is equal in value even though `prepT` charges more work for it.

**Evidence for "genuinely different" (L1).** In `ce22/Checks.lean`, `cone 4 diamond99 [0] [3] 2 ≠ tcone 4 diamond99 [0] [3] 2` holds by `decide`.

**Capped reach is *not* a semantic difference.** `routeT` uses `min ℓ n` reach rounds and `Ops.route` uses `ℓ`, but the release proves `Ops.route = routeGCap … es2 (cgOf …)` (`Combined.route_cap`). After the cap, the *only* semantic difference between the two kits is the edge list and what it induces: the variable list `UT` versus `Uof`, and the `fixed`/`iso` conditions of the class. Both views have the same `LinkSem`, so the edge list changes the intermediate view, not the answer. Shrinking the variable set is itself a design choice. The release also proves a third combination, `Combined.linkSem_iff_route_es2T`, which keeps the `es2T` edges compiled over `Ops`' variable list `Uof`.

**What is reused, not copied, inside L4 (critic's correction).** `solveCT_val` applies `Ops.solveC` itself, unchanged, to the shape `shR` (bound `min (clampL n ℓ) n`), and `classBT_sound` runs `Ops.classB` on `rdTOf`. Only their *proofs* are template copies: the code they reason about is shared.

**The corrected copies, and corrections that were not carried back.** `Combined/Public.lean` states its differences from `Ops` in docstrings (§3 at lines 397–410, §13 at lines 2235–2240), and I confirmed each one by reading the `Ops` code:
- `prepT` charges `nDesc + 1` for the materialized `List.range` in the feasibility test. The `fe` charge in `Ops.prepC` (`Ops/Certified.lean:381`) omits it.
- `selectT` charges the four list lengths it reads. The work term of `Ops.selectC` (`Ops/Certified.lean:901–912`) has no such term.
- `selectT` and `runCore` evaluate certificates as guarded `NE` expressions (`gsat`). `Ops.runC` wraps `prepBound p`, computed in unbounded `Nat`, as a literal (`Ops.preE`), and `selectC` computes `routeW n ℓ …` with `ℓ` as an unbounded factor.
- `isoBH` binds the inner candidate list once. The docstring says that under call-by-value the `isoW` charge of `Ops` "would not cover" the unbound version. That is an operational remark that the work model cannot express: the two are equal by `rfl`.

The critic found further T-side changes that my first list missed, all on the cost and admission side:
- §4 and §13: the solve step and the route certificate run on `min ℓ n` rounds. So **`runT`'s cost bound does not depend on ℓ, while `runC`'s grows with ℓ**.
- §9: `shapeT` counts its catalogue scan by position, so neither the answer nor the cost depends on the catalogue tail (`runT_tail`, `runT_tail_gen`). `Ops`' preflight evaluates `S.length` outside its counter.
- §10: `paramsT` adds charges for traversals that `paramsC` leaves uncounted.
- §§5–6 and §11: organization well-formedness (`wfC`), and admission in `Prep.prepare`'s order, with its own charges.
- §20: the public contract `publicT` and `generalT`.

None of these corrections is carried back to `Ops`. I did not check the history, so it is possible `Ops` was never meant to receive them. `Ops.runC_work_le` remains a true theorem *about its counter*, but by the release's own account that counter is a less faithful annotation than `runT`'s. `Combined.CostAudit` lists which charges of `runT` are derived in model P. It also records that `Ops.bOrC` (shared by both) is not a model-P upper bound.

## 3. What each body is for, and what is load-bearing

### 3.1 Dependency facts (from `trace_dependencies`, served reference index, complete)
- `Ops.possible_iff` is used only by `Ops.evalPoss_correct`, which is used by `Ops.runC_answered` and then `Ops.runC_work_le`. `Ops.runC` is used only by its own three theorems. **Nothing outside `Ops` depends on the `Ops` route-cone kit's answers**, except `Combined.Public.classT_of_classOK`, which uses `Ops.ClassOK` as a type.
- `Combined.Public.possible_iffT` has 104 transitive users. They include `publicT_answered`, `Cascade.Answer.requestDirect_agree`, `Form.pubRoute_spec`, `Cascade.askWith_sound_request`, `Cascade.ask` and `Audit`. **The T kit is the one the public `Cascade.ask` relies on.**

So the release carries a complete, self-contained `Ops` direct route that the public entry does not use, next to a T route that the public entry does use and that was built by copying the first.

### 3.2 Coverage
`ClassOK ⊆ ClassT` (`Combined.Public.classT_of_classOK`). Strictness is not proved in the release, and I did not prove it either (§6, O1).

### 3.3 The two routes never contradict each other, but neither covers the other as a run
- **Evaluators.** Both exactness theorems say the evaluator's verdict *equals the request's semantic answer* (`rSemanticAnswer`). Wherever both apply (on `ClassOK`), the verdicts are therefore equal. `CE22.Kit.verdicts_agree_on_classOK` states this for any applicable plans `p`, `q`. Off `ClassOK`, `Ops` makes no claim.
- **Runs (critic's correction).** Both runs are sound (`runC_answered`, `runT_answered`), so any two answers they give agree. But `ClassOK ⊆ ClassT` does **not** mean `runT` answers whenever `runC` does:
  - `runT` can return `blocked` (a malformed input, a missing or defective supply, an argument out of scope), where `runC`, which has no admission stage, may answer.
  - The two certificates differ in both directions, so for the same allowance `B` either run may be certified while the other is not.
  - At the level of runs, coverage is not monotone in either direction. This is argued from the code and was not computed: no witness input was built.
- (This settles the "do the kits answer differently" half of the Open question of research card `teg8q9ga`, for evaluators. Strictness remains open.)

### 3.4 Cost (for someone choosing which to use)
- New here (`ce22/MaskSpace.lean`): `UT_length_le : (UT I sh).length ≤ (Uof I sh).length` and `maskSpace_le : 2^|UT| ≤ 2^|Uof|`. The T view never enlarges the mask space the valuation plan scans. Only membership and length transfer between the two lists: the order differs, so mask bit positions are not comparable.
- `runT`/`publicT` carry a whole-run bound with word-range guards, clamping and admission, together with retry and monotonicity contracts in the allowance. `runC` has a whole-run bound of the same form, without admission and with the uncorrected annotations.
- **Recommendation to an application builder:** use `Combined.Public.publicT` (or `Cascade.ask`). Its class is at least as large (`ClassOK ⊆ ClassT`), though as a run it may refuse, by blocking or by certificate, an input that `runC` would answer (§3.3). It is the route the public theorems are about, it refuses malformed input instead of answering it, its cost bound does not depend on ℓ, its counter is the more faithful one, and it scans no more masks. Use the `Ops` names only as the reference for what the T copies do. Do not use `Ops` as an alternative entry.

## 4. A better organization, demonstrated in Lean

**Proposal.** Write the semantic kit (L3) and the es2-dependent preparation facts (part of L4) **once**, parameterized by the retained edge list `es`. The only view-specific obligation is a **link bridge**:

```
ViewBridge I sh es : Prop :=
  ∀ h W, Admissible I W → rank1 h → rank2 h → ∀ m,
    (∀ e ∈ es, e.gate.Holds W ↔ cgEval m (cgE I es e.gate)) →
    (LinkSem … ↔ ∃ b c, W.ref x = some b ∧ W.ref y = some c ∧ routeGCap I sh es (cgE I es) b c m)
```

Each cone then contributes one bridge theorem and nothing else. The release already took this step for the route layer only (`Combined.routeG`, `Combined.routeGCap`). The proposal finishes it.

**Done here (checked).**
- `ce22/Kit.lean`: `UE`, `gdsE`, `cgE`, `routeE`, `ansAtE`, `ClassE`, `ViewBridge`, and the generic `mem_UE`, `UE_fbs`, `agree_worldE`, `agree_mkE`, `rAnswer_eq_ansAtE`, **`possible_iffE`**. The two bridges are `bridge_es2T` (one line, from `linkSem_iff_routeG_cap`) and `bridge_es2` (from `linkSem_iff_route` and `route_cap`). The instances `possible_iffT_of_kit` and `possible_iff_of_kit` carry the **released statements copied verbatim**. For the T side, `possible_iffT_of_kit … = Combined.Public.possible_iffT … := rfl` also checks. The T objects are the kit at `es2T` *definitionally*, while the `Ops` objects need the one rewrite `route_cap`.
- `ce22/KitPlans.lean`: generic `yesTestE`, `noTestE`, `evalPossE`, `occE_lt`, `routeE_mono`, `extremesE_yes/no` and **`evalPossE_correct`**. Instances `evalPossT_correct_of_kit` and `evalPoss_correct_of_kit` carry the released statements, plus `verdicts_agree_on_classOK`.

**`lean_check` results** (build `1.0.1+lean4.36.0-1657eb89fad5eb75`, fresh elaboration, admission audit with no `sorryAx`):

| file | result | axioms |
|---|---|---|
| `ce22/Checks.lean` | ok, no diagnostics | `propext` |
| `ce22/Kit.lean` | ok; 2 style-linter warnings at line 198 (`<;>` could be `;`) | `propext`, `Classical.choice`, `Quot.sound` |
| `ce22/KitPlans.lean` (imports `Kit`) | ok, no diagnostics | `propext`, `Classical.choice`, `Quot.sound` |
| `ce22/MaskSpace.lean` | ok, no diagnostics (on the second attempt; the first failed on a `simpa` shape, now fixed) | `propext`, `Classical.choice`, `Quot.sound` |

The 25 L3 declarations of each side, about 270 lines in each file, become about 230 lines once, plus about 40 lines of instances. Adding a third cone would cost one bridge theorem.

**What should change (judgment).**
1. Move the generic kit into `Ops` (or a `Ops.View` module), parameterized by `es`. Define `Ops.*` and `Combined.Public.*T` as abbreviations at `es2` and `es2T`, and derive `possible_iff(T)` and `evalPoss(T)_correct` as one-line instances.
2. Delete the 17 restated-identical T declarations of §2, `isoBH` among them, in favour of the `Ops` declarations, which state the same facts.
3. Either carry the cost corrections of §2 back into `Ops.prepC`/`selectC`, or retire `Ops.runC` as a public-facing claim. Today it is an uncorrected copy that nothing outside `Ops` uses. I recommend parameterizing the counted pipeline by the cone stage (as a `Costed` edge filter with its work bound) and keeping a single `run`.
4. Keep the L5 public contract as it is. It is genuinely new and belongs to the route people use.

**Costs and risks of the proposal (where it could fail).**
- The cost side (L4) is harder to unify than the semantic side. `prepT` and `prepC` differ in charges, not only in the cone, so a shared pipeline must take the cone stage *and* the charge policy as parameters, or adopt the corrected charges for both. That changes the `Ops` certificates (`prepBound`), and with them any recorded numbers. I did not attempt this (O3).
- `nub` order matters for mask bit positions. A kit must take the list function as `Ops.nub`, never `List.dedup`, if mask values are to match the released ones (research card `ffwhk53f`, item 4).
- Names and documentation in other modules and the books cite `possible_iffT` and its kin. Abbreviations keep the names, so this risk is low.
- All the view-specific mathematics (transport through settlement, cone and tcone) sits inside the `ViewBridge` hypothesis. The kit removes duplication; it does not remove that work.

## 5. How well supported this is

| claim | support |
|---|---|
| L3 is a template copy of `Ops.Direct` | **machine-checked**: one generic proof yields both released statements (`Kit.lean`, `KitPlans.lean`). Also a textual diff. |
| 17 T field lemmas and `isoBH` restate `Ops` | **machine-checked** (`rfl`, `Checks.lean`). |
| The only semantic difference is the edge list | **machine-checked** in the sense that both kits are instances of one theorem whose only free input is `es` plus its bridge. `route_cap` is a release theorem. |
| `cone ≠ tcone` in general | **checked** on raw edge lists (`decide`). Not shown on a full admitted input. |
| The evaluators never contradict each other | **checked** (`verdicts_agree_on_classOK`). Trivial once both exactness theorems are in hand. As runs, neither covers the other: **argued, no witness** (O5). |
| `\|UT\| ≤ \|Uof\|` | **checked** (`MaskSpace.lean`). New. |
| `Ops` cost annotations are under-counts relative to T | **read, not proved.** Stated in release docstrings and confirmed by reading `Ops/Certified.lean`. Annotations are the trusted base, so no theorem can decide it. |
| `Ops` route is unused outside `Ops` | **index-checked** (`trace_dependencies`, complete). |
| The proposed organization is *better* | **judgment.** Supported by the kit actually compiling, and by the existing precedent (`routeG`/`routeGCap`). The cost-side unification is untested. |
| Case-bank evidence | **none drawn.** This is a structural claim about Lean code. The bank's case families do not bear on it, so under the guidance's firm rule these remain provisional conclusions pending independent draws and review. |

Independent review: a blind `cascade-critic` was given claims C1–C5 without my reasoning. Its verdict is in §8.

## 6. For the formalizer: precise open targets

- **O1 (strictness).** Construct `S I r sh h` with `ClassT S I r sh h ∧ ¬ ClassOK S I r sh h`. Hint: base it on `Combined.diamond99`. Make the cross edge's gate name a description `d` with `fb I d = none` (no fixed referent), so that `ClassOK.fixed` fails on `es2` while `es2T` drops that edge. Remaining obligations: a well-formed 4-blob organization, a catalogue whose link slot has those edges, and `Isolated`. Expect `decide` on concrete data to do most of the work.
- **O1′ (coverage gain is real for answers).** On such an input, `evalPossT` answers via `evalPossT_correct` while `Ops` has no theorem. Demonstrate with `publicT … = answered …` by `decide`/`native_decide` on the concrete input.
- **O3 (counted pipeline once).** State `prepG (cone : Costed-filter) (charges : Policy)` with `rdG_X` lemmas generic in the cone stage, and recover `rdT_X` and `rd_X` as instances. The 17 restated fields need no cone hypothesis at all.
- **O4 (bridge for any sublist).** Prove that `ViewBridge I sh es` holds for every `es` with `es2T ⊆ es ⊆ es2` (and any order-compatible filter between them). This would make the kit's hypothesis checkable for a future cone, not only for the two released ones. It is not attempted here. The likely route is `gwalk_tcone_iff` and `gwalk_cone_iff` together with monotonicity of walks in the edge list.
- **O5 (run-level non-monotonicity).** Exhibit concrete `S I r B` with `(runC S I r B).val.1 = .answered …` and `(runT S I r B).val.1 = .blocked …`. Candidates: ℓ = 0 with a vacuous supply, or an input failing `checkWF`. Conversely, exhibit one where `runT` is certified and `runC` is not, using a large ℓ: `runC`'s certificate grows with ℓ and `runT`'s does not.

## 7. For the archivist (nothing was written; recording is for you)

- Question `ems42gcz` is **answered yes** for all 17 untouched `Ready` fields and for `isoBH = isoB`, by `rfl` on build `1.0.1+lean4.36.0` (workspace `ce22-25843e`, `ce22/Checks.lean`).
- Finding `teg8q9ga`, Open item "one parameterized kit": **done for the semantic layer** (`ce22/Kit.lean`, `ce22/KitPlans.lean`: `possible_iffE`, `evalPossE_correct`, and both released pairs as instances). The cost-side kit is still open (O3).
- `teg8q9ga`, Open item "do the kits differ off ClassOK": **partly settled.** The evaluators never contradict (`verdicts_agree_on_classOK`). As runs, neither covers the other (§3.3; argued, witness open as O5). `cone ≠ tcone` on raw lists (`decide`). Strictness of `ClassOK ⊂ ClassT` on an admitted input is still open (O1).
- New fact: `CE22.MaskSpace.UT_length_le`.
- New observation (argued from the release's docstrings and code, not proved): the cost corrections in `Combined.Public` were not carried back to `Ops`, and the `Ops` direct route has no users outside `Ops`.

## 8. Independent review

I gave a blind `cascade-critic` claims C1–C5 and the declaration names, but not my reasoning. It wrote nothing. Its verdicts:

- **C1** (L3 is a renamed copy of `Ops.Direct`): **confirmed** by a side-by-side reading.
- **C2** (the cap is no semantic difference; the edge list is the only one): **confirmed**. It added that both views share `LinkSem`, and that `linkSem_iff_route_es2T` makes the variable-set choice optional. Both points are now in §2.
- **C3** (L4 copies with a short list of changes): **overstated.**
  - My list of changes was incomplete. The added items are in §2.
  - I had blurred proofs that are copied with code that is reused (`solveC`, `classB`). Corrected in §2.
  - "Less faithful" rests on the release's own docstrings and on reading the code. It is not proved.
- **C4** (the routes never conflict and differ only in coverage and cost): **confirmed for evaluators, overstated for runs.** Corrected in §3.3.
- **C5** (one kit yields both theorem pairs): **confirmed.**
  - It re-checked `Kit.lean`, `KitPlans.lean` and `Checks.lean`.
  - It confirmed by `rfl` that the kit's statements for `Ops.possible_iff` and `Ops.evalPoss_correct` are the released types.
  - It noted that all the view-specific mathematics lives inside `ViewBridge`, and that the cost layer is not unified.

It did not check `MaskSpace.lean`, `CostAudit`, the full text of §§5–20, or the history of `Ops`. It did not compute a witness of `runC` answering where `runT` blocks. That witness is target O5 in §6.

This review is one blind reader, not a full review. No case-bank draws were made (§5). Under the guidance's firm rule, every conclusion here is **provisional**.
