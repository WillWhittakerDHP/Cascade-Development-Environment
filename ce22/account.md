# How `Combined.Public` (the T-declarations) and `Ops` are organized relative to each other

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Workspace `ce22-3f45bb`, all files under `ce22/`.

## 0. How to read this account, and the schema of `structure.json`

There are four sections, one for each reader: what the two bodies are (§1), what is shared, copied or different (§2), what organization would be better (§3), and how well each judgment is supported (§4). §5 lists what is not established. §6 is a guide for each of the four readers.

`ce22/structure.json` (schema `ce22-structure/1`) has these keys:
- `modules`: what each relevant module contains.
- `layers`: the five layers L0–L5 used below.
- `pairs`: one entry per T declaration ↔ `Ops` declaration (or cluster). Each entry has
  - `rel` ∈ {`reused`, `rfl_equal`, `copy_subst` (the same text with names substituted), `copy_modified` (copied, then changed), `different`, `T_only`, `Ops_only`};
  - `diff`: the substitution or the difference;
  - `evidence` ∈ {`kernel` (closed by kernel computation), `elaborated` (a Lean proof checked in this workspace), `source_read`, `tool_index` (the release's reference index)}.
- `downstream`: who uses what.
- `claims` C1–C8, with the files that support them.
- `open`: what remains unsettled.

Lean written for this account, all of it in `ce22/` and all checked with `lean_check` against the build above:

| file | content | `lean_check` |
|---|---|---|
| `Kit.lean` | one view kit over an arbitrary retained edge list; both released kits recovered as instances | ok; 86 decls; axioms `propext, Classical.choice, Quot.sound`; 2 linter warnings (style), 0 errors |
| `Facts.lean` | 17 `rfl` field equalities `rdTOf`/`rdOf`, `isoBH = isoB`, `UT ⊆ Uof`, `runC`/`runT` verdict agreement | ok; 22 decls; standard axioms; no warnings |
| `Separation.lean` | an admitted, well-formed input where `es2T ≠ es2` and `ClassT` holds while `ClassOK` fails | ok; 35 decls; standard axioms |
| `SeparationRun.lean` | on that input `runT` answers *yes*, `runC` refuses (`decide +kernel`) | ok; standard axioms (no `ofReduceBool`) |
| `Admission.lean` | an input `prepare` blocks: `runT` returns `blocked`, `runC` answers (`decide +kernel`) | ok; standard axioms |
| `EdgeOpGap.lean` | `Ops.EdgeOp`'s contract does not give the pointwise walk preservation the bridge needs | ok; 9 decls; `propext` only |
| `Probe.lean` | scratch `#eval`s (compiled evaluation, not proof) | ok |

## 1. The two bodies, in one paragraph each

**`Ops`** (mainly `Ops/Direct.lean`, `Ops/Certified.lean`) is a *certified direct route* for one shape of request: "is the referent of `x` linked to the referent of `y` by a walk of 1…ℓ admitted, gated supplied edges?" It works as follows:
- It settles the admitted edges by context (`es1`) and prunes them with the route cone `Reduce.cone` between the candidate regions (`es2`).
- It compiles the gates of the retained edges over the unsettled bearer-level variables (`Uof`, `cgOf`) and evaluates reachability by bitmaps (`route`).
- It characterizes the possible answers as finitely many (choice, mask) pairs (`possible_iff`). It evaluates them by scanning all masks or only the two extreme masks (`evalPoss`, `evalPoss_correct`), on a class `ClassOK` that the counted check `classB` decides soundly.
- It wraps all this in a counted preparation (`prepC`), plan selection (`selectC`) and a run with a work certificate (`runC`, `runC_answered`).

**`Combined.Public`** builds `runT`/`publicT`, the same route with four changes:
1. The combined cone `Combined.tcone` replaces the route cone (`es2T`).
2. Reach is capped at `min ℓ n` rounds and ℓ is clamped to `2n+1`, so the certificate does not grow with ℓ.
3. An admission stage (`admT`, the diagnostics of `Prep.prepare`) precedes the run.
4. Certificate arithmetic is guarded to the machine word, and more of the cost is derived in an explicit primitive model P.

Its §1 ("T-view kit") restates the `Ops.Direct` development on the new view. `publicT` is what the public entry point `Cascade.ask` actually calls (via `Cascade.Answer.requestDirectExec`, `Form.Public.sideAskW`, `Cascade.Standin.HandoffExec.sideAsk`).

## 2. What is shared, what is copied, what is genuinely different

### 2.1 Shared (layer L0): used directly, not copied

Both bodies call the same `Ops` declarations for:
- request shape: `Shape`, `shapeOf`, `shapeOf_spec`, `presupOK`, `presupOK_iff`;
- choices: `choices`, `anyNat`;
- plans: `DPlan`;
- variables and compilation: `nub`, `gateVars`, `SLof`, `compile`, `compile_correct`, `compile_occ_lt`, `cg_mono`, `maskW*`;
- regions and settlement: `Reg`, `regList`, `es1`, `reg_iff`;
- walk translation: `gwalk_cwalk_ces`, `cwalk_gwalk_ces`;
- the witness world: `mkWorld_*`;
- the preparation record `Ready`, the class test `classB` and the **solver `solveC`/`routeC`** (T applies `Ops.solveC` unchanged to a shape whose bound is `min(clampL n ℓ) n`, `Combined.Public.shR`);
- `Selection`, `Trace`/`traceC`, the expression type `NE`, `cap`, `Params`/`paramsC`/`pOf`, `routeW`, `solveBound`.

`Combined.routeG` (`Combined/Request.lean:37`) abstracts the route over its edge list and compilation. `Ops.route` is its instance by `rfl` (`route_eq_routeG`), and the cap changes no value (`Combined.route_cap`, `routeG_cap`). This is the only place where the release already factors the two bodies.

### 2.2 Copied with substitutions (layers L1, L2, L3)

**L1 — view, class, answer field, plans** (`Ops/Direct.lean:248–779` ↔ `Combined/Public.lean:38–350`). Every T declaration here is an `Ops` declaration with four substitutions:
- `es2 ↦ es2T`, `Uof ↦ UT`, `cgOf ↦ cgT`;
- `route` (ℓ rounds on `es2`) ↦ `routeT := routeGCap` on `es2T`.

The 24 pairs are listed in `structure.json`, from `gdsT/gds` to `evalPossT_correct/evalPoss_correct`. A line diff after renaming finds 83% and 89% of the T lines identical. The rest are docstrings and the one call that differs.

The **first inference that does not transfer** is the walk-transport step in the request bridge: `Reduce.gwalk_cone_iff` versus `Combined.gwalk_tcone_iff`. Their statements are identical modulo `cone`/`tcone`. `Combined.linkSem_iff_routeG` is `Ops.linkSem_iff_route` with that one call replaced. Above the bridge, every step transfers verbatim.

**This is now a theorem, not an observation.** `ce22/Kit.lean` writes the development once:
- It works over an arbitrary retained list `E`, with one hypothesis `Faithful I sh E`: walks of `E` and of `es1` agree pointwise between candidate-region blobs, up to length ℓ.
- From it, `possible_iffV` and `evalPossV_correct` are proved once.
- The four released theorems are recovered as instances: `ops_possible_iff`, `ops_evalPoss_correct` (at `es2`, with `UV`, `ansAtV`, `evalPossV`, `OKV` equal to the `Ops` objects by `rfl`) and `T_possible_iff`, `T_evalPoss_correct` (at `es2T`, through `routeOptV_es2T`, which uses the release's `routeG_cap`).
- The view-specific proof obligations are exactly `faithful_es2` and `faithful_es2T`, each one line.

**L2 — counted preparation** (`Ops.prepC` ↔ `Combined.Public.prepT`):
- `prepT` is `prepC`'s code, filling the same `Ready` record, with the three differences its docstring states (`Public.lean:397–410`):
  1. combined cone `tconeP` on the clamped bound;
  2. `isoBH` instead of `isoB`;
  3. a larger feasibility charge.
- 85% of the normalized lines are identical.
- I checked by `rfl` that `isoBH = isoB`, and that 17 fields of the T-preparation are *definitionally* those of the `Ops` preparation (`ce22/Facts.lean`): `K, hgt, es0, es1, cbx, cby, regs, Sx, Ty, ld, SL, ax, ay, chs, feas, consOK, rankOK`.
- So the corresponding `rdT_*` lemmas restate `rd_*` lemmas. They are one fact stated twice, and they could be derived by `rd_X ▸ rfl`. This answers the open research question `ems42gcz` positively for these fields.
- The cone-dependent fields (`es2, gds, U, ces, occ, fbs, fixOK, isoOK, unate`) are genuinely different, and their lemmas are substituted copies (80% identical lines).
- `solveCT_val`, `routeCT_val` and `regOfT_val` restate `solveC_val` and friends for the reused solver.

**L3 — work bounds.** `prepT_work_eq/le` copy `prepC_work_eq/le` (74% identical). The `*_len` and `*_size` lemmas along `es2T ⊆ es2 ⊆ es1 ⊆ edges` are restated per view. The cone term differs:
- `pbCone` is linear in ℓ;
- `pbTcone` is derived in model P and is ℓ-free after the clamp.

### 2.3 Genuinely different

1. **The view.** `es2T ⊆ es2` is in the release (`Combined.es2T_sub_es2`); **strictness on an actual admitted input** is new here. `ce22/Separation.lean` builds:
   - a four-blob organization with the diamond and a cross edge;
   - a cross-edge gate that reads a description declared with two candidates (so it is not fixed);
   - a request linking `d0` (blob 0) to `d1` (blob 3) with ℓ = 2.

   Kernel `decide` proves:
   - the input is well formed and `prepare` admits the request;
   - `es2` has 5 edges and `es2T` has 4;
   - `gds = [2]` and `gdsT = []`.

   Hence **`ClassT` holds and `ClassOK` fails for every rank array** (`classT_strict`). The inclusion `classT_of_classOK` is strict, which `Combined.PublicClass` explicitly left unproved.
2. **Coverage of the runs is incomparable.**
   - On that input `runT` answers *determined yes* with the extremes plan, and `runC` refuses `outOfClass` (`SeparationRun.lean`, `decide +kernel`).
   - Conversely, `ce22/Admission.lean` gives a well-formed input whose supplied edges are not organization edges. `prepare` blocks it (`edgeNotInOrg`), so `runT` returns `blocked`, while **`runC` answers**, because `runC` has no admission stage.
   - By `Ops.runC_answered`, `runC`'s answer is still the semantic answer. The difference is the outcome contract, not soundness.
   - Where both answer, they agree (`Facts.lean`, `runC_runT_agree`, a two-line composition of the release's `runC_answered`/`runT_answered`).
3. **Variable sets and masks.** `UT ⊆ Uof` as sets (`Facts.lean`, `UT_sub_Uof`), but `nub`'s order differs, so mask bit positions differ. A mask for one view is not a mask for the other. Only the finite characterizations agree, on `ClassOK` (record `teg8q9ga`).
4. **Cost accounting.** All of the following are by reading; none is proved here:
   - `selectT` builds the route certificate on `min(clampL n ℓ) n` rounds as a guarded expression. `selectC` computes `routeW n ℓ …` with ℓ as a factor in unbounded arithmetic.
   - `selectT` charges four list lengths (`chs`, `ds`, `regs`, `ces`) that `selectC` reads outside its counter (`Ops/Certified.lean:901–912`, visible in the source).
   - `gsat` and `NE.satC` compute the same value (`gsat_val`, `NE.satC_val`) with different arithmetic and charge.
   - `prepT`'s docstring says the `isoW` charge of `Ops` would not cover `isoB` under call-by-value, and that `Ops`'s feasibility charge misses the materialized range. These are the author's claims, unchecked here.

   So the T copy carries cost corrections that were **not back-ported** to `Ops`. If they are right, `Ops.runC_work_le` is a theorem about a counter that under-counts.
5. **Outcome and contract.**
   - `TOut` is `RunResult` plus `blocked`, declared separately.
   - Only T has `publicT`/`PubOut` (allowance normalization, `classDecided`, monotonicity and retry lemmas), `generalT`, clamp invariance (`runT_clamp`) and catalogue-tail independence (`runT_tail`).
6. **Use.** By the reference index:
   - `Ops.runC` is used only by its own three theorems.
   - `Ops.possible_iff` and `Ops.evalPoss_correct` are used only on the way to `runC_answered`.
   - `Ops.prepC` and `Ops.selectC` are used only inside `Ops.Certified`.
   - `Ops.ClassOK` is used outside `Ops` once, by `classT_of_classOK`.
   - `publicT` has more than 100 transitive users, through `Cascade.ask`.

   **The `Ops` copy of L1–L4 is load-bearing only for `runC`, which nothing outside `Ops` uses.** This corrects the remark in `teg8q9ga` that "both copies are load-bearing".

### 2.4 An existing abstraction that was not, and could not be, used

`Ops/Catalogue.lean` defines `EdgeOp` (an edge operation with a preservation contract), with instances `settleOp`, `coneOp`, `settleThenCone` and, in `Combined/Op.lean`, `tconeOp`, `settleThenTcone`. Neither run uses it.

It also could not serve as the parameter of a shared kit as stated:
- its contract preserves `LinkQ`, which is the existence of *some* walk between the *unions* of source and target blobs;
- the bridge needs pointwise preservation, because the route starts from the region of the actual referent.

`ce22/EdgeOpGap.lean` proves that `LinkQ`-preservation does not imply pointwise preservation. Its witness: deleting `0→2` from `[0→2, 1→2]` with sources `{0,1}` and target `{2}`.

## 3. A better organization

**Recommendation.** One parameterized view kit (L1), with the cone-independent preparation facts stated once (L2). Keep the two counted runs only as long as both are wanted, and retire or re-derive `runC`.

1. **Introduce `Kit` as in `ce22/Kit.lean`.** It is parameterized by `E : List GEdge` and `Faithful I sh E`, with the class `ClassV … E`. Then:
   - `Ops.Direct`'s §§ View…evalPoss_correct become `abbrev`s or instances at `es2`;
   - `Combined.Public` §1 becomes the instance at `es2T`;
   - each new reduction (a third cone, a quotient) costs one pointwise walk lemma.

   Cost: about 60 declarations deleted or reduced to one line. Every name can be kept as an alias, so `Combined.Public` §§2–20 and `Cascade.ask` need no changes. `ce22/Kit.lean` shows the instances elaborate; nothing in the release was edited.
2. **Strengthen `EdgeOp`'s contract to the pointwise form** (`Faithful` for all sources, targets and k ≤ ℓ). `coneOp` and `tconeOp` already satisfy it by the lemmas they are built from. Then `Kit` can take an `EdgeOp` instead of a bare list, and `EdgeOp.seq` composes. Cost: one field changes; `settleOp` needs the pointwise `gwalk_ctx_iff`, which exists.
3. **State cone-independent preparation facts once.** Use `rdT_X := rd_X` (by `rfl`, `Facts.lean`) for the 17 fields. Better: split `prepC`/`prepT` into a shared prefix up to `Sx, Ty` and a view-dependent suffix, so the preparation is parameterized by its cone stage.
4. **Decide what `runC` is for.**
   - If it is a historical baseline, say so and keep it frozen.
   - If it is meant to stay certified, back-port `selectT`'s charges and either prove or retract the `isoB` and feasibility charge claims. Otherwise `runC_work_le` certifies an under-counting counter.
   - In either case, record the incomparability (§2.3.2): neither route covers the other.
5. **Do not merge the counted runs (L3–L4) into one generic run yet.** They differ in cost model (annotation versus model P), arithmetic (saturating versus guarded) and contract (admission). A generic run would need a cost-model parameter. That abstraction is not justified by two instances, one of them unused.

What this exposes:
- mask indexing is view-relative (`UT` ≠ a sublist of `Uof` in order), so no mask-level transfer exists between views;
- `ClassV` depends on `E`, so class membership is a property of the reduction, not of the request (`Separation.lean`).

A reader who expects the class to be about the request alone should be told this explicitly.

## 4. How well supported this is

- **Formal (checked here):**
  - the shared kit and the four instance theorems (C1);
  - the `rfl` field equalities (C2);
  - strict class inclusion and the operational separation on an admitted input (C3, kernel);
  - admission divergence (C4, kernel);
  - verdict agreement (C5);
  - `UT ⊆ Uof` (C6);
  - the `EdgeOp` gap (C7).

  These are as strong as the build they were checked against. Lean's kernel closed C3 and C4 by computation on concrete inputs. They are existence results, not frequencies.
- **Reference index (complete answers from the served index):** who uses what (C8). One list (`publicT`'s users) was truncated at 80, but the conclusion needs only that it is non-empty.
- **By reading, with a token-renamed line diff:** the copy percentages and the L2/L3 substitutions. The cost-accounting differences (§2.3.4) rest partly on docstrings by the release's author and are not proved.
- **Independent review:** the specialist `cascade-architect` was dispatched with the declarations only, not my conclusions. It reached the same structural verdict independently and found no disagreement (§7). No case-bank draws were made; this is a structural question about the Lean and the bank does not bear on it. By the project's rule, these conclusions are therefore *provisional* until independently reviewed at their stated scope.
- **Prior memory:** records `teg8q9ga` (finding, argued) and `ems42gcz` (open question) reached the template observation by reading and shape search. This account:
  - proves the parameterization that `teg8q9ga` left open;
  - answers `ems42gcz` for 17 fields;
  - answers `teg8q9ga`'s second open question (`es2T ≠ es2` on an admitted input, with strictness of the class and divergent runs);
  - corrects its "both copies are load-bearing".

## 5. What I could not establish

- Whether `Ops`'s `isoB` and feasibility charges really under-count (the claims in `prepT`'s docstring), and so whether `runC_work_le` means what it says under model P.
- Whether, on admitted inputs, "`runC` answers ⇒ `runT` answers" holds. The certificates and preflights differ, so it might fail for resource reasons. I have neither a proof nor a counterexample.
- Whether `classB` decides `ClassT` (or `ClassOK`) completely; only soundness is proved, in both bodies.
- A generic counted layer (prep/select/run parameterized by a cone stage and a cost model). It was not attempted; §3.5 argues against doing it now.
- Formal proof that the rest of `Combined.Public` §§5–20 is T-only. This rests on reading and name search.

## 6. For each reader

- **Teacher.** Explain it as *one argument, two reductions*:
  - The answer field of a link request is a finite search over (choice, mask), *once the retained edges preserve every bounded walk between the candidate regions*. That is the `Faithful` hypothesis.
  - The route cone and the combined cone both satisfy it, by `gwalk_cone_iff` and `gwalk_tcone_iff`.
  - The combined cone keeps fewer edges, so fewer gates must have fixed descriptions, so more requests are in class (`Separation.lean` is a 4-blob picture of this).
  - The public route adds admission and an ℓ-free certificate. Neither route covers the other (`Admission.lean`).
- **Formalizer.** The missing results, stated precisely:
  1. **Back-port the kit.** Replace `Ops.Direct` §§ View…evalPoss_correct and `Combined.Public` §1 by `CE22.Kit` and its instances (as in `ce22/Kit.lean`).
  2. **Pointwise `EdgeOp`.** Add the field `preservesAt : ∀ I W, Premise I W → ∀ n ℓ S T es k a z, a ∈ S → z ∈ T → k ≤ ℓ → (GWalk W n (run I n ℓ S T es) k a z ↔ GWalk W n es k a z)` and derive `preserves` from it.
  3. **Shared preparation prefix.** `prepC = prepWith coneStage` and `prepT = prepWith tconeStage`, with `rd_X` proved once for the cone-independent fields.
  4. **Settle the cost claims.** Either `prepC_work_le` with `isoB`'s call-by-value cost under model P, or a counterexample showing `isoW` is exceeded.
  5. **Coverage under admission.** `∀ S I r B, isReady (prepare S I r) → (∃ v pl C tr, runC … = (.answered v pl C, tr)) → ∃ B', runT … B' answers`, or a counterexample.
- **Archivist.**
  - Refines `teg8q9ga`: the parameterized kit exists (C1); `es2T ≠ es2` and `ClassOK ⊊ ClassT` on an admitted input (C3); the runs diverge both ways (C3, C4); the `Ops` copy is used only by `runC` (C8).
  - Answers `ems42gcz` (yes, by `rfl`, for 17 fields and `isoBH`).
  - Adds the `EdgeOp` contract gap (C7).
  - Cost back-port questions remain open (§5).
  - Note: per the study rules I recorded nothing.
- **Investigator applying this.**
  - Use the T body: `Combined.Public.publicT` (or `runT`) is the live, admitted, ℓ-free route, and `runT_answered` / `publicT_sound` give verdict = semantic answer.
  - Your request must have the supported shape: presupposition `tt` or a conjunction of `denotes` atoms on the two arguments, and body one link slot.
  - Your supply must pass `prepare` (supplied edges must be organization edges).
  - Gates on retained edges must read fixed descriptions; the T class is larger.
  - To reuse the evaluator with your own edge reduction, prove one pointwise walk lemma for it and instantiate `CE22.Kit`. You need not rebuild the possibility characterization.
  - Do not use `Ops.runC` as a substitute for `runT`. It skips admission and its cost counter is the less audited one.

## 7. Independent specialist report and reconciliation

I dispatched the specialist `cascade-architect` (participant `architect-13`) in COMPARE + CRITIQUE mode. It received the declarations and source paths only, none of my conclusions. Its structural file is `ce22/architect/report.md`; it wrote no Lean.

**It agrees, independently, on these points.**
- The answer field and the preparation are copies under the substitution {es2↦es2T, gds↦gdsT, Uof↦UT, cgOf↦cgT, ces↦cesT, occ↦occT, route↦routeT, ansAt↦ansAtT, ClassOK↦ClassT, …}. `compare_unfolded` gives the same term up to {ClassOK→ClassT, Uof→UT, ansAt→ansAtT} for `possible_iff`/`possible_iffT` and for `evalPoss_correct`/`evalPossT_correct`.
- For the answer field, the first non-transferring step is `gwalk_cone_iff` → `gwalk_tcone_iff` (Direct l.393 against Request l.69).
- `ClassT`, `TOut`/`PubOut` and `runT` are genuinely different.
- The `Ops` certified pipeline has no consumers outside `Ops`. `Ops.ClassOK → classT_of_classOK` is the only edge leaving it, and `classT_of_classOK` itself has 0 users.
- Recommendation C1 (one view-generic answer-field theorem; keep the class view-relative) is my §3.1. C2 (a shared preparation skeleton with separate work theorems, plus back-porting or flagging the cost corrections) is my §3.3–3.4. C3 (keep the runs separate) is my §3.5.

**It adds.**
- Two further first non-transferring steps:
  - `rd_es2` → `rdT_es2`, which needs `tconeP_val`, `tconeC_eq` and `es2T_clamp`; every cone-dependent `rdT_*` rests on it;
  - `selectC_cert` → `selectT_cert`, which needs `gsat_val`, `solveE'_eval` and `routeWE_eval`. The plan logic of `selectC`/`selectT` is identical; only the accounting differs.
- Chokepoints: T users leave `Combined.Public` only through `publicT_answered` and `publicT_work_le` (to `Cascade.Answer.requestDirect_agree`, `HandoffExec.sideAsk_spec` and `Form.sideAskW_work_le`). `runT` and `prepT` are used only inside `Combined.Public`. `possible_iffT` has 104 transitive users.
- The observation that `Combined.routeG` abstracts the compilation but not the view, so `linkSem_iff_routeG` is itself a copy. This is consistent with my §2.2.

**Where my work goes further than its report.**
- It lists strictness of `ClassOK ⊂ ClassT` as open. `ce22/Separation.lean` settles it (kernel), and `SeparationRun.lean`/`Admission.lean` show the runs diverge in both directions.
- It proposes the generic theorem; `ce22/Kit.lean` proves it and recovers the four released theorems.
- It did not read `Ops/Catalogue.lean`. The `EdgeOp` gap (§2.4) is mine alone and has had no second reading.

**No disagreement** was found on any point both of us examined. Neither of us verified the `isoB` under-charge claim. `inspect_definition` timed out for the architect, so its proof-edge claims rest on reading the source; mine rest on reading plus the Lean above. Its review counts as an independent *reading*. It is not an independent check of my Lean, which stands on `lean_check` alone.
