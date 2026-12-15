# What an application that asks only `which` questions must carry from Cascade 1.0.1

*CE-22 structural account. Modes: TRACE, COMPARE, CRITIQUE, APPLY. Depth: full.*

**The objective, as read here.** An application builds its own inputs (`Cascade.Input`: one interpreted organization with descriptions, constraints and laws) and asks of them only `which κ p` questions: *which declared descriptions x satisfy κ(x) ∧ p(x)?* The question is what such an application must carry: which modules it imports, which hypotheses it must discharge, how much work each question costs, which entry points serve it and which do not.

**The answer in five lines.**
1. The mathematics such an application needs is three things: one *contract* (`Cascade.Answer.WhichCorrect`), one *procedure* (the relevance closure `Inquiry.closureRun`, run once for each description on the input extended by one law), and one *bridge* between them (`Inquiry.possible_whichQ_iff` together with `Inquiry.closureRun_sound` and `Inquiry.closureRun_complete`). Everything else in the public entry is packaging: dispatch, policies, fallbacks, the Reply type for thirteen settings.
2. The application has one real obligation: `I.checkWF = true`, once per input. The scope check `Inquiry.whichOK` is not needed for the answers of the question-directed route to be correct (**proved**: `CE22.whichStatus_agree_wf`). It is needed only by the present proofs of the reference fallback and of the joint-family enumerator.
3. A new entry, `CE22.whichDirect` (**proved** correct by `CE22.whichDirect_correct`), answers every `which` question about a well-formed input exactly. It does no validation, sets no allowance and never declines. Its warrant closure is 1,032 own declarations; the warrant closure of `Cascade.ask_sound_which` is 8,303. Its import closure is 31 release modules; that of `Cascade.Checked`, the release's own entry for inputs checked once, is 154.
4. **Import, requirement, work and speed come apart.** The direct entry spares imports and obligations. On the one tiny input measured it was not faster: about 1.7 ms against 1.5 ms per question, both dominated by the search. Every entry point carries 745–746 Mathlib modules at build time, though the computation touches one of them (`Mathlib.Data.List.Defs`) and the warrant 32.
5. One entry the public path does not serve: the joint answer-set family (`Inquiry.whichFamily`). Its correctness theorem had an undischarged candidate hypothesis. `CE22.possibleAnswers_cover` (**proved**) now discharges it from any correct status list.

---

## 0. Schema of `ce22/structure.json` (read this first)

`structure.json` is one JSON object with these keys:

| key | content |
|---|---|
| `schema` | `"ce22-structure-1"` |
| `provenance` | build id, source archive and manifest hashes, reference index id and time, memory head, date |
| `declarations` | list of `{id, name, kind, module, lines, role, origin}`. `origin` is `release` (Cascade 1.0.1) or `workspace` (experimental Lean in `ce22-7a420f`; in no reference index). `id` is the full Lean name. |
| `modules` | list of `{name, imports_own, imports_mathlib_direct}`: the release modules in the direct entry's import scope and their direct imports, as Lean's environment header reports them |
| `edges.extracted` | `{id, from, to, kind, call}`. `kind` ∈ `statement`, `proof`, `body`, `import`, `auxiliary`. `call` names the exact instrument call (see Reproduce, §4) whose output contains the edge. These are instrument facts. |
| `edges.interpreted` | `{id, from, to, relation, evidence, argument, rests_on}`. `relation` ∈ `computation`, `warrant`, `precondition`, `discharges`, `shares-argument`, `specializes`, `instance-of`, `common-generalization`, `separated-by`, `needs`, `does-not-need`, `reverse-to`. `evidence` ∈ `proved`, `computed`, `checked on finite cases`, `argued`, `supplied`. `argument` names a paragraph of §5 or §6 (e.g. `I3`, `F2`). `rests_on` lists extracted edge ids, Lean declarations or cards. These are judgments. |
| `measures` | the four economies kept apart: `import_closure`, `declaration_closure` (modes `computation` and `everything`), `obligations`, `work_per_question` (argued), `observed_time` (measured, with environment) |
| `entry_points` | `{name, serves, spares, carries, obligations, verdict}` for each candidate entry |
| `obligations` | `{hypothesis, of, discharged_by, when, evidence}` |
| `coverage_gaps` | what no instrument saw |
| `directions` | grouped by consumer |

The two edge lists are never merged. A drawing should render `extracted` and `interpreted` differently. Every interpreted edge leads, through `argument`, to the numbered paragraph that makes its case.

---

## 1. Provenance

- Release **1.0.1**; build `1.0.1+lean4.36.0-1657eb89fad5eb75`; Lean 4.36.0 (commit 611c117bfaf7).
- Source archive sha256 `aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2`; native manifest sha256 `385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6`.
- Reference index `CASCADE-REF-INDEX-1` for that build, generated 2026-12-07T20:33:22Z (extractor `DeclTrace.body.lean` sha256 `e27e14f1…`).
- Research memory head `c0a5e03eee64b77e12c8a4312f15c1939ec2c9f1` (1,541 records; valid).
- Workspace `ce22-7a420f` (branch `lab/ce22-7a420f`, created from main `1c73a650…`), not published. Date 2026-12-15.
- Source files read, with their sha256: `LEAN/Cascade/Answer/Which.lean` (`323f5ce5…`), `LEAN/Inquiry/Which.lean` (`c1907d8b…`), `LEAN/Cascade/Ask.lean` (`3008777c…`), `LEAN/Cascade/Answer/Setting.lean` (`4c5e3811…`), `LEAN/Cascade/Checked.lean` (`d2d1af48…`), `LEAN/Inquiry/Closure.lean` lines 1–60 (`04c65bed…`).

## 2. Declarations

**Release, the spine** (module · lines · role):

| Declaration | Module | Lines | Role |
|---|---|---|---|
| `Inquiry.WhichHolds` | Inquiry.Which | — | meaning: x is an answer in interpretation W (x < nDesc ∧ κ x ∧ p x) |
| `Inquiry.withWhich`, `Inquiry.whichLaw`, `Inquiry.whichQ` | Inquiry.Which | — | reduction: append the law λx. κ x ∧ p x; description x's status is the polar question "law ℓ [x]?" |
| `Inquiry.admissible_withWhich_iff` | Inquiry.Which | — | appending the law leaves the admissible family unchanged (needs checkWF) |
| `Inquiry.possible_whichQ_iff` | Inquiry.Which | — | bridge: the polar status question's possible answers are exactly "some admissible W makes x an answer / not an answer" |
| `Inquiry.whichOK` | Inquiry.Which | — | scope check: κ and p use one bound description `v 0` and existing laws |
| `Cascade.Answer.statusSem` | Cascade.Answer.Which | — | declarative status of x (noncomputable, classical) |
| `Cascade.Answer.WhichCorrect` | Cascade.Answer.Which | — | **the contract**: the status list equals [(x, statusSem x) for x < nDesc] |
| `Cascade.Answer.whichCorrect_functional` | Cascade.Answer.Which | — | the contract allows one answer per question |
| `Inquiry.closureRun` | Inquiry.Closure | — | **the procedure**: relevance closure for a polar question, optional state allowance |
| `Inquiry.closureRun_sound` | Inquiry.Closure | 787–797 | every verdict is `semanticAnswer` (needs acyclicity) |
| `Inquiry.closureRun_complete` | Inquiry.Closure | 835–844 | with no allowance a verdict is always returned (needs acyclicity) |
| `Cascade.checkWF_acyclic` | Cascade.Pipeline | — | checkWF implies acyclicity |
| `Cascade.Answer.closureStatus`, `statusList`, `whichExec` | Cascade.Answer.Which | — | the `which/status` computation (allowance `some n`) |
| `Cascade.Answer.statusExec` | Cascade.Answer.Which | — | reads the outcomes: answer if all are verdicts, otherwise decline at the first stop |
| `Cascade.Answer.closureStatus_verdict` | Cascade.Answer.Which | — | a closure verdict on x is statusSem x (needs checkWF only) |
| `Cascade.Answer.statusExec_correct` | Cascade.Answer.Which | — | assembly: per-description agreement gives WhichCorrect |
| `Cascade.Answer.whichStatus_agree` | Cascade.Answer.Which | 208–211 | route warrant, with `hp : checkWF ∧ whichOK` |
| `Cascade.Answer.whichReferenceExec`, `whichReference_agree`, `status_verdict_eq` | Cascade.Answer.Which | — | reference fallback (`Reference.runPolar` per description) and its warrant (uses whichOK) |
| `Inquiry.whichStatus`, `whichStatus_sound`, `whichStatus_complete` | Inquiry.Which | — | the reference status list and its theorems |
| `Cascade.Answer.validateWhich` | Cascade.Answer.Which | — | validation: checkWF, then whichOK |
| `Cascade.Answer.whichStatusRoute`, `whichReferenceRoute`, `whichRoutes`, `Setting.which`, `Setting.Account.which` | Cascade.Answer.Which | — | packaging as a setting value |
| `Cascade.askIn`, `Cascade.askIn_sound`, `Setting.askWith_sound`, `Cascade.Answer.dispatch` | Cascade.Answer.Setting / Contract | — | generic entry, sound for every setting |
| `Cascade.ask`, `Cascade.askWith`, `Cascade.Ask`, `Cascade.Reply`, `Cascade.AskPolicy` | Cascade.Ask | — | public entry over 13 settings |
| `Cascade.ask_sound_which` | Cascade.Ask | 359–360 | public soundness for `which` |
| `Cascade.CheckedInput`, `Input.checked`, `CheckedInput.askWhich`, `askWhich_eq` | Cascade.Checked | — | the release's entry that checks an input once and serves many questions |
| `Inquiry.whichFamily`, `Inquiry.whichFamily_correct` | Inquiry.Which | — | joint answer-set family enumerator (capped, exponential), with hypothesis hC |
| `Inquiry.Examples.which_marginals_lose_joint` | Inquiry.Countermodels | 434–501 | the status list does not determine the joint family (IA vs IB) |

**Workspace (experimental, `ce22-7a420f`, all proved):**

| Declaration | File | Role |
|---|---|---|
| `CE22.whichStatus_agree_wf` | ce22/WhichDirect.lean | route warrant without whichOK |
| `CE22.whichDirect`, `CE22.closureStatus_none`, `CE22.whichDirect_correct` | ce22/WhichDirect.lean | direct entry: no validation, no allowance, no decline; correct for every well-formed input |
| `CE22.WfInput`, `.which`, `.which_correct` | ce22/WhichDirect.lean | checked-input form without importing Cascade.Ask |
| `CE22.askIn_which_sound` | ce22/WhichDirect.lean | generic-entry soundness at Setting.which |
| `CE22.Min.statusSemMin`, `WhichCorrectMin`, `whichMin`, `whichMin_correct` | ce22/WhichMin.lean | the same entry, importing only Inquiry.Which and Inquiry.Closure |
| `CE22.statusSemMin_eq`, `whichCorrectMin_iff`, `whichMin_eq_whichDirect` | ce22/Bridge.lean | `rfl` bridges: the minimal contract *is* the release contract |
| `CE22.askWith_which_eq_direct` | ce22/Bridge.lean | whenever the public entry answers, under any policy, it answers `whichDirect` |
| `CE22.checkedWhich`, `checkedWhich_correct` | ce22/Bridge.lean | the direct entry over the release's `CheckedInput` |
| `CE22.possibleAnswers`, `ofPoss_yes`, `possibleAnswers_cover`, `whichFamily_direct_correct` | ce22/Joint.lean | discharges whichFamily_correct's candidate hypothesis |

## 3. Edges

The full lists are in `structure.json` (`edges.extracted`: 49 edges; `edges.interpreted`: 24 edges; 59 declarations; regenerate with `python_script(script="ce22/gen_structure.py")`). The spine, with ids:

*Extracted:*
- X1 `whichStatus_agree` —statement→ `Inquiry.whichOK`, `Cascade.Input.checkWF`, `whichExec`, `WhichCorrect` (inspect_definition `type_refs`).
- X2 `whichStatus_agree` —proof→ `closureStatus_verdict`, `statusExec_correct`, `And.left` (inspect_definition `value_refs`). `And.right` does **not** occur. That is the extracted face of finding F1.
- X3 `closureRun_sound` —statement→ `FinHigraph.acyclicCheck`, `semanticAnswer` (inspect_definition).
- X4 `closureRun_complete` —proof→ `closureRun_sound`, `closureCore_none_verdict` (inspect_definition).
- X5 `ask_sound_which` —statement→ `Cascade.ask`; —proof→ `askWith_sound_which`, `AskPolicy.default` (inspect_definition).
- X6 `CheckedInput.askWhich` —body→ `Setting.which`, `dispatch`, `AskPolicy.toSearchPolicy`, `Reply.which`, `CheckedInput.validateWhich`; —statement→ `AskPolicy`, `Reply` (trace_dependencies uses, probe).
- X7 used_by `WhichCorrect` (15 direct users, complete), including `CheckedInput.askWhich_eq` (in_value) and `ask_sound_which` (in_type) (trace_dependencies used_by, index).
- X8 imports: `Inquiry.Which ← Inquiry.Schema ← {Inquiry.Basic, Cascade.Answer.Field}`, `Inquiry.Basic ← Cascade.Core ← {15 modules}`, `Inquiry.Locality ← Inquiry.Which`, `Inquiry.Apparent ← Inquiry.Locality`, `Inquiry.Closure ← Inquiry.Apparent`, `Cascade.Answer.Which ← {Answer.Search, Answer.Unary, Inquiry.Which, Inquiry.Closure}`, `Cascade.Checked ← Cascade.Ask`, `Cascade.FinHigraph ← 19 Mathlib modules` (ce22/MeasureLib.lean, environment header; source_read for Answer/Which, Checked, Ask).
- X9 declaration references from all 276 declarations of `Inquiry.Locality`, `Inquiry.Apparent` and `Inquiry.Closure` into `Inquiry.Which` / `Inquiry.Schema` / `Answer.Field` / `Cascade.Core`'s extra modules: **none**. Into `Inquiry.Basic`: exactly one, `Inquiry.local_eq_semanticAnswer → Inquiry.run_eq_runPolar` (lean_snippet, §4 call R6).

*Interpreted (selection):* computation (`whichDirect` → `closureRun` per description on `withWhich`); warrant (`whichDirect_correct` → `closureRun_complete`, `closureStatus_verdict` → `possible_whichQ_iff`); `does-not-need` (`whichStatus_agree` ↛ `whichOK`, proved); `discharges` (`possibleAnswers_cover` → hC of `whichFamily_correct`, proved); `specializes` (`askIn_which_sound` → `askIn_sound`, proved); `reverse-to` (`Inquiry.Locality` → `Inquiry.Which` import, argued on computed evidence).

## 4. Reproduce

All in workspace `ce22-7a420f`, with `commission: "CE-22"`, `participant_id: "investigator-23"`.

- R1 `lean_check(files=["ce22/MeasureAsk.lean"])`: declaration closures from the `Cascade.Ask` scope: `whichExec`, `whichReferenceExec`, `validateWhich`, `askIn`+`Setting.which`, `ask`, `WhichCorrect`, `whichStatus_agree`, `whichReference_agree`, `ask_sound_which`, `whichFamily(_correct)`, `whichStatus(_sound)`.
- R2 `lean_check(files=["ce22/imp/Baseline.lean","ce22/imp/InquiryWhich.lean","ce22/imp/InquiryClosure.lean","ce22/imp/AnswerSetting.lean","ce22/imp/AnswerWhich.lean","ce22/imp/Ask.lean","ce22/imp/Checked.lean","ce22/imp/Public.lean","ce22/MeasureEntries.lean"])`: import closures of the entry modules, and declaration closures of the CE22 entries and of `CheckedInput.askWhich(_eq)`, `whichRoutes`, `Setting.which`, `closureRun(_sound,_complete)`, `possible_whichQ_iff`.
- R3 `lean_check(files=["ce22/MeasureLib.lean"])`: Mathlib modules touched; own modules importing Mathlib directly; the own-module import graph of the direct entry.
- R4 `lean_check(files=["ce22/Run.lean"])`: outputs on `Inquiry.Examples.IA`/`IB` and the timings.
- R5 `lean_check(files=["ce22/WhichDirect.lean","ce22/WhichMin.lean","ce22/Bridge.lean","ce22/Joint.lean","ce22/MeasureLib.lean"])`: the proofs (check id `894c1944f318498e83716c1d02ffd906`).
- R6 `lean_snippet`: scan of `Inquiry.Locality/Apparent/Closure` for references into `Inquiry.Which` and the aggregator modules (code in `structure.json` → `reproduce.R6`).
- R7 `lean_snippet`: `example : IA.checkWF = true := by decide`; `IB.checkWF = true := by rfl`; `Inquiry.whichOK IA κw pw = true := by decide` (all pass).
- `inspect_definition` on `Cascade.Answer.whichStatus_agree`, `Inquiry.closureRun_sound`, `Inquiry.closureRun_complete`, `Cascade.ask_sound_which`, `Inquiry.Examples.which_marginals_lose_joint`; `trace_dependencies(Cascade.Answer.WhichCorrect, used_by)`; `trace_dependencies(Cascade.CheckedInput.askWhich, uses)`.

**The closure instrument** (`ce22/Closure.lean`) walks compiled references inside the project's own modules. It records library modules it reaches without entering them. *Mode `everything`* follows each constant's statement and value, proofs included. *Mode `computation`* does not enter theorems, follows definitions' values, and maps inductives to their constructors. Proof terms inside definition bodies, such as the `agree` fields of `Route`, are still followed, so this mode over-approximates what evaluation unfolds. "Own" counts include the workspace module being measured where the root lives there; the tables below subtract it.

## 5. Interpretation

**I1. Computation (body edges).** Answering `which κ p` about I is, by every route the release has, `nDesc` independent polar searches. Each runs on the input `withWhich I κ p` (I with one law appended) and asks the polar question `whichQ I x`, "does law ℓ hold of description x?". Under `which/status` and `whichDirect` the search is `Inquiry.closureRun`. Under the fallback it is `Reference.runPolar`. The rest of the computation is bookkeeping: `statusExec` reads the outcomes, `validateWhich` and the class tests evaluate `checkWF` and `whichOK`, and `dispatch` tries the routes in order. *Evidence: extracted bodies (source_read of Cascade/Answer/Which.lean; R1 computation closures). The reading "the rest is bookkeeping" is argued from those bodies.*

**I2. Warrant (statement and proof edges).** The license for trusting a status list rests on three facts and one assembly:
- (a) `possible_whichQ_iff` (199 own declarations, 10 modules) says that, on a well-formed input, the polar status question has `yes` possible iff some admissible W makes x an answer, and `no` possible iff some admissible W does not. It uses `admissible_withWhich_iff`: laws never restrict interpretations.
- (b) `closureRun_sound` (964 declarations, 17 modules) says every closure verdict is `semanticAnswer` on an acyclic organization.
- (c) `closureRun_complete` says that with no allowance a verdict always comes back.
- (d) `closureStatus_verdict` combines (a) and (b) into "a verdict on x is `statusSem x`", and `statusExec_correct` assembles the per-description facts into `WhichCorrect`.

*Evidence: proved (release theorems, read with inspect_definition; recombined in CE22 files that elaborate).*

**I3. Where computation and warrant meet.** They meet at one term: `semanticAnswer (withWhich I κ p) (whichQ I x)`, the declarative polar answer of the status question. The computation produces it (closureRun_sound and complete). The warrant translates it to `statusSem I κ p x` (possible_whichQ_iff). Nothing else is shared. The `which` meaning reaches the polar machinery only through the appended law. *Argued from X2–X4 and the proof of `closureStatus_verdict`.*

**I4. Obligations: who discharges what.**
- `I.checkWF = true`, **once per input value.** It gives acyclicity (`checkWF_acyclic`) for (b) and (c), and the law-conservativity behind (a).
  - In `Cascade.ask` it is evaluated by validation and again by each tried route's class test. That is at least twice per question and three times when the fallback runs (argued from `validateWhich`, `whichStatusRoute.cls`, `whichReferenceRoute.cls`, `dispatch`).
  - In `CheckedInput.askWhich`, validation is replaced by `C.wf`, but the class tests still evaluate `checkWF` (the module docstring says so).
  - In `CE22.whichDirect`, `CE22.WfInput.which` and `CE22.checkedWhich`, the caller discharges it once, as a proof. `checkedWhich` reuses the release's `CheckedInput` and so carries `Cascade.Checked`'s imports.
  - For inputs built as constants, `decide`/`rfl` discharges it in the kernel (checked on finite cases: IA, IB; R7).
  - It is a property of one value. `Cascade.restOK_reads_org` and `Cascade.wellFormed_reads_μ` show that changing any field invalidates it.
- `Inquiry.whichOK I κ p = true`, **per question.** It is discharged automatically by validation in `ask` and `askWhich`. It is *not* used by the status route's warrant (**proved**, F1). The present proofs of `whichReference_agree` (through `status_verdict_eq` → `checkWF_withWhich`) and of `whichFamily_correct` (hypothesis `hw`) use it.
- **Acyclicity of the organization** is discharged by checkWF; nobody supplies it separately.
- **The allowance** is not a hypothesis of any warrant. It only adds `decline` outcomes (`whichStatus_declines_resource`). `whichDirect` drops it and gains totality (`closureStatus_none`), with no bound on work.
- **The candidate hypothesis hC of `whichFamily_correct`** ("C contains every possible answer"): in the release, the caller discharges it by hand. With `CE22.possibleAnswers_cover`, any correct status list discharges it (**proved**).
- **`hall`** of `whichFamily_correct` (every enumerated run returned a verdict) is a runtime Boolean the caller tests.

**I5. Where `whichOK` is used.** `whichStatus_agree` takes `hp : checkWF ∧ whichOK` and uses only `hp.1`. The extracted proof term references `And.left` and not `And.right` (X2), and `CE22.whichStatus_agree_wf` elaborates without the conjunct. `whichOK` is used once in `whichReference_agree` (via `status_verdict_eq … hp.2`) and once in `whichFamily_correct` (via `checkWF_withWhich`, which needs the appended law in scope for `run_eq_runPolar`). It is used in the class tests `cls` of both routes and in `validateWhich`. *Evidence: proved for the status route (F1); extracted for the others (source read); whether the reference route needs it mathematically is open (O2).*

**I6. Necessity.** The one hypothesis the direct entry carries, `checkWF`, is a hypothesis of the present proof. That the result **needs** something of this kind is **argued**, not proved. Without acyclicity, `closureRun_sound` is not available. Without the constraints calling only existing laws, `admissible_withWhich_iff` fails as stated: an appended law could be read by a constraint that previously called a missing law, so the admissible family could change. A counterexample in Lean (a malformed input on which `whichDirect` disagrees with `statusSem`) has not been constructed. Whether the weaker pair "acyclic ∧ constraints call only existing laws" suffices is open (O3).

**I7. Packaging.** Three large closures come from how things are stated, not from what they need.
- (i) `ask_sound_which`'s *statement* mentions `Cascade.ask`, whose body dispatches 13 settings. Its everything-closure is 8,303 declarations in 106 modules. The same contract is delivered by `askIn_which_sound` with 1,192 declarations in 24 release modules, and by `whichDirect_correct` with 1,032 in 19. **Computed**; the attribution to packaging is argued from X5 (the only route from `ask_sound_which` into the other settings is `Cascade.ask`'s body).
- (ii) `CheckedInput.askWhich` (computation closure 528 declarations, 25 modules) sits in a module that imports `Cascade.Ask`, so its import closure is 154 own modules. Its type mentions `AskPolicy` and `Reply`, both from `Cascade.Ask` (X6).
- (iii) The 745-module Mathlib import enters mainly through `Cascade.FinHigraph`, whose 19 direct Mathlib imports are mostly tactics, and through `Cascade.Answer.Field`, `Listed`, `Cost`, `Relations`, `Frontier`, `Chain` and `FinHigraph.Meaning` (X8). The direct entry's computation touches one Mathlib module and its warrant 32 (**computed**, R3). Any downstream module still needs every imported `.olean`, so the build-time carriage stays at 745.

**I8. Import is not dependency.** The direct entry imports 31 release modules and its warrant uses declarations from 18 of them. The other 13 are imported but unused by both computation and warrant: `Cascade.Cost`, `EndToEndCost`, `Extension`, `Reference.Consequences`, `Relations`, `Invariance`, `Listed`, `Exact`, `Json`, `Core`, `Inquiry.Basic`, `Cascade.Answer.Field`, `Inquiry.Schema`. They come in through the aggregator `Cascade.Core`, which `Inquiry.Basic` imports, and through `Inquiry.Schema`, which `Inquiry.Which` imports. **Computed** (R2, R3).

**I9. The order of `Inquiry.Which` and `Inquiry.Closure`.** In the import graph the polar closure procedure sits *below* the which module: `Inquiry.Locality ← Inquiry.Which`. Yet none of the 276 declarations of `Inquiry.Locality`, `Apparent` and `Closure` refers to any declaration of `Inquiry.Which`, and only one refers to `Inquiry.Basic` (X9, **computed**). The import carries no declaration dependency. The mathematical order is the reverse: which status is *computed by* polar closure.

## 6. Findings

### TRACE

**T1. Spine.** contract `WhichCorrect` ← meaning `WhichHolds` / `statusSem`. Procedure: `closureRun ∘ withWhich ∘ whichQ`, per description. Bridge: `possible_whichQ_iff` + `closureRun_sound` (+ `closureRun_complete` for totality). **Chokepoints**: every route's warrant passes through `possible_whichQ_iff` and `semanticAnswer`. Every computation passes through `Inquiry.withWhich`, and through `Inquiry.closureRun` or `Reference.runPolar`. Every public answer passes through `statusExec` and `dispatch`. `WhichCorrect` has 15 direct users (X7).

**T2. Closures (the four economies are reported separately in `structure.json` → `measures`).**

Declaration closures. *Own declarations / own modules*, from R1–R2; workspace modules excluded from the module counts.

| Root | computation | everything |
|---|---|---|
| `Inquiry.closureRun` | 337 / 14 | — |
| `Inquiry.closureRun_sound` | — | 964 / 17 |
| `Inquiry.possible_whichQ_iff` | — | 199 / 10 |
| `Cascade.Answer.WhichCorrect` (contract) | — | 140 / 9 |
| `CE22.Min.whichMin` / `_correct` | 351 / 15 | 1,024 / 18 |
| `CE22.whichDirect` / `_correct` | 352 / 16 | 1,032 / 19 |
| `Cascade.Answer.whichExec` / `whichStatus_agree` | 380 / 18 | 1,058 / 21 |
| `Inquiry.whichStatus` / `whichStatus_sound` (reference) | 303 / 12 | 932 / 16 |
| `Cascade.Answer.whichReferenceExec` / `whichReference_agree` | 341 / 15 | 974 / 19 |
| `Cascade.Answer.validateWhich` | 83 / 8 | — |
| `Cascade.Answer.whichRoutes` / `Setting.which` | 467 / 22 | 1,145 / 24 |
| `askIn`+`Setting.which` / `CE22.askIn_which_sound` | 513 / 23 | 1,192 / 24 |
| `Cascade.CheckedInput.askWhich` / `askWhich_eq` | 528 / 25 | 8,265 / 107 |
| `Cascade.ask` / `Cascade.ask_sound_which` | 3,466 / 98 | 8,303 / 106 |
| `Inquiry.whichFamily` / `whichFamily_correct` | 306 / 12 | 956 / 17 |

Import closures (R2), counting own release modules, Mathlib modules, and own declarations in scope:

| Import | own modules | Mathlib | own decls in scope |
|---|---|---|---|
| `Cascade.Answer.Setting` | 2 | **0** | 509 |
| `Inquiry.Which` | 28 | 745 | 3,011 |
| `Inquiry.Closure` (= `Inquiry.Which` ∪ `Inquiry.Closure`) | 31 | 745 | 3,287 |
| `Cascade.Answer.Which` | 39 | 745 | 4,373 |
| `Cascade.Ask` | 153 | 746 | 23,354 |
| `Cascade.Checked` | 154 | 746 | 23,430 |
| `Cascade.Public` | 226 | 749 | 29,397 |

### COMPARE

**C1. `which/status` against `which/reference`.** Both are "nDesc polar searches on `withWhich`, read by `statusExec`". They share `withWhich`, `whichQ`, `statusExec`, `statusExec_correct` and `possible_whichQ_iff`, and their correctness relation is one functional contract, so where both answer they agree (`which_answers_agree`, `whichCorrect_functional`). The **first inference that does not transfer** is the step from a verdict to `semanticAnswer`. The closure side uses `closureRun_sound`, whose only hypothesis is acyclicity. The reference side uses `Reference.run_sound` through `Inquiry.run_eq_runPolar`, which needs `(withWhich I κ p).checkWF` and therefore `whichOK` (via `checkWF_withWhich`). So the two warrants differ in one hypothesis, and only in the present proofs. In work, the closure search is confined to the question's relevance component; the reference search covers the whole ground problem. Neither dominates: the release keeps the fallback because "a reference search can answer where the relevance closure stops" (Ask.lean docstring; tests/CaseBank Part C, not read here).

**C2. `CheckedInput.askWhich` against `CE22.whichDirect` / `checkedWhich`.**
- Same contract. On a well-formed input, whenever the former answers, it answers the latter's list (`CE22.askWith_which_eq_direct` with `CheckedInput.askWhich_eq`; proved).
- Differences: the former validates scope per question, tries routes under a policy, may decline at an allowance, re-evaluates `checkWF` in class tests, and returns a 13-way `Reply`. The latter does none of these and is total.
- The first property that does not transfer is the *resource bound*. `askWhich` stops at the allowance; `whichDirect` has none. On an input whose relevance component is large, the direct entry may run as long as the search takes. That is the price of totality, not a gain.

**C3. The status list against the joint family.** These are separated by `Inquiry.Examples.which_marginals_lose_joint`: the same statuses, different joint families (IA vs IB). No reorganization may identify them. The joint family needs `whichFamily`, which costs one polar run per subset of the possible answers (2^|C|, capped). The status list costs nDesc runs.

### CRITIQUE

**F1. Unnecessary hypothesis.** `whichStatus_agree`'s `whichOK` conjunct is unused (**proved**: `CE22.whichStatus_agree_wf`).
- *Alternative:* state the route's `agree` with `checkWF` alone, and take `whichOK` out of the status route's class test.
- *Consequences:*
  - Questions outside the scope check (a second free variable, a call to a missing law) would then be answered by `which/status` with the contract's meaning, where now validation refuses them.
  - Whether those answers are *meaningful* is a semantic decision, not a soundness one. Out-of-scope formulas still have a value under `fsem`, but variables beyond `v 0` take whatever `Tm.eval` gives an unbound index.
  - Distinction to keep: soundness against `WhichCorrect` versus well-posedness of the question. The scope check may stay as a policy, but it should be documented as policy, not as a precondition of correctness.
  - Dependents exposed (direct, X7): `whichStatusRoute`, `Setting.which`, `Setting.Account.which` (its proof of `covers` extracts `hw`). Re-proving needed: the account's proof only if validation changes.

**F2. Packaging couples the checked-input entry to all thirteen settings.**
- `Cascade.Checked` imports `Cascade.Ask`, and `CheckedInput.askWhich` returns `Reply` and takes `AskPolicy`. An application that checks inputs once therefore carries 154 modules where 39 would do (`Cascade.Answer.Which`), or 31 for the direct entry.
- *Alternative:* define `CheckedInput` (and its `which`/`polar` dispatchers over `SearchPolicy`, returning `Out WhichRoute WhichStatus`) beside `Setting.which`/`Setting.polar`, and keep `askWhich_eq` in a module that imports `Cascade.Ask`.
- *Consequences:* nothing mathematical changes. `askWhich_eq` keeps its statement in the upper module. Users of `CheckedInput` (`trace_dependencies(Cascade.CheckedInput, used_by)` was not run; see Coverage) would need their imports adjusted.

**F3. Public soundness is stated through the 13-setting entry.**
- `ask_sound_which`'s closure is 8,303 declarations against 1,192 for `askIn_sound` at `Setting.which` (**computed**).
- *Alternative:* name `askIn_which_sound` (or keep `Cascade.askIn_sound` and document it) as the warrant an application cites, and keep `ask_sound_which` as the corollary for `Cascade.ask`.
- *Consequences:* none for the mathematics; a much smaller closure for anyone auditing a which-only application.

**F4. An aggregator import inflates the import closure.**
- `Inquiry.Basic ← Cascade.Core` brings 9 modules that no which declaration uses, and `Inquiry.Which ← Inquiry.Schema` brings `Answer.Field` (Mathlib set lattices) and `Inquiry.Basic`. In total 13 of 31 modules are unused by the direct entry (I8, **computed**).
- *Alternative:* `Inquiry.Which` imports what it uses (`Cascade.Pipeline`, `Cascade.Semantics`, and `Inquiry.Basic` only if `run_eq_runPolar` is wanted, which the reference route needs and the closure route does not).
- *Consequences:* it narrows the import closure only. It changes no requirement, no work and no speed. Whether `Inquiry.Schema` is needed by `Inquiry.Which` at all was not checked declaration by declaration.

**F5. Reverse the import between `Inquiry.Which` and the closure modules** (I9).
- *Evidence:* the closure modules reference nothing in `Inquiry.Which` (**computed**, 276 declarations). The one reference into `Inquiry.Basic` is `local_eq_semanticAnswer → run_eq_runPolar`.
- *Alternative:* `Inquiry.Locality` imports `Inquiry.Basic` (or wherever `run_eq_runPolar` lives) instead of `Inquiry.Which`. The which-status route over the closure, now in `Cascade.Answer.Which`, could then move down to an `Inquiry.WhichClosure` module importing `Inquiry.Which` and `Inquiry.Closure`.
- A derivation in the new direction exists: `CE22/WhichMin.lean` is exactly that module, and it elaborates.
- *Consequences:* polar-only applications stop carrying the which theory. Which-only applications are unchanged in total (they need both). Dependents of `Inquiry.Locality` are exposed to an import change only.
- *Status:* **argued** as a reorganization on **computed** evidence. That nothing else in `Locality`/`Apparent`/`Closure` breaks is implied by the scan but not elaborated.

**F6. A missing intermediate result, now supplied.**
- `whichFamily_correct` leaves `hC` to the caller, and the docstring says the yes-possible descriptions "e.g." will do. `CE22.possibleAnswers_cover` proves this for any status list satisfying `WhichCorrect`, and `CE22.whichFamily_direct_correct` composes it.
- *Consequences:* an application can go from statuses to the joint family with only the runtime check `hall` left.
- **No change** recommended to `whichFamily` itself: its exponential cap is the honest cost of C3.

**F7. Repeated work (argued, not established).**
- Within one question, every description's search grounds the constraints of the same input `withWhich I κ p`; only the question atom differs. Across questions on one input, all constraints except the appended law are the same.
- Neither is shared by any entry. Whether the compiler shares `withWhich I κ p` across the `List.range` map was not measured.
- A shared-grounding variant is an opportunity whose gain is unmeasured (O5).

**F8. Where the present organization is right.**
- *Functionality* (`whichCorrect_functional`) is what makes route order and policy irrelevant to the answer. Keep it.
- The **separation of status from joint family** (C3) must survive any simplification. An "answer = set of descriptions" type would erase it.
- Putting each description's status through the polar machinery, instead of a bespoke which-search, is economical: it reuses the whole polar warrant at the cost of one appended law.

### APPLY: entry points, what each spares, what each carries

*"Smallest" below means smallest among the listed alternatives, found by reading every declaration that mentions `WhichCorrect` (X7, complete) and the modules `Cascade.Answer.Which`, `Inquiry.Which`, `Cascade.Ask`, `Cascade.Checked` and `Cascade.Answer.Setting`. It is not proved minimal.*

| Entry | Serves | Carries (import / computation / warrant) | Obligations | Spares | Verdict |
|---|---|---|---|---|---|
| `Cascade.ask (.which ⟨I,κ,p⟩)` | every which question; refusals with reasons | 153 mods / 3,466 / 8,303 decls | none by hand (validated each question) | the application proves nothing | serves, at the largest carriage; validation repeated per question |
| `Cascade.askWith AskPolicy.strict` | same, question-directed only | same | same | fallback work | serves |
| `Cascade.CheckedInput.askWhich` (+ `Input.checked`) | many questions about one input | 154 / 528 / 8,265 | `Input.checked I = some C` once (runtime) | the entry's checkWF per question (class tests still re-run it) | serves; packaging-heavy (F2) |
| `Cascade.askIn Setting.which` + `askIn_sound` | one setting, refusals with reasons | 39 / 513 / 1,192 | none by hand | 114 modules, ~7,100 warrant decls vs `ask` | **serves, recommended if declines are wanted** |
| `Cascade.Answer.whichExec n` + `CE22.whichStatus_agree_wf` | the status route alone, with allowance | 39 / 380 / 1,057 | `checkWF` (caller) | validation, dispatch, scope check | serves |
| `CE22.whichDirect` / `CE22.WfInput.which` | every which question about a well-formed input; total | 39 (31 via `WhichMin`) / 352 / 1,032 | `checkWF` once per input (runtime `if h : …`, or `decide` for constants) | validation, scope check, allowance, declines, Reply | **serves; smallest found**; no work bound |
| `CE22.checkedWhich` (over the release's `CheckedInput`) | same | 154 (it lives in `ce22/Bridge.lean`, which imports `Cascade.Checked`) / 352 / 1,032 | `Input.checked I = some C` | as above, except imports | serves; shows that reusing the release's `CheckedInput` type costs the `Cascade.Ask` import (F2) |
| `CE22.Min.whichMin` | same, without `Cascade.Answer` | **31** / 351 / 1,024 | same | `Cascade.Answer.*` | smallest import found |
| `Inquiry.whichStatus` + `whichStatus_sound` | statuses by reference search | 28 / 303 / 932 | `checkWF`, `whichOK` | the closure modules | serves, but the warrant is per-description (no `WhichCorrect`); assemble with `statusExec_correct` |
| `Inquiry.whichFamily` + `CE22.whichFamily_direct_correct` | the **joint** answer-set family | 39 / 306 (+352) / ~1,050 | `checkWF`, `whichOK`, runtime `hall`, cap | — | **the only entry for joint answers**; exponential |
| `Cascade.Reference.run` (polar evaluator) on `.which` | — | — | — | — | **does not serve**: declines every `which` (`Reference.run_which_reason`) |
| `Cascade.Answer.Setting` alone | — | 2 mods, 0 Mathlib | — | — | does not serve by itself; it is the Mathlib-free dispatcher the which setting plugs into |
| `Cascade.Public` | everything | 226 / — / — | — | — | serves nothing a which-only application needs beyond `Cascade.Ask` |

**Observed time** (R4; CascadeLab server, `#eval` under `lean_check`, build above). Input `Inquiry.Examples.IB` (2 descriptions), κw/pw, 200 repetitions on rebuilt copies:
- `whichDirect`: 336 ms in total (≈1.7 ms per question).
- `Cascade.ask`: 309 ms (≈1.5 ms).
- `checkWF` alone: 0.7 ms (≈3.7 µs).

On this input validation is negligible and the direct entry is **not faster**. This is one measurement on one tiny input; no claim about larger inputs. Outputs agree: both report `underdetermined {yes, no}` for descriptions 0 and 1, on IA and IB alike. Those are the equal marginals of C3.

**Alternative readings of the objective that change the answer.**
- (a) **Runtime-built inputs.** Discharge `checkWF` with `Input.checked` or `if h : I.checkWF = true`, then call `checkedWhich`/`WfInput.which`. Keep `askIn Setting.which` if a resource bound is needed.
- (b) **Inputs built as constants**, with answers wanted as theorems. `checkWF` and `whichOK` reduce by `decide` (checked on IA, IB). Whether `whichDirect` itself reduces in the kernel was not tested; the polar ask field was found non-reducible in an earlier era (opportunity m2ng9sse).
- (c) **Many inputs over one organization.** `CheckedOrg.input` checks only `restOK` per input. It lives in `Cascade.Checked` (packaging, F2).
- (d) **Applications that want "which set of descriptions"** rather than statuses. Only `whichFamily` serves (C3, F6).

## 7. Coverage

- Workspace declarations (`CE22.*`) are in no reference index. Their edges were computed by my own instrument (`ce22/Closure.lean`) inside `lean_check`, not by `trace_dependencies`.
- The closure instrument counts compiled references. Its *computation* mode still follows proof terms embedded in definition bodies (e.g. `Route.agree`), so computation counts are upper bounds on what evaluation unfolds. It does not enter Mathlib or core, only records which library modules are touched.
- Mathlib internals: not traced beyond "module touched".
- Not read: `Inquiry/Closure.lean` beyond lines 1–60 and the two theorems; `Reference.run_sound`; `tests/CaseBank.lean` Part C (the evidence for keeping the fallback); `Cascade.Answer.Search`/`Unary` (imported by `Cascade.Answer.Which`, not in the direct entry's closure).
- `trace_dependencies(Cascade.CheckedInput, used_by)` was not run, so the dependents exposed by F2 are not listed.
- Timings: one input, interpreter, one server. Unmeasured: compiled native code, large inputs, the allowance's effect.

## 8. Directions

### Formalizer
1. **Status route without the scope check (done in workspace; port to the release if wanted).**
   ```lean
   theorem Cascade.Answer.whichStatus_agree' (n : Nat) (a : WhichAsk) (st : WhichStatus)
       (hwf : a.I.checkWF = true) (h : whichExec n a = .answer st) : WhichCorrect a st
   ```
   Done = elaborates in the release. Proof as `CE22.whichStatus_agree_wf`.
2. **Direct total entry.** `whichDirect` and `whichDirect_correct` as in `ce22/WhichDirect.lean`. Done = in the release, beside `Setting.which`.
3. **Candidate discharge.**
   ```lean
   theorem Cascade.Answer.possibleAnswers_cover {a : WhichAsk} {st : WhichStatus} (h : WhichCorrect a st) :
       ∀ W x, Admissible a.I W → Inquiry.WhichHolds a.I a.qual a.body W x →
         x ∈ (st.filter fun e => e.2.poss.has .yes).map Prod.fst
   ```
   Proved in the workspace (`ce22/Joint.lean`).
4. **Open: does the reference route need `whichOK`?** Either prove
   ```lean
   theorem whichReference_agree' (n : Nat) (a : WhichAsk) (st : WhichStatus)
       (hwf : a.I.checkWF = true) (h : whichReferenceExec n a = .answer st) : WhichCorrect a st
   ```
   or give `I, κ, p` with `I.checkWF`, `¬ whichOK I κ p` and a reference verdict ≠ `statusSem`. Evidence either way: none yet. `run_eq_runPolar` needs `checkQ` and `checkWF` of the extended input.
5. **Open: weakest input hypothesis.** Prove `whichDirect_correct` from `I.org.H.acyclicCheck = true ∧ ∀ c ∈ I.constraints, Inquiry.lawsBelow I.laws.length c = true` instead of `checkWF`, or give a counterexample showing more is needed.
6. **Shared grounding (O5).** Specify a variant that grounds `withWhich I κ p` once and runs the per-description closure on the shared ground problem; prove it equal to `whichDirect`. Done = equality theorem plus a timing on a larger input.

### Archivist (DIGEST)
1. **Relate** card `z3rkd9pw` (which answers are marginals) to this account's F1 and F6. Its claim "answers the public entry gives to `which` questions are correct (`ask_sound_which`)" is true as stated; add that the same contract is warranted by `Cascade.askIn_sound` at `Setting.which` with a seventh of the closure. Lean evidence for a carry-over: `CE22.askIn_which_sound` (workspace, unpublished).
2. **Record as opportunity** (do not settle): "the `whichOK` conjunct of `whichStatus_agree` is unused", with `CE22.whichStatus_agree_wf` as evidence. Distinction that must survive: soundness against `WhichCorrect` versus well-posedness of out-of-scope questions.
3. **Record as opportunity**: the reversal F5 (closure modules do not depend on `Inquiry.Which`), and the packaging F2/F3. Do **not** merge the status list and joint family in any digest (C3; `which_marginals_lose_joint`).
4. Card `z3rkd9pw` §Open (a) (kernel reducibility, `m2ng9sse`) bears on reading (b) of the objective. Nothing here settles it.

### Critic
- Claim: "`Inquiry.whichOK` is unnecessary for the soundness of the `which/status` route" (`Cascade.Answer.whichStatus_agree`, `CE22.whichStatus_agree_wf`).
- Claim: "`CE22.whichDirect` returns the exact answer of every `which` question about any input with `checkWF = true`, for all κ and p" (`CE22.whichDirect_correct`).
- Claim: "No declaration of `Inquiry.Locality`, `Inquiry.Apparent` or `Inquiry.Closure` depends on `Inquiry.Which`; the import may be reversed."
- Claim: "Of 31 release modules imported by the direct entry, 13 are used by neither its computation nor its warrant."

### Lexicographer
- *"Validation"* is used in `Cascade.Checked` for two different checks: of the input (once, `checkWF`) and of the question's scope (per question, `whichOK`). F1 turns on separating "out of scope" (policy) from "precondition of correctness".
- *"Answer"* of a `which` question: the release means the status list (marginals). The issue theory (`Inquiry.whichIssue`) means a resolving information state; `whichFamily` means the joint family. A step that slides between them would erase C3.

### Investigator (building an application)
- Build `I`. Once: `if h : I.checkWF = true then … else reject`, and form `C : CE22.WfInput := ⟨I, h⟩`. Do not use `Cascade.Input.checked` unless you already import `Cascade.Checked`, since it brings `Cascade.Ask` (154 modules).
- Per question: `C.which κ p` (`CE22.WfInput.which_correct`: proved exact, total, no work bound; imports `Cascade.Answer.Which`, 39 modules; or `CE22.Min.whichMin`, 31 modules). If you need a bound and reasons for stopping, use `Cascade.askIn Setting.which ⟨I, κ, p⟩`, cite `Cascade.askIn_sound`, and import `Cascade.Answer.Which` (39 modules), not `Cascade.Ask`/`Cascade.Checked`.
- If you need which descriptions are answers *together*: `Inquiry.whichFamily I κ p (CE22.possibleAnswers st) cap b` with `CE22.whichFamily_direct_correct`. Test `hall` at run time; expect 2^|C| runs.
- You must carry 745 Mathlib modules at build time whichever entry you choose.
- Out-of-scope κ/p are answered by the direct entry by the contract's meaning, but `ask` refuses them. Decide which you want.

### Teacher
- **Begin** at `WhichHolds` and `WhichCorrect`: "a which answer is, for each description, the polar verdict of 'is it an answer?'".
- **Draw two spines in different colours.**
  - *Computation:* `whichDirect → closureRun(withWhich I κ p, whichQ I x)` for each x (body edges, extracted).
  - *Warrant:* `whichDirect_correct → closureRun_complete → closureRun_sound` and `→ closureStatus_verdict → possible_whichQ_iff → admissible_withWhich_iff` (proof edges, extracted).
  - They meet at `semanticAnswer (withWhich I κ p) (whichQ I x)` (I3, interpreted).
- **The idea is carried by one edge**: appending the law λx. κ x ∧ p x turns a which question into nDesc polar questions without changing the admissible family. Everything above `Setting.which` is packaging: dispatch, policy, fallback, 13-way `Reply`.
- **Example that makes it visible:** IA and IB. Same statuses, different joint families (`which_marginals_lose_joint`), and the run in `ce22/Run.lean` prints the identical status lists.
- **Where the picture misleads:**
  - (i) An import arrow `Inquiry.Closure → Inquiry.Which` exists but is not a dependency (I9).
  - (ii) `ask_sound_which`'s huge closure is packaging, not mathematics (I7).
  - (iii) The smaller import is not a faster program (observed time).
  - (iv) The status list is not the answer set.

## 9. Openings

- **O1.** Should out-of-scope `which` questions be answered (by the contract) or refused? A semantic decision: F1 shows that soundness does not force refusal.
- **O2.** Does the reference route need `whichOK`? (Formalizer 4.)
- **O3.** The weakest input hypothesis for `whichDirect_correct`. (Formalizer 5.)
- **O4.** Can `whichDirect` be reduced in the kernel on constant inputs? It would give answers as theorems by `decide`. Related card m2ng9sse.
- **O5.** Shared grounding across descriptions and across questions on one input: gain unmeasured.
- **O6.** The Mathlib build-time carriage: which of `Cascade.FinHigraph`'s 19 Mathlib imports are needed by any declaration in the which closure? Not checked; tactic imports leave no compiled references, so the reference scan cannot answer it.

## Lean in this workspace and its `lean_check` results

- `ce22/WhichDirect.lean`, `ce22/WhichMin.lean`, `ce22/Bridge.lean`, `ce22/Joint.lean`, `ce22/MeasureLib.lean`: **pass**, no warnings, no `sorryAx`. Axioms: `propext`, `Classical.choice`, `Quot.sound` (check id `894c1944f318498e83716c1d02ffd906`, build `1.0.1+lean4.36.0-1657eb89fad5eb75`).
- `ce22/Closure.lean` (instrument): pass, same axioms.
- `ce22/MeasureAsk.lean`, `ce22/MeasureEntries.lean`, `ce22/imp/*.lean`, `ce22/Run.lean`: pass (measurement files; `Run` axioms `propext`).
