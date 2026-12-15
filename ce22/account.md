# What a `which`-only application must carry from Cascade 1.0.1

Commission CE-22 · build `1.0.1+lean4.36.0-1657eb89fad5eb75` · workspace `ce22-9e71f6`

**The application.** It builds its own inputs (`Cascade.Input`: descriptions, candidate bearers,
an organization, constraints, laws) and asks only `which κ p`: which declared descriptions `x`
satisfy `p` among those satisfying `κ`, with `v 0` read as `x`. The exact answer Cascade gives is,
for each description in index order, the **polar status** of "is `x` an answer?" over the
admissible interpretations: certainly, possibly, or certainly not. If no interpretation is
admissible, the status is `noAdmissible`.

**In one paragraph.** The answer is defined by `Cascade.Answer.statusSem`. It is computed by one
relevance-closure search per description (`Inquiry.closureRun` on the input extended by one law).
It is warranted by `Inquiry.closureRun_sound`, which needs an acyclic organization, together with
the fact that the appended law changes nothing, which needs the constraints to call only declared
laws. Everything else the public entry `Cascade.ask` carries comes from packaging:
- 12 other settings in the same sum type;
- an umbrella import (`Cascade.Core`) that brings JSON, cost bounds and more;
- a coverage account that pulls in four modules;
- a scope guard `whichOK` that soundness never uses;
- input validation repeated on every question;
- a fallback that recomputes everything.

I give a 31-module entry, `CE22.whichLite` (Lean, checked). I prove it gives the same answers under
the same answering condition as the library's route, and therefore as the public entry wherever
that entry answers by its question-directed route.

Evidence labels used throughout:
- **proved**: a Lean theorem, checked at this build.
- **extracted**: an instrument's output (import parse, reference index, `inspect_definition`).
- **evaluated**: `#eval` output, not a kernel proof.
- **argued**: my reading of definitions.

---

## 1. For the teacher: the shape of the thing

Think of three layers, bottom to top.

1. **Meaning** (`Inquiry.Which`, on `Cascade.Pipeline`).
   - `WhichHolds I κ p W x` says that `x < nDesc`, `κ[x]` holds and `p[x]` holds in interpretation `W`.
   - `statusSem I κ p x` asks two questions: is there an admissible `W` where `x` is an answer, and
     is there one where it is not? It turns the pair into a verdict (`Verdict.ofPoss`, with
     `inapplicable` never possible).
   - `WhichCorrect a st` says that `st` *equals* `[(x, statusSem x) | x < nDesc]`. So a question has
     exactly one correct answer (`whichCorrect_functional`).
2. **Encoding** (`Inquiry.withWhich`). A `which` question is reduced to `nDesc` *polar* questions.
   - Append one law `ℓ(x) := κ x ∧ p x` to the input.
   - Ask, for each `x`, the polar question `law ℓ [d x]`.
   - Two facts make this faithful. The appended law does not change which interpretations are
     admissible (`admissible_withWhich_iff`). And the polar question's possible answers are exactly
     the two existentials above (`possible_whichQ_iff`).
3. **Solving** (`Inquiry.Closure`). `closureRun` solves one polar question.
   - It fixes couplings that a polarity certificate removes.
   - It splits off the connected component of the answer variable (the "relevance closure").
   - It solves that block, then checks separately that the rest is satisfiable.
   - Soundness: `closureRun_sound` (every verdict equals `semanticAnswer`, given an acyclic organization).
   - Completeness: `closureRun_complete` (with no allowance it always returns a verdict).

Above these sits **packaging**:
- the route `whichStatusRoute` (a class test plus a soundness proof);
- the setting `Setting.which` (validation, then routes in order, with a reference fallback);
- the public `Cascade.ask`, one constructor per setting.

The lesson to teach: **soundness lives in layers 1–3; the packaging adds coverage bookkeeping,
refusals and fallback, not correctness.** That is a theorem here (`CE22.whichLite_iff_whichExec`),
not a slogan.

A caution worth teaching with the example in `ce22/Examples.lean`:
- A `which` answer is a list of *marginals*.
- On `IA` ("exactly one description refers to bearer 0") and `IB` ("at least one does"), both
  entries give the same list `[(0, underdetermined{yes,no}), (1, underdetermined{yes,no})]`
  (evaluated).
- Yet in `IB` both descriptions can be answers together and in `IA` never. This is the in-release
  `Inquiry.Examples.which_marginals_lose_joint` (research card z3rkd9pw).
- An application that needs co-occurrence needs `Inquiry.whichFamily`, a different object, not
  `which`.

## 2. For the investigator who wants to use it: which entry, what you carry

### 2.1 Entry points compared

| Entry | Import closure (Cascade modules) | Your obligations | Work per question | Serves? |
|---|---|---|---|---|
| `Cascade.ask (.which ⟨I,κ,p⟩)` | **153** (`Cascade.Ask`) | none; refusals at runtime | `checkWF`×2 (×3 after a stop), `whichOK`×2, nDesc closure searches (all run), then on any stop nDesc *fresh* reference searches | yes |
| `CheckedInput.askWhich` | **154** (`Cascade.Checked`) | build a `CheckedInput` once | as above, minus one `checkWF` (the route's class test re-evaluates it) | yes, but heavier to import and saves little |
| `askIn Setting.which` / `Setting.which.askWith p` | **39** (`Cascade.Answer.Which`) | none | identical to `ask` (`Cascade.ask_which` is `rfl`) | yes: the smallest *library-provided* entry with the library's refusals |
| `Answer.whichExec n` + `whichStatus_agree` | 39 | `checkWF ∧ whichOK` as stated (only `checkWF` used) | nDesc closure searches, no validation | yes |
| `Inquiry.whichStatus` + `whichStatus_sound` | **28** (`Inquiry.Which`) | `checkWF ∧ whichOK` | nDesc whole-problem reference searches | yes, as per-description outcomes; slower solver |
| **`CE22.whichLite`** / `CE22.CheckedIn.which` (workspace) | **31** (`Inquiry.Closure` + one file) | `checkWF`, once per input | at most nDesc closure searches, **stops at the first stop** | yes (proved equal to the library route) |

Closures are *extracted*. I took the transitive `import` lines of the pinned source; the file hashes
match `source_read`. architect-8 got the same numbers independently from
`env.header.moduleNames`. I compared these six entries only; I do not claim the 31-module entry is
minimal.

Entries that **do not serve** a `which` application:
- `Cascade.Reference.run`: it declines every `which` question (`run_which_reason`, proved).
- `Cascade.askScoped`: for `which` it returns `notOffered (ask q)`, the same reply from a heavier import.
- A polar question with body `someQ κ p`: it answers "is some description an answer?", which can be
  `determined yes` while no description is certainly an answer.
- `Inquiry.whichFamily`: it answers the joint family, which is exponential and capped.
- `Inquiry.whichIssue`: the issue semantics, not executable.

### 2.2 Recommendation

- **If you want the library's own refusals and route labels**, `import Cascade.Answer.Which` and
  call `Cascade.askIn Cascade.Answer.Setting.which` (39 modules, nothing to prove). This is
  architect-8's recommendation, and I agree with it for that case.
- **If you build inputs yourself and want the least to carry**, use the pattern in
  `ce22/WhichLite.lean`:
  - import `Inquiry.Closure` (31 modules);
  - check each input once into `CE22.CheckedIn`: `by decide` for statically built inputs
    (`IA_wf`, `IB_wf`, `IC_wf` pass in the kernel), or `CE22.check` at runtime;
  - ask any number of questions with `CheckedIn.which`, with no further validation.

  Soundness: `whichLite_sound`. Completeness at unbounded allowance: `whichLite_complete`. A stop
  is only ever a resource stop: `whichLite_stop_exhausted`.
- **Keep a `whichOK` check if κ, p come from outside your code.** It is not needed for soundness,
  but it stops your application answering a question nobody asked (§3.2).

### 2.3 What `whichLite` is, against the library

Each of the following is proved in `ce22/Bridge.lean`:
- `whichLite_iff_whichExec` (**no hypotheses**): `whichLite I κ p (some n) = .ok st ↔ whichExec n ⟨I,κ,p⟩ = .answer st`.
  Same answers, same answering condition, as the library's question-directed route.
- `strict_iff`: `askWith AskPolicy.strict (.which a)` answers `st` iff `checkWF ∧ whichOK` hold and
  `whichLite` at the strict allowance answers `st`. The strict public entry *is* validation plus `whichLite`.
- `default_of_lite`: if `whichLite` answers at the default allowance (100000 states per search),
  `Cascade.ask` answers with the same list, through `which/status`.
- `ask_agrees`: any answer of `Cascade.ask` equals any answer of `whichLite`, at any allowance (given `checkWF`).

What `whichLite` gives up, by design:
- **No fallback.** Under the default policy, when the closure search stops on some description,
  `ask` reruns every description with the reference search. `whichLite` instead reports the stopping
  description and its allowance. When that fallback would have answered, `ask` answers and
  `whichLite` declines. Call `whichLite` again with a larger or `none` allowance, or use
  architect-8's `whichMixedExec`, which reruns only the stopped descriptions (soundness proved,
  `CE22Arch.whichMixed_sound`).
- **No `whichOK` refusal** (§3.2).

## 3. Obligations: what each hypothesis does, and who discharges it

### 3.1 The inventory

| Hypothesis | Where it enters | Needed? | Evidence | Who discharges it for a self-built input |
|---|---|---|---|---|
| `I.org.H.acyclicCheck = true` | `Inquiry.closureRun_sound` | by the present proof; **mathematically open** | extracted | part of `checkWF`; by construction |
| constraints call only declared laws (`lawsBelow I.laws.length c`) | `admissible_withWhich_iff` (the appended law must not be captured) | **yes, for the `withWhich` encoding** | proved, with an evaluated witness: architect-8's `CE22Arch.Ibad`, below | part of `checkWF`; by construction |
| the rest of `checkWF` (other organization checks, candidate-list length, report range, law-body scopes) | nowhere in the closure route's warrant | **no** | proved: `CE22Arch.whichExec_sound_min` uses only the two lines above | the library's validation still asks for it |
| `Inquiry.whichOK I κ p` | the reference route only (`checkWF_withWhich`); `validateWhich` | **not for soundness of the closure route** | proved: `closureStatus_verdict` and `CE22.whichLite_sound` lack it; the `value_refs` of `whichStatus_agree` use only `And.left` (extracted, architect-8) | your code: by construction of κ, p, or a runtime check |
| `x < I.nDesc` | `closureStatus_verdict` | yes | — | discharged by the definition (`List.range nDesc`) |

The witness for the constraint condition (architect-8, `ce22/architect/WhichLight.lean`; I
re-checked it and re-ran the evaluation):
- `Ibad` has an acyclic organization, passes `whichOK`, and fails `checkWF`. Its one constraint
  calls law 0, which it does not declare.
- No interpretation is admissible (proved), so the exact answer is `noAdmissible`.
- `whichExec 1000 ⟨Ibad, tt, tt⟩` evaluates to `[(0, determined yes)]`, because in `withWhich Ibad`
  law 0 *is* the which-law.
- `Ibad_not_correct` proves that this list is not `WhichCorrect`.

The verdict half is evaluated; the incorrectness half is proved.

### 3.2 `whichOK`: a meaning guard, not a soundness hypothesis

`ce22/Examples.lean`, input `IC`: description 0 refers to bearer 0 and description 1 does not.
- **The well-scoped question.** Body `refIs (v 0) 0`. Both entries answer
  `[(0, determined yes), (1, determined no)]` (evaluated).
- **The ill-scoped question.** Body `refIs (v 1) 0`, where `v 1` is unbound.
  - `Cascade.ask` refuses it: `invalid (outOfScope …)` (evaluated).
  - `whichLite` answers `[(0, determined yes), (1, determined yes)]` (evaluated). This is correct for
    `statusSem`, because `Tm.eval` reads an unbound variable as `0`. So the question becomes "does
    description 0 refer to bearer 0?" for every `x` (`CE22.Examples.status_pBad`, proved).

So the guard prevents answering a question nobody asked. An application whose κ, p are fixed in its
own code can discharge it once, by construction. One that builds them from user input should keep it.

This is the first place where I think the library's organization is wrong, and I say so plainly:
- The closure route's `Pre` includes `whichOK`, and its agreement theorem never uses it. So the
  route's stated contract is stronger than its proof.
- A correctly *specified* route would have `Pre := checkWF`. That is architect-8's
  `whichStatusRouteWF`, proved.
- `whichOK` would then be what it actually is: a validation-level meaning guard.

## 4. Work per question

This section is **argued** from definitions; nothing was timed.

The public entry, default policy, on one `which` question:
1. `validateWhich`: `checkWF` (the whole input) and `whichOK`.
2. The route `which/status`, class test: `checkWF && whichOK` **again** (`Contract.tryRoutes` evaluates `r.cls q`).
3. `whichExec`: `statusList` maps `closureStatus` over *all* `nDesc` descriptions, then `statusExec`
   looks for the first stop. Compiled list maps are strict, so every search runs even after one has
   stopped.
4. **Each** `closureRun` call does all of the following:
   - rebuilds the ground constraints of the whole extended input (`constraintsFast`);
   - runs the certified fixing, the component search and the separation check;
   - performs two frontier searches, each with a state allowance of 100000.

   Nothing is shared across descriptions, though only the which-law instance differs between them.
   Nothing is shared across questions about the same input either.
5. If any description stopped, the default policy tries `which/reference`:
   - its class test evaluates `checkWF` a third time;
   - it runs `nDesc` **fresh** `Reference.runPolar` searches, including descriptions the closure
     search had already settled.

`CheckedInput` (in `Cascade.Checked`) removes only step 1's `checkWF`; its own module docstring says
so.

`whichLite` removes steps 1, 2 and 5, and stops step 3 at the first stop. It keeps step 4 as it is.

Removing step 4's repetition is the real economy still available. It is open: specification S5 in
§6.

Compiled `#eval` of all of the above is instantaneous on two-description inputs. Kernel reduction is
not cheap: an `rfl` proof that two `whichLite` runs on `IC` are equal hit the 200000-heartbeat limit
in the elaborator. This is consistent with research card z3rkd9pw's open item (a): the evaluator is
not kernel-reducible at low cost. By contrast, `checkWF` of small inputs *is* decidable by `decide`
in the kernel (`IA_wf`, `IB_wf`, `IC_wf`).

## 5. Imports: what is carried and what is used

There are three different relations here; the evidence for each is extracted.

- **Import closure.** Modules loaded.
  - `Inquiry.Which`: 28
  - `Inquiry.Closure`: 31
  - `Cascade.Answer.Which`: 39
  - `Cascade.Ask`: 153
  - `Cascade.Checked`: 154
  - `Cascade.Public`: 226
- **Declaration reach.** Modules whose declarations are reached through statements, proofs and
  bodies, transitively, from the served reference index.
  - `whichStatus_agree` reaches 566 declarations in **21** modules: computation and warrant together.
  - `Inquiry.whichStatus_sound` reaches 489 declarations in 16 modules.
  - `Setting.which` reaches 633 declarations in 24 modules.
  - `Cascade.ask` reaches 4772 declarations in 105 modules. It is one constant whose body matches
    over every setting, so a `which` client "reaches" all of them without running any.
- **Imported but not reached** by the closure route's warrant: 18 of the 39 modules in
  `Cascade.Answer.Which`'s closure.
  - `Cascade.Json`, `Cost`, `EndToEndCost`, `Exact`, `Extension`, `Invariance`, `Listed`,
    `Relations` and `Reference.Consequences` arrive through the umbrella `Cascade.Core`.
    `Inquiry.Basic` imports `Cascade.Core`, and `Inquiry.Schema` imports both.
  - `Answer.Field` arrives through `Inquiry.Schema`.
  - `Answer.Setting` and `Answer.Search` are the setting machinery.
  - `Answer.Unary`, `Answer.View`, `Inquiry.Revision` and `Inquiry.Supply` arrive **only** for
    `Setting.Account.which`, the coverage classification that reads `uf` and `freeFamily`.

The economy, read off this, is a packaging fact, not a mathematical one:
- **What is needed.** The mathematics of a `which` answer reaches roughly Pipeline's 14 modules plus
  the `Inquiry` chain `Which → Schema → Locality → Apparent → Closure`.
- **What is loaded.** Nine further modules load because of one umbrella import.
- **The account.** Four more modules load because the coverage account shares a file with the route.

I did not measure the reach of my workspace module, because workspace declarations are in no index.
I expect it to be the 21 modules above minus `Answer.Contract` and `Answer.Which`, but that is not
checked.

## 6. For the formalizer: results to state and prove

These are precise targets. "Done" means proved at 1.0.1 by me or by architect-8, in this workspace.

- **S1 (done; proposed for the library).** `whichExec n a = .answer st → a.I.checkWF = true → WhichCorrect a st`,
  without `whichOK` (`CE22Arch.whichExec_sound_wf`, `CE22.whichLite_sound`). Change
  `whichStatusRoute`'s `Pre`/`cls` to `checkWF`. Consequences:
  - The setting's coverage grows: every `checkWF` input is covered by `which/status`.
  - `validateWhich` keeps `whichOK` as the meaning guard.
  - A one-line edit to `Setting.Account.which` would be required.
- **S2 (not done).** Split `Cascade.Answer.Which`:
  - `Cascade.Answer.WhichCore`: `statusSem`, `WhichCorrect`, `closureStatus_verdict`, `whichExec`,
    `whichStatus_agree`; imports `Inquiry.Closure` and `Cascade.Answer.Contract`.
  - `Cascade.Answer.Which`: the setting and the account.

  Expected closure for `WhichCore` is about 32, not measured.
- **S3 (not attempted).** Make `Inquiry.Basic` import `Cascade.Pipeline` (plus whatever it actually
  uses) instead of `Cascade.Core`. Then remeasure. The reach data say no `which` declaration touches
  the nine umbrella-only modules, but `Inquiry.Basic` may use one of them for its own purposes.
- **S4 (open).** Is acyclicity needed? Either prove `closureRun_sound` without
  `hc : I.org.H.acyclicCheck = true`, or exhibit an `Input` with a cyclic organization where
  `closureRun` returns a verdict ≠ `semanticAnswer`. This decides whether an application that builds
  cyclic organizations can use the closure route at all.
- **S5 (open).** A shared-grounding evaluator. Ground the input once, and solve per description only
  on the block containing the which-law instance. Its soundness is `WhichCorrect`; agreement with
  `whichLite` wherever both answer then follows from `whichCorrect_functional`, so only soundness
  needs proof.
- **S6 (half done).** `whichMixedExec` (fallback only on stopped descriptions) is sound
  (`CE22Arch.whichMixed_sound`). Open: it answers whenever `askWith AskPolicy.default` answers.
- **S7 (open; architect-8's suggestion).** An encoding without the appended law: substitute `.d x`
  for `v 0` in κ ∧ p and ask the polar question directly. This would remove the constraint
  law-scope obligation entirely.

## 7. For the archivist

Relevant existing cards:
- **z3rkd9pw**: `which` answer = per-description polar statuses; marginals lose the joint family.
  This account confirms its open item (a) at 1.0.1: elaborator `rfl` on an evaluator run timed out.
  It also makes its "argued, not proved" item more precise: the closure route's soundness does not
  use `whichOK`, while the reference route does.
- **ksn8c2we**: the public entry; `ask (.which _)` is the generic entry of `Setting.which`.
- **z6f7zm5p**: `which` as mention-some issues.

New, at the stated scope, to record if a lead chooses. I wrote nothing to memory, per the study
rules.
1. **Finding (formal).** The `which/status` route's agreement needs `checkWF`, not `whichOK`.
   - Evidence: `CE22.whichLite_sound`, `CE22Arch.whichExec_sound_wf`.
   - The weaker sufficient pair is acyclicity plus constraint law-scope (`CE22Arch.whichExec_sound_min`).
   - The constraint half is needed for the `withWhich` encoding (`CE22Arch.Ibad_not_correct`, with
     an evaluated verdict).
2. **Finding (formal).** A 31-module entry gives the same answers under the same condition as the
   library route (`CE22.whichLite_iff_whichExec`). The strict public entry is validation plus that
   entry (`CE22.strict_iff`).
3. **Objection (argued) to the route's contract.** Its `Pre` is stronger than its proof uses. The
   coverage account mixes a meaning guard into soundness.
4. **Note (extracted).** Import closure versus declaration reach for each `which` entry (§5 table).
5. **Opportunity.** S2, S3 and S5 (economy); S4 and S7 (obligations).
6. **Question.** S4: is acyclicity needed for `which` statuses?

None of these has had independent case-bank draws or independent review. Under the
repository's firm rule they are **provisional**.

## 8. What I could not establish

- **Acyclicity.** Whether it is needed (S4).
- **Speed.** Any timing; §4 is argued from definitions.
- **Minimality.** That 31 modules is minimal. I compared six entries; I did not prove that nothing smaller serves.
- **Reach of my workspace module.** Not measured, because workspace declarations are in no index.
- **The fallback's coverage.** Whether the default policy's reference fallback ever answers where
  the closure route stops at the same allowance. If it never does, the fallback is pure cost for
  `which`. If it sometimes does, `whichLite` loses that coverage.
- **The umbrella import.** Whether `Inquiry.Basic` could drop `Cascade.Core` without breaking other users (S3).
- **Kernel cost of `checkWF` at realistic sizes.** It was checked only on two-description inputs.

## The structural file

`ce22/structure.json`, schema `CE22-WHICH-ECONOMY-1`:
- `provenance`: build, source hashes, methods, and `lean_check` results with hashes.
- `modules`: closure size and role per module.
- `closure_differences`: set differences between closures, with the modules that the account alone pulls in.
- `declaration_reach`: per traced declaration, the counts of declarations and modules, and the module list.
- `declarations`: name, module, kind, role, and stated hypotheses (`hyps`).
- `edges`: `{from, to, kind}`, where `kind` is one of `import`, `statement`, `proof`, `body`.
  `extracted: true` marks an instrument edge.
- `obligations`: each hypothesis, where it is used, whether it is needed (with the evidence grade), and who discharges it.
- `entries`: per entry, its module, import closure, declaration reach, the caller's obligations,
  work per question, and whether it serves the application.
- `non_entries`: entries that do not serve, and why.
- `findings`: F1–F5, each with its evidence grade.
- `specs_for_formalizer`: S1–S6 (S7 is in §6 of this account).

## Lean written, and its check results

All files elaborate against `1.0.1+lean4.36.0-1657eb89fad5eb75`. The axiom audit passed for each,
with axioms `propext`, `Classical.choice` and `Quot.sound` only; there is no `sorryAx`.

| File | Imports | Declarations | Result |
|---|---|---|---|
| `ce22/WhichLite.lean` | `Inquiry.Closure` | 58 | ok (two unused-variable lint warnings) |
| `ce22/Bridge.lean` | `Cascade.Ask`, `WhichLite` | 32 | ok |
| `ce22/Examples.lean` | `Bridge` | 19 | ok; its `#eval` outputs are quoted above |
| `ce22/architect/WhichLight.lean` (architect-8) | `Cascade.Answer.Which` | 30 | ok when I re-checked it; deprecation lints only |
