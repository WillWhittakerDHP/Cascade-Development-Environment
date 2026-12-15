# What a `which`-only application must carry from Cascade 1.0.1

Commission CE-22 · build `1.0.1+lean4.36.0-1657eb89fad5eb75` · workspace `ce22-eea7ab`

**The application.** It builds its own `Cascade.Input` values (descriptions, candidate referents, an
organization, reports, constraints, laws), and asks only `which κ p`: *which declared descriptions
x satisfy κ and p?* This account says what such an application has to import, which hypotheses it
has to establish, how much work each question costs, which entry points serve it, and which do not.

**Status of what follows.** Everything marked *proved* was elaborated fresh in this workspace. Two
Lean files check with no errors and no warnings; their only axioms are `propext`,
`Classical.choice` and `Quot.sound`. Everything marked *observed* is a measurement made in this
session. Everything marked *read* comes from reading the 1.0.1 source. Under the project's rule
([conclusions and resolution](GUIDANCE/README.md#conclusions-and-resolution)), none of this is an
accepted conclusion. No case-bank draws were made, because this study forbids bank writes. One
independent critic review was run; its verdicts are in §9.

---

## 0. How to read `structure.json`

`ce22/structure.json` (schema `ce22-which-economy/1`) has these fields:

- `layers` — the six strata of the dependency graph, L0 (the input type) to L5 (the public entry).
- `nodes` — modules, declarations, and this study's new declarations (`CE22.*`, with their status).
- `edges` — each edge is `{from, to, rel}`. `rel` is one of:
  - `imports`
  - `uses_runtime`, `uses_proof`
  - `proves`, `refines`, `equals`
  - `serves`, `does_not_serve`
  - `needs_hypothesis`
  - `specified_by`
- `entry_points` — every way to ask a `which` question. Each entry gives the imports, the
  hypotheses, the work per question, and a status: serves, does not serve, or new.
- `measurements` — each number with the method that produced it and its status.
- `claims` — C1–C6 below. `missing_results` — M1–M6 below.
- `research_memory_links` — existing research cards this account bears on.

## 1. The shape in one picture

```
L5  Cascade.Ask ── Cascade.Checked          (13 settings; not needed)
        │ ask (.which a) = .which (askIn Setting.which a)   [Cascade.ask_which, rfl]
L4  Cascade.Answer.Which   Setting.which, WhichCorrect, whichExec, whichReferenceExec, account
        │
L3  Cascade.Answer.Setting / Contract / Search      askIn, askIn_sound, dispatch, SearchPolicy
L2  Inquiry.Which          WhichHolds, withWhich (one appended law), whichQ x, whichFamily
L1  polar machinery        Reference.runPolar, Inquiry.closureRun (+ Apparent, Locality), Ground, Frontier
L0  Cascade.Syntax         Cascade.Input  ──imports──► Cascade.FinHigraph ──► 724 Mathlib modules
```

The core reduction is in `Inquiry.Which`. A `which` question becomes `nDesc` polar questions:
append one law `λx. κ x ∧ p x` (`withWhich`), then ask the polar question "law[x]?" for each
declared description x (`whichQ`). The answer is the list of those polar verdicts, in index order
(`WhichCorrect`). Because the setting has one correct answer per question (`whichCorrect_functional`),
route order and policy can change cost and refusals, never the answer.

## 2. Imports: what must be carried (C1, C2)

*Observed* (traversal of the module import graph):

| import | modules in closure | Cascade-family | Mathlib |
|---|---:|---:|---:|
| `Cascade.Syntax` (the type `Cascade.Input`) | 2672 | 3 | **724** |
| `Cascade.Answer.Setting` (the dispatcher) | 670 | 2 | 0 |
| `Cascade.Answer.Which` | 2729 | 39 | 745 |
| `Cascade.Answer.Which` + `Cascade.Answer.Polar` | 2731 | 41 | 745 |
| `Cascade.Ask` | 2844 | 153 | 746 |
| `Cascade.Checked` | 2845 | 154 | 746 |

**C1. The right import is `Cascade.Answer.Which`, not `Cascade.Ask`.**
- `Cascade.ask (.which a)` is by definition `.which (askIn Setting.which a)` (`Cascade.ask_which`,
  proved by `rfl`).
- `Cascade.askIn_sound` (in `Cascade.Answer.Setting`) gives `WhichCorrect` for the answers of
  `askIn Setting.which`. So the same answers, with the same guarantee, are available from the lower
  module.
- `Cascade.Ask` adds 114 Cascade-family modules (joint, relational, stand-ins, presentations, tree
  families, requests, ...) and one Mathlib module. A `which`-only application uses none of them.
- The cost also shows in proofs. The proof of `Cascade.ask_sound_which` reaches 106 Cascade-family
  modules and 136 Mathlib modules, because it goes through `askWith`'s match over all 13 settings.
  The setting-level `whichStatus_agree` reaches 21 and 47.

**C2. Most of the Mathlib cost comes with the input type, not with the procedure.**
- Importing `Cascade.Syntax` to get the type `Cascade.Input` brings 724 Mathlib modules, through
  `Cascade.FinHigraph`.
- The code `whichExec` actually runs refers to 18 Cascade modules and one Mathlib declaration
  (`Mathlib.Data.List.Defs`). Validation (`validateWhich`) refers to none.
- The remaining 21 Mathlib modules arrive through umbrella imports: `Cascade.Core` is imported by
  `Inquiry.Basic` and `Cascade.Answer.View`, and pulls in Cost, Json, Exact, Relations and other
  modules the `which` path uses little of.
- So an application cannot get below about 2.7k modules without restructuring Cascade (M3). Once
  it pays for the input type, it pays almost nothing more for `which`.

## 3. Hypotheses: what must be established (C3)

| route | correctness theorem | hypotheses stated | hypotheses used |
|---|---|---|---|
| `which/status` (closure) | `whichStatus_agree` | `checkWF ∧ whichOK` | **`checkWF` only** |
| `which/reference` | `whichReference_agree` | `checkWF ∧ whichOK` | both (`checkWF_withWhich` needs `whichOK`) |
| entry | `askIn_sound` | none (the class tests discharge them) | — |

*Proved* (`CE22.whichExec_correct_of_wf`): every answer of `whichExec n a` satisfies
`WhichCorrect a` whenever `a.I.checkWF = true`.

The consequence is a trap. *Observed* on `Inquiry.Examples.IB`:
- With body `.constituent 99 (.v 0)` (a blob that does not exist) or `.constituent 1 (.v 1)` (an
  unbound variable), `whichOK` is false.
- `askIn` refuses both questions as out of scope.
- `whichExec` answers "determined no" for both descriptions. That answer **is** `WhichCorrect`,
  because `WhichCorrect` is defined through `fsem`, and `fsem` gives out-of-scope vocabulary a
  default reading.

So `whichOK` protects meaning, not correctness. The formal guarantee cannot distinguish an answer to
the question the user meant from an answer to the question `fsem` reads. An application that calls
routes directly must ensure scope itself: by construction, or with `decide`, which proves both
`checkWF` and `whichOK` on `IB`.

For inputs it builds itself, the application can discharge `checkWF` once per input:
- statically, with `decide` (it works on small inputs; *observed* on `IB`);
- or dynamically, with `Cascade.CheckedInput`.

`Cascade.Checked` saves only the entry's own call to `checkWF`. Each route's class test evaluates it
again (the module's own docstring says so). And importing `Cascade.Checked` costs the whole
`Cascade.Ask` closure.

## 4. Work per question (C4)

*Read* from the code under the default policy (`SearchPolicy.default`: state allowance 100000;
fallback on):

1. `validateWhich` evaluates `checkWF` and then `whichOK`.
2. `which/status`'s class test evaluates `checkWF && whichOK` again.
3. `statusList` runs `Inquiry.closureRun (withWhich I κ p) (whichQ I x) (some 100000)` for **every**
   x < nDesc. Each run does its own full preparation: grounding, eliminating apparent couplings, the
   component search, and two frontier searches (the answer block and the separated guard on the
   rest). Nothing is shared between descriptions, although the satisfiability of the admissible
   family, which the separated guard decides, is the same for every x.
4. `statusList` is an ordinary strict `List.map`, and `firstStop` scans the finished list. So all
   `nDesc` searches run even when description 0 has already stopped at its allowance.
5. If any description stops, the route declines. The reference fallback then runs its class test
   (`checkWF && whichOK` a third time) and `nDesc` fresh reference searches from scratch.
   - *Observed*: with allowance 0 on `IB`, the default policy reports two declines, both at
     description 0; the strict policy reports one.
6. The counted-work allowance does not bound `which` searches. Only the state allowance bounds them,
   search by search. No complexity bound is claimed for any of this (Closure.lean: "No complexity
   bound is claimed").

Measured in the library's bench (`BENCH/results/MEASUREMENTS.md`):
- `which` 32×32 takes 65 ms; the coupled version takes 114 ms under the default policy and 85 ms
  under the strict one.
- For comparison, the polar one-description route answers fan 256 in 0.06 ms, where the unbudgeted
  closure takes 763 ms.

## 5. A route the account sees and the registry does not use (C5)

`Setting.Account.which` classifies each validated question as free or coupled family, and as unary
reference body (with qualification `tt`) or other body. Every class is then covered by the same route,
`which/status`. On the free/unary class, each per-description status question is exactly the kind of
question the polar setting answers with `polar/one-description`: one evaluation per candidate, never
declining.

*Proved* (`ce22/WhichFree.lean`):
- `CE22.statusSem_eq_semanticAnswer`: for unary κ and p, the status of x equals
  `semanticAnswer I ⟨tt, inst x (κ ∧ p)⟩`.
- `CE22.statusSem_free`: on a free family with an acyclic organization, that status equals
  `if globalGuard I then Verdict.ofPoss (regionPoss I x (κ∧p)) else noAdmissible`.
- `CE22.whichFree_agree` and `CE22.whichFree_answers`: the route `whichFreeExec` is correct on its
  class test (`checkWF`, `freeFamily`, `uf κ`, `uf p`) and never declines.
- `CE22.Setting.whichFree`: a value of the library's own `Setting` type, built outside the library,
  that registers the new route before the library's two. `askIn` of it is sound by the library's
  generic theorem (`CE22.whichFree_sound`), and it agrees with `Setting.which` wherever both answer
  (`CE22.whichFree_agrees_with_library`).

*Observed* (interpreter, one run each, outputs identical by hash):

| input | `whichFreeExec` | `whichExec` | `askIn Setting.which` |
|---|---:|---:|---:|
| `freeFan 6 6` | 99 µs | 6.5 ms | 7.4 ms |
| `freeFan 8 8` | 86 µs | 12.2 ms | 13.0 ms |

The new route costs two more imported modules (`Cascade.Answer.Polar` and
`Cascade.DescriptionCount`).

Note that the qualification κ need only be unary here. The library's account requires κ = `tt` for
its "unary body" label; the route accepts any unary κ.

## 6. The answer is marginal; the joint answer is served elsewhere (C6)

`WhichCorrect` returns, for each description separately, whether it is certainly, possibly or
certainly not an answer. Those per-description results do not tell you which answers can hold
together. `Inquiry.Examples.which_marginals_lose_joint` gives two inputs, `IA` and `IB`, with the
same status lists but different joint families.

*Observed*: `askIn` returns the same status list for `IA` and `IB`. `Inquiry.whichFamily` over
[0,1] separates them: the answer set {0,1} is "determined no" in `IA` and possible in `IB`.

No entry of `Cascade.ask` returns the joint family. These declarations do:
- `Inquiry.whichFamily`: 2^|C| polar runs over a candidate set C, with a cap.
- `Inquiry.inspectWhich`: an inquiry entry, not wired into `Cascade.inquire`. It uses the
  *reference* statuses, and its candidate theorem `which_candidates_complete` is stated for those.
- `Cascade.DescriptionCount.possibleCounts`: counts only.

*Proved*: `CE22.possibleAnswers_complete` and `CE22.possibleAnswers_sound` show that **any** correct
status list (for example, one that `askIn` returns) determines exactly the candidate set C that
`whichFamily_correct` needs. `CE22.whichJoint_correct` and `CE22.whichJointExec` give the joint
family from an `ask` answer, with no reference run.

## 7. Entry points: serve / do not serve

| entry | serves? | imports | hypotheses | note |
|---|---|---|---|---|
| `askIn Setting.which` | **yes (recommended)** | `Cascade.Answer.Which` | none | sound; validated; fallback on |
| `Setting.which.askWith SearchPolicy.strict` | yes | same | none | no reference retry; refuses where the closure stops |
| `whichExec n` (route directly) | yes, with care | same | `checkWF` proof; scope ensured by the app | skips 2–3 `checkWF` runs; see §3's trap; `CE22.askIn_which_of_exec` shows it equals the entry on the answering branch |
| `CE22.Setting.whichFree` | yes (new) | + `Cascade.Answer.Polar` | none | fast on free×unary |
| `Cascade.ask (.which a)` | yes, heavier | `Cascade.Ask` | none | same answers as `askIn` |
| `Cascade.CheckedInput.askWhich` | yes, heavier | `Cascade.Checked` | `CheckedInput` | saves one `checkWF` per question |
| `Inquiry.whichFamily` / `CE22.whichJointExec` | joint family | `Inquiry.Which` / `Cascade.Answer.Which` | `checkWF`, `whichOK`, all runs verdicts | exponential, capped; `whichJointExec` does not test `whichOK`; validate first |
| `Inquiry.inspectWhich` | statuses + disjunction + family | `Inquiry.Inspect` | none to call | reference statuses only |
| `Cascade.ask (.polar …)` | only derived questions | `Cascade.Ask` | — | one description (`inst x (κ∧p)`), or "some x?" (`someQ κ p`) |
| `Cascade.Reference.run (.which …)` | **no** | — | — | always unsupported (`run_which_reason`) |
| `Cascade.inquire` | **no** | — | — | polar only |

## 8. Missing results, for the formalizer

- **M1** (done here; library form wanted): state `whichStatus_agree` and the `which/status` route's
  `Pre` with `checkWF` only.
- **M2**: register `which/free-unary` in `Setting.which`, and give the free×unary classes of
  `Setting.Account.which` the claim `.answers`. Use `whichFree_answers` together with validation.
- **M3**: separate the *type* `Cascade.Input`/`Org` from `Cascade.FinHigraph`'s Mathlib-dependent
  theory, or show that the dependency is necessary. Either way, say whether a question/answer client
  can avoid the 724 Mathlib modules.
- **M4**: a shared-preparation `which` procedure. Ground the input, eliminate apparent couplings and
  decide the separated guard once; then search each description's answer block. Prove it equal to
  `whichExec` on answers.
- **M5**: a short-circuiting status list that stops at the first exhausted description, with a
  theorem that the answers and the reasons for declining are unchanged.
- **M6**: a setting for the joint answer family (`WhichJointCorrect`: the set of answer sets of
  admissible interpretations), with a theorem that `WhichCorrect` is its marginal projection.

## 9. Independent review

A critic was given C1–C6 and the two Lean files, but not my reasoning. It worked read-only and saved
nothing. Its verdict: **all six claims hold, with these qualifications, which are adopted here.**

- **C1.** `ask (.which a)` is `Reply.which (askIn Setting.which a)`. It is the `askIn` result
  wrapped in `Reply.which`, not literally `askIn`. "Nothing a which-only app needs" is a judgment:
  `Cascade.Ask` also carries `Reply` and the `AskPolicy` plumbing, which an application wanting them
  would have to rebuild.
- **C2.** Put the denominator next to the figure. Of the 2670 modules in `FinHigraph`'s closure,
  1657 are Init/Std/Lean/Lake. Mathlib (724) is about 27% of all modules, and core Lean outweighs it.
  The critic confirmed independently that the runtime code reaches one Mathlib constant
  (`List.dedup`), with this caveat: `implemented_by` and `csimp` substitutions were not followed.
- **C3.** Proved for `which/status` only. `whichReference_agree` uses `whichOK` in its proof, through
  `checkWF_withWhich`. Whether `whichOK` is semantically needed by the reference fallback is
  **undecided**. The critic sharpened the trap: the body `.constituent 0 (.v 1)` (an unbound second
  variable) also gets confident "determined no" answers.
- **C4.** Confirmed by reading `#print Inquiry.closureRun`. Each description rebuilds `withWhich`,
  `constraintsFast`, `certifiedFixing`, `component`, `sepCheck` and the candidate array.
- **C5.**
  - (a) The route's class is `uf κ ∧ uf p`. That is wider than the account's class (κ = `tt`
    and `uf p`), as §5 already notes.
  - (b) "Never declines" is trivially true (`whichFree_answers` is `rfl`). The content of the route is
    its cost: one guard plus one evaluation for each candidate of each description.
- **C6.** `Ask.joint` is a different notion: one verdict over `Form.Joint.JInput`, not the family of
  `which` answer sets.
  - `whichJoint_correct` still needs `whichOK`. `whichJointExec` does not test it, so for unvalidated
    input its family part carries **no** guarantee. Use it after `validateWhich`, or after `askIn` has
    answered.
  - A possible rival, undecided: whether one candidate answer set is possible could be asked as a
    single polar question through `ask (.polar …)`. That gives access per set, not the family.
- The critic compiled the mathematics of `WhichFree.lean`, but not `WhichEconomy.lean`. I ran
  `lean_check` on both files (§12).

This is one review. The project's rule also asks for case-bank draws, which this study forbids. So
C1–C6 remain provisional.

## 10. What I could not establish

- No complexity bound for any `which` route; the library claims none either. My timings are
  interpreter runs on tiny inputs and only indicate direction.
- I did not observe that `statusList` evaluates every description after a stop (C4 item 4). That
  claim rests on Lean's strict evaluation and the code's shape.
- I did not test whether `decide` on `checkWF`/`whichOK` scales to inputs of realistic size.
  Open item p32gdtmf (a fast exact `checkWF`) bears on this.
- M3 is open: I did not check whether `Cascade.FinHigraph`'s Mathlib imports are needed by its type
  definitions or only by its theorems.
- Nothing here has been examined by case-bank draws.

## 11. Research memory this bears on

- z3rkd9pw: `which` answers are marginals. Open (b), a `which` over a family of suppliers, is
  untouched here.
- ksn8c2we: the public entry.
- m2ng9sse: kernel-reducible evaluation; related to the `decide` discharge in §3.
- p32gdtmf: a fast `checkWF`.
- cfgn48w4: honest total cost.
- ac322zzk: possible description counts.

## 12. Lean files and their checks

- `ce22/WhichEconomy.lean` (imports `Cascade.Answer.Which`): `lean_check` ok; 28 declarations;
  axioms `propext`, `Classical.choice`, `Quot.sound`; no warnings.
- `ce22/WhichFree.lean` (imports `Cascade.Answer.Which`, `Cascade.Answer.Polar`): `lean_check` ok;
  55 declarations; the same axioms; no warnings.
