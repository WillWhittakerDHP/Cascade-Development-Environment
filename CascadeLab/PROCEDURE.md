# CascadeLab — research instruments, independent methods, and small extensions

Proposed standing working procedure for Book III and subsequent Cascade research. It is a development aid, not a mathematical specification, a governance checkpoint, or a commission to build a comprehensive framework. Adopt it as the Lab's working procedure when the Lab is established.

## 1. Authority and direction of dependency

- Cascade's Lean definitions and theorem statements are authoritative for formal meaning. Kernel-checked proofs establish the general mathematical claims. A certified executable result is authoritative only under its actual correctness contract and applicable hypotheses.
- CascadeLab is separately versioned. Its instruments may use an exact version of Cascade, including a thin Lean adapter in an external project, but the foundational mathematics must build and be intelligible without the Lab. During Book III, canonical N is read-only. An issue requiring changes to N belongs in the mathematical obligations or a separately adjudicated amendment proposal, not a Lab patch.
- Use Python as an ordinary orchestration option, not a required language or unique search strategy. Use other languages, solvers and algorithms when there is a concrete mathematical, computational or independence benefit. Do not build parallel full implementations merely for diversity.

## 2. Independence of research instruments

Maintain a small common experiment contract: exact mathematical source version and setting; question and typed input; supplied premises and their status; generator/selection rule and seed or reproducible input; instrument version and algorithm; full answer or refusal; applicable hypotheses; validation status and costs where relevant. Preserve information needed to discriminate different models. Never silently close an open family, collapse witnesses, or substitute a simplified answer for a full field or reply.

For consequential claims whose apparent support could depend on one representation or strategy, seek an independently structured challenge. Choose useful combinations of:

- small transparent enumeration against symbolic or structural search;
- independent encodings of the same specified problem, with explicit equivalence hypotheses;
- independent generators, exhaustive small domains, adversarial examples, and samples outside the development distribution;
- transformations with known expected effects (e.g. admissible relabeling, or family restriction where the theorem warrants the comparison);
- direct execution of the relevant Lean operation, or a kernel-checked witness/counterexample.

Agreement of implementations is not a proof. A second language with the same algorithm, translation or generator may share the same defect. Compare like meanings for computational agreement; investigate materially different meanings separately. Record disagreements and unsupported classes instead of resolving them by majority vote. A formal counterexample must be checked against the actual statement and hypotheses. Failure to find one is not a theorem unless exhaustiveness and correctness have themselves been established.

Not every module needs multiple backends. Retain the smallest useful independent check for the particular risk, and add another method only when it is likely to teach us something or materially strengthen verification.

## 3. Patch and extension procedure

When a substantive mathematical commission needs a research instrument:

1. **Need and reuse.** Identify the mathematical experiment or obstacle in a sentence. Look for an existing Lab capability or Cascade operation first. Invoke the latter rather than rewriting its semantics when feasible.
2. **Small isolated change.** Repair a tool, extend an existing capability, add an alternate strategy, or add a genuinely missing module in the smallest coherent independently testable change. Exploratory branches may fail. Do not refactor unrelated code or expand a general framework simply to accommodate a hypothetical future use.
3. **Check the boundary.** Supply a reproducible invocation, a small fixture with expected behavior, and a relevant adverse control for consequential failure modes. For a Lean bridge, test conversion/validation and complete reply preservation, including applicable refusal and error cases; distinguish execution failures from mathematical answers. For a consequential new strategy, compare against an independent method on bounded inputs and check its proposed witnesses or counterexamples in Lean. Run relevant inherited tests. State honestly any unavailable verification.
4. **Use, integrate or set aside.** Demonstrate the change on the mathematical task that motivated it. Keep useful, supported changes in a separately versioned Lab update. Keep failures that illuminate a real limitation as experiments or native mathematical regressions where warranted; do not retain every abandoned implementation. If a Lab issue begins to dominate the mathematical work, prefer an existing verified route, a small explicit experiment, or a precisely stated limitation and continue the substantive commission.
5. **Return a small update.** Include changed files, compatibility with the exact Cascade version, invocation and tests, result/limitation, and any changed interface or migration needed. Preserve a recoverable prior Lab version. No routine approval, separate Lab commission or extensive change narrative is required. A change to mathematical meaning or canonical source is not a Lab update.

Maintain a short capability index organized by purpose (construct, vary, search, compare, execute, audit, measure, visualize), pointing to actual runnable entry points, with supported inputs, examples and validation boundaries. Generate mechanical facts from code/tests where practicable. Retire duplicate tools only after checking their distinctive capabilities. No parallel historical ledger is needed in the mathematical books.

## 3a. Promotion from Level 1 (commission code) to the Lab

Added by commission CE-02 (step 5), from what promoting B3-A06's observability machinery actually needed.

- **Criteria.** A mathematical purpose; value beyond the experiment that produced it; understandable behaviour; meaningful tests, including at least one **full-answer fixture** (the expected output is a complete answer, compared on its meaningful content, ignoring incidental fields such as timestamps, paths, builds and timings) and an adverse control; an acceptable maintenance burden; standard library only, or an explicit Level 3 dependency request.
- **Self-test budget.** By default the instrument's routine self-test runs in ≤ 30 s and ≤ 2 GiB on the research server. This is a budget for the routine fixture, not a limit on what the instrument can compute: an expensive instrument can be promoted if its correctness is checked on a small, carefully chosen fixture, and extended verification suites can sit outside the routine sweep.
- **Exactness.** Exact arithmetic is expected wherever exact mathematical claims depend on it. Approximate numerical methods aren't excluded; an instrument that uses them says so, with its conditioning or convergence assumptions, in `trust` and `limits`.
- **Required index fields.** `origin`, `trust`, `cites`, `research` (see `cascadelab/registry.py`). Where Lean certifies each result rather than the instrument, `trust` says so. New instruments report result-level warrant (cross-checked, exploratory or Lean-certified, with the kind of examination, the build and the tested digest); existing ones add it as they're maintained.
- **Authority.** The archivist decides whether an instrument merits promotion. The engineer reviews and merges the Lab change (code, tests, receipts, index). The Owner merges agent briefs and this procedure.
- **Completion.** A promotion is done only once it's on `main`, with a receipt showing it `current` on the active build. New workspaces start from `main`, so that is where investigators meet it.

## 4. Keep the three kinds of cases distinct

- **Independent case bank:** retain the original Gen 9 population, sampler/guide, and usage/reservation records. Preregister claims, choose eligible families using metadata, freeze record-first readings and neutral questions, and only then expose encodings and results. Do not let automated tooling choose favorable cases or contaminate fresh holdouts. Follow the standing independent-draw requirement, including fresh families after a repair.
- **Generated mathematical experiments:** retain source family identity for case-inspired variations, and the generator, seed, parameters, and search scope for generated probes. These are useful for discovering discriminators, counterexamples and boundary cases; they are never counted as new independent case-family draws.
- **Native Lean regressions:** preserve meaningful mathematical counterexamples, certified behaviors and repairs under natural names in the relevant native layer, without dependency on the case bank or Lab. Distinguish Lean-validated inputs/answers from conjectures, unrun probes and unverified outputs. Promote claims to general theorems only through proof, not accumulated successful cases.

The Lab may automate mechanical parts of these processes and organize their evidence. It does not decide the ordinary-language warrant of a record, prove the truth of a premise merely by tagging it, or replace independent reading and mathematical criticism. Keep original and alternative faithful encodings, and distinguish extra substantive supply from a mathematical repair.

## 5. Measure success by the mathematics

Use the Lab to reduce repeated tool construction and increase the diversity and reproducibility of mathematical investigations. Do not require a Lab change in every commission, a fixed number of implementations, or broad support-tool work before investigating state or subsequent subjects. Start from existing instruments, amend them when actual research exposes a need, and retain the tools that earn their place. The mathematical result, its hypotheses, limitations and usefulness remain the primary return.
