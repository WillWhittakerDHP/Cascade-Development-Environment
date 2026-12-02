# Cascade Research Register

A living, cross-book collection of mathematical ideas, opportunities and obligations. The [root README](../README.md) is the starting point for current work and source handling; the [Phase A](../GUIDANCE/PHASE_A.md) and [Phase B](../GUIDANCE/PHASE_B.md) guides explain the surrounding work. The register is neither a schedule nor a second mathematical library. Its purpose is to make good ideas available when they become useful, and make unmet premises visible when they matter.

## For the current investigations

**Two parallel commissions — issued with Will's approval on 2026-12-02:**

| Commission | Relevant research memory |
| --- | --- |
| [B3-A05: Exterior evidence and the conditions of an organized whole](../COMMISSIONS/B3-A05/README.md), on `research/b3-a05-state-interfaces` | Will's [state-through-interfaces proposal](records/R-20261202-state-through-interfaces.md) and the [B3-A04 review](../COMMISSIONS/B3-A04/REVIEW.md). A focused experiment about hidden and whole conditions, with wider connections to value types, tolerances, feedback and role. |
| [B3-A06: Observability, estimation and questions about hidden state](../COMMISSIONS/B3-A06/README.md), on `research/b3-a06-observability` | The [observability and estimation opportunity](records/R-20261202-observability-and-estimation.md) links relevant existing questions; the [source guide](../COMMISSIONS/B3-A06/SOURCES.md) supports a substantive comparison with established mathematics. |

Neither investigation waits for the other's return. Share source-bound findings and reconcile overlapping record edits when bringing the returns together.

**B3-A03 has a bounded mathematical review.** Read the [review and residuals](../COMMISSIONS/B3-A03/REVIEW.md) alongside the [issued identification commission](../COMMISSIONS/B3-A03/README.md) and [return at `3249e60`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3249e6089cd673153286d4f22c29ca9b22ca4c83/COMMISSIONS/B3-A03/identity/README.md). The review identifies a worked identification and revision account within its stated fragment; the five existing records now expose its limits. No obligation is closed and no mathematics is adopted by this review.

**B3-A04 has returned and received a bounded provisional review.** Read the [review](../COMMISSIONS/B3-A04/REVIEW.md), [return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel/README.md) and [approved brief](../COMMISSIONS/B3-A04/README.md). Its evidence supports the [state-formation questions](records/R-20261202-state-formation-operations.md) at the reviewed scope. Issuing B3-A05 does not adopt the provisional mathematics or discharge the broader obligations.

Will's [bearer foundation hypothesis](records/R-20261202-bearer-degrees-of-freedom.md), the [subject and co-reference obligation, PA-A01](records/R-20261202-b3-pa-a01-subject-claim-candidate-referents.md), and [intended/observed attribution](records/R-20261202-intended-observed-attribution.md) remain live. Fixing a subject for one state experiment does not settle those broader questions.

Will's [stage-composition questions](records/R-20261202-b3-stage-composition.md) are also live: cyclic or acyclic stages, two or many steps, missing steps, and an unknown beginning. Whether these should follow state formation or help explain it remains an open question. They are available for the next choice of work; B3-A03 does not discharge them.

For other consequential leads, the recovered [kinds of change](records/R-20261202-kinds-of-change.md), [reach of invalidation](records/R-20261202-reach-of-invalidation.md), and [observation coverage](records/R-20261202-observation-coverage-and-detection.md) entries expose relevant earlier evidence and its limits. Use the filters below to find a different slice. These are entry points into the same records, not a second priority list.

The public research memory is published on `main`; each commission pins its starting snapshot. The B3-A06 issuance adds its opportunity and navigation without changing B3-A05's pinned starting point. Provisional returns remain evidence at their immutable commits; recording or exposing them does not adopt their mathematics. The [reconciliation receipt](MIGRATION.md#7-reconciliation-of-the-public-research-memory) identifies what was recovered and what remains source-qualified. Read each record's current evidence and residual, not its `open` label alone.

## What belongs here

- **Idea** (`idea`): a conjecture, possible formulation, analogy, question, or suggested construction not yet supported sufficiently to identify its usefulness. Keep the original insight as well as its developing mathematical formulation. A failed conjecture can still suggest another direction.
- **Opportunity** (`opportunity`): a concrete possible use, specialization, generalization, transport, composition, extension or improvement of available mathematics. State the available result and the prospective use or discriminator; do not presume applicability. An upstream generalization discovered through a downstream problem can be an opportunity.
- **Obligation** (`obligation`): a missing or unestablished premise, construction, proof, semantic distinction, executable capability, correction or dependency necessary for a specified claim or intended capability. State *what would be unwarranted without it*. An obligation can be conditional on a proposed formulation, or restricted to a particular scope or later book. It is not necessarily an immediate assignment.

A question can belong to any of these kinds. A discovery can produce an idea, reveal an opportunity and expose an obligation; keep their different claims separate if resolving one would not resolve the others. Reclassify on evidence; avoid recording every transient thought or routine implementation task. Ordinary Lab engineering remains in its own [extension docket](../CascadeLab/docs/EXTENSION_DOCKET.md); link a mathematically significant need to it rather than maintaining duplicate records. Exposure and case-bank administration remain in the protected ledger, not this register.

## One living record per issue

Keep the current record in `records/<id>.md`. Use a stable ID (e.g. `R-20261201-<short-topic>`; add a distinguishing suffix on collision), not a sequence allocated by a central agent. The ID does not encode kind, status, book or priority. The file can grow briefly while a question is active and then be condensed when its meaning is settled. Preserve a source-bound link to the original observation and material alternatives or counterexamples. Retain the actual proof, experiment, return, or interpretation in its appropriate source; the record is a doorway to that evidence, not a duplicate of it.

Small machine-readable TOML header between `+++` lines, followed by an ordinary Markdown heading and prose. Here is the shape, shown with an early draft of a real record (CL-01/02 MATH_RETURN O-2). The installed version, with its exact anchors, is `records/R-20261201-kernel-ask-checker.md`; do not create a second record for an issue already represented.

```text
+++
id = "R-20261201-kernel-ask-checker"
kind = "opportunity"
status = "open"
targets = ["Book I", "execution"]
sources = ["CL-03 CascadeLab/docs/BOOK_III_INTEGRATION.md, O-2; pin actual source when importing"]
+++
# Kernel-reducible checking of Book I instances

Book I `ask` currently supplies compiled evaluation, not a kernel-reducible
instance certification route through `ask`. A native checker might enable
kernel certification of particular answers where its adequacy and reduction
can be established. Investigate only if an authorized use needs that result.
The opportunity is not a claim that a checker exists, and a checked Lean
statement would not by itself establish the adequacy of the encoding.
```

Required header fields are only `id`, `kind`, `status`, `targets` (a list, possibly empty if placement is unknown), and `sources` (at least one meaningful source anchor, even if it is the current commission/return). Use `targets` for mathematical homes, downstream consumers, or useful topics; use consistent existing labels, e.g. `Book I`, `Book II`, `Book III`, `cross-book`. Multiple targets are expected. The origin is not necessarily the eventual home. Identify exact archive/manifest, commit or return, relative path and heading/row/declaration where available. Mark an incomplete source identity as such rather than inventing one. Preserve historically distinct meanings even when titles resemble one another.

Optional fields, only when useful:

- `aliases = [...]`: qualified old IDs for the *same* issue, e.g. `N:OBLIGATIONS:STATE`. A common source row for distinct issues belongs in each `sources`, not as an asserted identity alias.
- `requires = [...]`, `enables = [...]`, `refines = [...]`, `supersedes = [...]`, `related = [...]`: links to existing register IDs, with prose stating the actual conditional or mathematical relation if consequential. A dependency is a claim, not established by a link or textual similarity. An unavailable/unimported source ID may be referred to in prose without inventing a local record.
- `disposition = "..."`: concise reason for a non-open status; give supporting evidence in the body. Required for deferred, resolved and retired records.

In the prose, describe the mathematical question, why it matters, the relevant conditions, current evidence/limits, and a plausible discriminator or required result when known. A few sentences can be enough. For an obligation, name the dependent claim/use and what would discharge it (or invalidate its necessity); do not set a generic completion criterion that begs the question. For an opportunity, distinguish what is available from what would have to be proved or supplied. Record the strongest material contrary result, and pin verification to the source on which it was obtained. State whether the result is provisional, formally checked, adopted, experimental, disputed, or otherwise qualified; those are evidence distinctions, not additional lifecycle statuses.

## Edit, resolve, defer, retire, recover

| Status | Meaning |
| --- | --- |
| `open` | Live, including partially addressed, disputed, untested, and in-progress questions; state what is already known. |
| `deferred` | Still live but better considered upon a named condition, in a later book, after an identified prerequisite, or outside current scope. Give reason and revisit condition if known. |
| `resolved` | The question has an evidenced answer at its stated scope, or the obligation is discharged at that scope. Pin the proof/contract/test or separately authorized change; say provisional versus adopted. Retain any residual as a live record. |
| `retired` | Duplicated, superseded, invalidated, withdrawn, no longer relevant at a stated scope, or otherwise no longer an active research question. State why and point to the replacement when applicable. |

Add a small file on the branch doing the work; search before creating it. Edit it as the issue changes, rather than adding an endless stream of revisions. Existing source references and material evidence must not vanish. Update the current description and links with the work that changes them. Git provides the history; do not maintain an append-only revision log in every file. A partial resolution can refine the original, split a narrower remaining issue, or link a distinct new obligation. Do not conflate proof of a conditional with discharge of its premises, an exploratory test with a theorem, or proof on a branch with adoption of that branch. A rejected proposal can make its *conditional* obligation irrelevant; explain that it was not discharged by proof. A genuine upstream prerequisite cannot be retired because a downstream author forgot it, used a stronger assumption, or adopted a more optimistic name.

Keep a short resolved/retired record (or an alias/redirect) when it has historical significance, external references or a dependency. It falls out of the default live view. Consolidate true duplicates into one current entry; preserve qualified aliases, links, evidence and reasons. Remove an unreferenced trivial or erroneous draft outright by an ordinary Git diff when no substantive observation is lost; do not delete a consequential obligation to make a report look clean. Reopen a resolved/retired entry if new evidence invalidates its disposition. Reopen, refine or add a linked residual where a changed foundation makes an old result inapplicable; historic proof remains valid at its demonstrated identity/scope. Decisions about the mathematics, canonical changes and consequential acceptance remain governed by the actual commission, not a status label. Record updates do not authorize mathematical work or lift a source lock.

**Current coverage.** The register includes the Gen 9 recovery, N's detached live mathematics and obligations, the 46 Book III questions, native open questions and closeout findings, CL-01/02 returns, and the current Book III Phase A evidence. The remaining CL-05 migration and Gen 9 coverage follow-up are now exposed as source-qualified records, including the Foundation Register, Second Assembly docket, third-assembly aliases, Gen 9 hypotheses H/I/J/R, and the stage-composition questions. The [migration receipt](MIGRATION.md) preserves the original source identities and later reconciliation; imported historical resolutions retain their stated scope, and provisional proof reports remain provisional. Use a qualified alias such as `N:OBLIGATIONS:STATE`, `FR:OP-3` or `SecondAssembly:docket-3a`, or search a historical ID such as `G9R-D-08`. Protected case evidence stays in the restricted store.

## Find useful work without reading the entire history

From the repository root, the small read-only Python 3.11+ standard-library helper reads the Markdown records directly:

```sh
python3 scripts/research-register.py list
python3 scripts/research-register.py list --target 'Book III'
python3 scripts/research-register.py list --kind obligation --target 'Book I'
python3 scripts/research-register.py list --status all --text 'observation'
python3 scripts/research-register.py show R-20261201-example
python3 scripts/research-register.py check
```

`list` defaults to open and deferred; `--status all` includes closed/retired records. `--target` matches a label, `--text` searches the record (including sources/aliases). Use ordinary Git search/Markdown if preferred. `show` also accepts a qualified alias (an old ID) and names the record it belongs to. `check` detects malformed records, duplicate IDs/aliases, aliases that shadow an ID and dangling typed links; it neither judges the mathematics nor certifies completeness. `python3 -I -B RESEARCH/tests/register_selftest.py` exercises the lifecycle on synthetic records; routine CI runs both. The illustrative ID in `show` is not a real record. No separate editable index, database, UI, scheduler, service, workflow or Lab release is required. If there is value in a rendered overview, generate it from these same files; never edit a second master. The research register belongs outside the immutable native archives and alongside working branches. Pin the register revision used for a commission; record the mathematical baseline separately. Other branches may update the register without forcing a mathematical source change. Reconcile edits to the same record explicitly; never silently discard competing findings.

## Three useful review perspectives

In substantive Phase A work, read the relevant entries when choosing an experiment and revisit the ones the return used or changed. The lead or an existing critic can do either reading. Invite a separate reader when independent judgment could expose a missed rival, an assumed premise or a mistaken discharge. In a substantive Phase B assembly, the critic can challenge the relevant register dispositions while reviewing the candidate. A routine record edit goes through the work branch.

### Phase A — prospective opportunity review

Give a reviewer the actual commission question, pinned mathematical foundation, and register commit before the lead's conclusions are available if practical. Ask: Which few existing ideas might distinguish the live alternatives? Which earlier theorem or construction might be reused, which upstream generalization could unlock the current problem, and which conditional obligation might constrain it? Look both at the current book's targets and cross-book/enabling links; do not restrict search to keyword matches. Use the actual source and the [inheritance guide](../CascadeLab/docs/INHERITANCE_REVIEWER.md) (`dir show`, `dir uses`, `dir used-by`, `dir same-type`, `trace` where applicable). Return a short set of proposals with register IDs, why each bears on this question, and a concrete discriminator or dependency. Distinguish attractive speculation from established reuse. The investigator is free to decline on mathematical grounds or to discover a different route. Do not turn proposals into a new compulsory agenda, and preserve the lead's freedom to form a rival without priming every independent investigator.

Example commission: “Given this question and exact source, find existing register entries that could materially improve our formulation, supply a missing premise, or open an unexpected construction. Verify their standing against the source. Propose useful ways to try them, not a checklist. Tell us if nothing is relevant.”

### Phase A — retrospective use and dependency review

Read the actual return (proofs, definitions, implementation, tests, unresolved limits) against the relevant entries and their pinned identities. If a separate reviewer takes this assignment, give them those sources. Determine which were genuinely used, examined but not useful, not examined, newly relevant, partially or fully addressed, or accidentally assumed. Look for hidden prerequisites, duplicated mathematics, genuinely new ideas and downstream uses. Check claims of reuse with actual proof dependencies or independent formal argument, not vocabulary, import lists, or a trace validation alone. Distinguish a claim that was used from one discharged; discover use that the lead did not notice. Make the smallest meaningful record changes and preserve failures. A return can mention IDs and reasons in a few lines; it need not append a usage log to every record. Unused opportunities remain available, not failed requirements.

Example commission: “Read the actual Phase A work independently and compare it with the relevant register and earlier mathematics. What was used, left untested, or presupposed? What should be refined, added, reopened or linked? Give evidence and edits only for consequential items.”

### Phase B — adversarial opportunities and obligations review

Review the actual integrated candidate, source-bound evidence, and relevant register slice independently of the assembler's account. Challenge both the mathematical claims and the register's dispositions:

- Are claimed discharges real at their stated scope? Inspect definitions, hypotheses, Lean proofs, runtime/admissibility boundaries, counterexamples, and downstream use. Does a claimed solution silently supply the required result or narrow the question without saying so?
- Has a real obligation been omitted, downgraded, retired, or declared downstream merely to finish the book? Are current claims dependent on it? If conditional, are the conditions explicit and satisfied? Distinguish current-release blockers, bounded limits, independent later research, and optional opportunities.
- Have we missed a worthwhile common theorem, bridge, generalization, composition, or earlier natural home? Is an alleged opportunity already available, refuted, redundant, or better posed differently? Challenge the temptation to integrate everything merely because it is in the register.
- Do remaining or superseded records still describe their actual scope after reorganization? Did a useful adverse result disappear when the book was rewritten? Is the cited proof/evidence still applicable to the candidate identity? Inspect relevant dependencies and revise only on evidence.

Return the strongest material findings, proposed edits/links and any specific acceptance concern, with proofs/counterexamples when needed. No requirement to close all entries, resolve downstream books, force all opportunities into the release, or create work to justify the review. A coherent book can properly carry open questions. Major adopted releases preserve a snapshot of the register revision, not a frozen requirement to solve all of it. Keep the mathematical book intelligible without the register or its historical crosswalks.

## Capture and retrieval in ordinary collaboration

At the start of a substantive commission, identify the relevant slice or ask a prospective reviewer to find it; include the register revision when material. During work, record meaningful observations, links, or status changes directly on the work branch. On return, point to the changed records and actual evidence; use the retrospective or adversarial perspective as appropriate. Reconcile them with the accepted operational register through the ordinary PR process, without requiring adoption of provisional mathematics. Mark provisional evidence honestly. A future commissioner should be able to find relevant ideas, opportunities, and prerequisites without reading the old conversation, reopening retired experiments, or scanning an enormous appendix. The current operational register is a working research memory, not a substitute for independent investigation.
