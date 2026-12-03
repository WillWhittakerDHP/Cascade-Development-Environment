# Cascade Research Register

This is Cascade's continuing mathematical memory: ideas, questions, proposals, objections, discoveries, counterexamples, useful failures and connections across the books. Records preserve how our understanding changes and make earlier work available to new inquiry. An open question can remain valuable without becoming an assignment; a conditional obligation matters to the claim that needs it.

[Repository front door](../README.md) · [Owner's Book III proposals](BOOK_III_OWNER_PROPOSALS.md) · [Commissions and returns](../COMMISSIONS/README.md) · [Recovery and source history](MIGRATION.md)

## Find a question or connection

Browse [records](records/), follow their sources and related questions, or search from the repository root with the read-only Python 3.11+ helper:

```sh
python3 scripts/research-register.py list
python3 scripts/research-register.py list --target 'Book III'
python3 scripts/research-register.py list --kind obligation --target 'Book I'
python3 scripts/research-register.py list --status all --text 'observation'
python3 scripts/research-register.py show N:OBLIGATIONS:STATE
python3 scripts/research-register.py check
```

`list` shows open and deferred records by default; `--status all` includes resolved and retired records. `--target` matches a label, and `--text` searches the whole record, including sources and old IDs. `show` accepts a record ID or a qualified alias such as `FR:OP-3`. Ordinary Markdown and Git search work too. `check` checks file structure, IDs, aliases and links; it does not judge the mathematics or establish that recovery is complete.

The register connects Gen 9 recovery, Books I–II questions and obligations, Book III preparation, Lab findings and later investigations. The [migration receipt](MIGRATION.md) records recovered sources and gaps. Reviews and returns retain their own arguments and evidence; the register points to them and keeps the question's developing meaning in view.

## Connected Book III questions

These are routes into connected records. Follow, combine or regroup them as the mathematics suggests.

| Connection | Questions and sources |
| --- | --- |
| **Bearer, attribution, and meaning** | [Bearer foundation hypothesis](records/R-20261202-bearer-degrees-of-freedom.md), [intended and observed attribution](records/R-20261202-intended-observed-attribution.md), PA-A01–A04, B01–B02 and E03–E05. Explore common subjects, differently structured kinds of attribution, supply of meaning, interpretation, continuity, replacement and alternative organizations. Consequential reconstruction of Books I–II is available research. |
| **Operations and composed conditions** | [State formation](records/R-20261202-state-formation-operations.md), [exterior evidence and wholes](records/R-20261202-state-through-interfaces.md), PA-A02, B03–B06 and C01–C04. Study families of operations, their established mathematical names and laws, products, composition, converses, aggregation, Harel's work, passive conditions, tolerances and feedback. Relate constituent and whole conditions without assuming either a universal conjunction or irreducibility. |
| **Observability, estimation, and experimental inquiry** | [Observability and estimation](records/R-20261202-observability-and-estimation.md), [readings across operating states](records/R-20261202-per-state-readings.md), [observation coverage](records/R-20261202-observation-coverage-and-detection.md), PA-D01–D04 and D07–D09. Learn substantial bodies of theory from mathematics and explanatory prose; investigate histories, selected-target recovery, uncertainty, robust criteria, observers, and choosing useful operating conditions. |
| **Stages, histories, records, and revision** | [Stage composition](records/R-20261202-b3-stage-composition.md), [kinds of change](records/R-20261202-kinds-of-change.md), [reach of invalidation](records/R-20261202-reach-of-invalidation.md), PA-C03–C07, D05–D09 and E01–E09. Explore recurrence, irreversible change, missing stages, unknown beginnings, clocks, record summaries, correction, objection and support. Distinguish changes in the subject from changes in the inquiry. |
| **Role and later-book demands** | [Role and participation](records/R-20261202-n-obl-role.md), PA-G01–G05. Investigate assigned duty, available capacity or route, actual contribution, response, interaction, balance, location, causal relationships and normative criteria. Later placement need not postpone learning; a later obligation needs a particular claim and demonstrated missing supply. |

[PA-C09](records/R-20261202-b3-pa-c09-scope-audit-inherited-assumptions.md) and PA-F01–F04 connect these questions to inherited assumptions, the meaning of field records, execution and unexplored sources. They can reveal a missing premise or a worthwhile alternative. The [Owner's proposals](BOOK_III_OWNER_PROPOSALS.md) retain the motivating discussion alongside these developing formulations.

## Original Book III preparation

The [46 original questions](../COMMISSIONS/B3-A01/preparation/Questions.md), [preparation prose](../sources/BookIII-preparation/prose/README.md) and [prepared mathematical corpus](../sources/BookIII-preparation/README.md) remain available. The corpus uses the historical November 30 Second Assembly; the [adopted source identity](../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md) is recorded separately. Its definitions and proofs may offer useful mathematics, with their relationship to the adopted foundation still to examine.

| Original question family | Live records |
| --- | --- |
| [A: Subject and whole-level meaning](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-a01) | [A01](records/R-20261202-b3-pa-a01-subject-claim-candidate-referents.md) · [A02](records/R-20261202-b3-pa-a02-whole-level-meaning-makes.md) · [A03](records/R-20261202-b3-pa-a03-unsupplied-meaning-inapplicability-emptiness.md) · [A04](records/R-20261202-b3-pa-a04-same-subject-another-time.md) |
| [B: Organization and joint cases](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-b01) | [B01](records/R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry.md) · [B02](records/R-20261202-b3-pa-b02-comparing-presentations-subject.md) · [B03](records/R-20261202-b3-pa-b03-interacting-systems-common-history.md) · [B04](records/R-20261202-b3-pa-b04-joint-admissibility-internal-configurations.md) · [B05](records/R-20261202-b3-pa-b05-reach-between-whole-parts.md) · [B06](records/R-20261202-b3-pa-b06-which-internal-distinctions-whole.md) |
| [C: Values, time, regimes, and laws](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-c01) | [C01](records/R-20261202-b3-pa-c01-value-types-coordinates-that.md) · [C02](records/R-20261202-b3-pa-c02-criterion-applied-value-equality.md) · [C03](records/R-20261202-b3-pa-c03-temporal-scope-instant-side.md) · [C04](records/R-20261202-b3-pa-c04-regime-scope-given-condition.md) · [C05](records/R-20261202-b3-pa-c05-clocks-several-unanchored-dating.md) · [C06](records/R-20261202-b3-pa-c06-order-change-recurrence.md) · [C07](records/R-20261202-b3-pa-c07-time-like-property-ordinary.md) · [C08](records/R-20261202-b3-pa-c08-law-evidence-silence-which.md) · [C09](records/R-20261202-b3-pa-c09-scope-audit-inherited-assumptions.md) |
| [D: Observation and records](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-d01) | [D01](records/R-20261202-b3-pa-d01-answer-partition-observation-partition.md) · [D02](records/R-20261202-b3-pa-d02-which-observations-suffice-separating.md) · [D03](records/R-20261202-b3-pa-d03-positive-witness-universal-coverage.md) · [D04](records/R-20261202-b3-pa-d04-overlapping-partial-reports-compatibility.md) · [D05](records/R-20261202-b3-pa-d05-record-says-about-time.md) · [D06](records/R-20261202-b3-pa-d06-times-record-locality.md) · [D07](records/R-20261202-b3-pa-d07-sufficient-records-summaries-growth.md) · [D08](records/R-20261202-b3-pa-d08-joining-histories-known-part.md) · [D09](records/R-20261202-b3-pa-d09-loss-warrant-over-time.md) |
| [E: Inquiry acts and revision](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-e01) | [E01](records/R-20261202-b3-pa-e01-acts-inquiry-their-classes.md) · [E02](records/R-20261202-b3-pa-e02-withdrawal.md) · [E03](records/R-20261202-b3-pa-e03-correction-act-changes.md) · [E04](records/R-20261202-b3-pa-e04-correction-subject-organization.md) · [E05](records/R-20261202-b3-pa-e05-correction-channel-observation-time.md) · [E06](records/R-20261202-b3-pa-e06-objection.md) · [E07](records/R-20261202-b3-pa-e07-dependence-among-entries-corroboration.md) · [E08](records/R-20261202-b3-pa-e08-answers-recoverability-which-partition.md) · [E09](records/R-20261202-b3-pa-e09-changed-warrant-against-actual.md) |
| [F: Adequacy, execution, and source coverage](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-f01) | [F01](records/R-20261202-b3-pa-f01-frozen-test-anchored-recorder.md) · [F02](records/R-20261202-b3-pa-f02-claim-about-organized-wholes.md) · [F03](records/R-20261202-b3-pa-f03-execution-cost-interface-obligations.md) · [F04](records/R-20261202-b3-pa-f04-unexamined-source-ranges-that.md) |
| [G: Role and later subjects](../COMMISSIONS/B3-A01/preparation/Questions.md#pa-g01) | [G01](records/R-20261202-b3-pa-g01-exercised-role-response-presuppose.md) · [G02](records/R-20261202-b3-pa-g02-interaction-joint-dynamics-balance.md) · [G03](records/R-20261202-b3-pa-g03-location-position-orientation.md) · [G04](records/R-20261202-b3-pa-g04-physical-laws-confinement-causal.md) · [G05](records/R-20261202-b3-pa-g05-norms-consumers-series-endpoint.md) |

## What a record preserves

| Kind | Meaning |
| --- | --- |
| `idea` | A question, conjecture, proposed formulation, analogy or construction whose usefulness is still being explored. Preserve the original insight as well as its later mathematical expression. |
| `opportunity` | A possible use, specialization, generalization, transport, composition or improvement of available mathematics. Explain what is available and what the proposed connection might add. |
| `obligation` | A missing premise, distinction, construction, proof or capability needed for a particular claim. Say what depends on it and under which interpretation. A changed formulation may remove the need rather than discharge it. |

A discovery can suggest all three. Keep genuinely different claims distinguishable while linking their relationship. The same question may change kind as we learn more. A failed conjecture, objection or counterexample can remain valuable after its original proposal is abandoned.

The prose explains the question, why it matters, what has become clearer, assumptions doing consequential work, rival accounts, evidence and remaining uncertainty. A few sentences can suffice. Source links lead to the actual argument, proof, experiment or original discussion. Exact commits, declarations and archive identities are helpful where they determine what the evidence supports; an unavailable or incomplete source can be identified honestly.

Keep evidence distinctions in the prose: conjecture, conditional theorem, checked proof, experiment, interpretation and adopted mathematics have different standing. A proved conditional leaves its premises to establish in an application. A result on a provisional branch remains evidence at that source and scope. An unsuccessful comparison or a counterexample should remain visible when it changes the question.

## File format

Records live in `records/<id>.md`, with a small TOML header between `+++` lines and an ordinary Markdown title and body. This format supports search and link checking; its required fields are a technical file convention, not research stages or requirements for a conclusion.

For example, the header of the existing [kernel-checker opportunity](records/R-20261201-kernel-ask-checker.md) begins:

```text
+++
id = "R-20261201-kernel-ask-checker"
kind = "opportunity"
status = "open"
targets = ["Book I", "execution"]
sources = ["CascadeLab/docs/MATH_RETURN.md O-2 (repository commit 7947b53; Lab 1.0.0 manifest 4789a058…)", "CascadeLab/docs/EXTENSION_DOCKET.md X-9"]
+++
```

The required header fields are `id`, `kind`, `status`, `targets` and `sources`. The ID matches the filename and begins `R-`; it stays stable when the kind, topic or status changes. `targets` is a list of useful topics or mathematical homes and may be empty. `sources` is a nonempty list of source anchors. Existing labels such as `Book I`, `Book II`, `Book III` and `cross-book` make retrieval easier; several targets can apply.

Optional fields:

- `aliases`: qualified historical IDs for the same issue. Shared subject matter or a common source passage alone does not establish identity.
- `requires`, `enables`, `refines`, `supersedes`, `related`: lists of existing record IDs. Explain a consequential mathematical relationship in prose; a link by itself does not prove a dependency. An unimported source can be cited in the body without inventing a record.
- `disposition`: a short reason for a non-open status. The helper requires it for `deferred`, `resolved` and `retired` records.

## Keep the memory useful as understanding changes

| Status | Meaning |
| --- | --- |
| `open` | A live question, including partial results, unsettled interpretations and disputed findings. The body describes what is already known. |
| `deferred` | Still of interest, with a reason to revisit it in another context or after a relevant development. |
| `resolved` | Answered at a stated scope, with evidence and remaining qualifications visible. A narrower result may leave a broader question open. |
| `retired` | Superseded, duplicated, withdrawn, refuted or otherwise no longer an active question at its former scope. Preserve the reason and useful successor links. |

Ordinary discussion can enrich a record without a commission. Look for an existing home, update the question and evidence as understanding changes, and add a record when a distinct idea deserves one. Preserve original proposals, substantive objections, material failures and links to prior evidence. Git carries the editing history, so each record can explain the present understanding without accumulating a receipt for every turn.

Consolidate true duplicates with their aliases and source links intact. Reopen or refine a record when new evidence changes its answer, or when a reconstructed foundation changes what an older proof supports. Keep historically useful resolved or retired records findable. When branches contribute different findings to the same question, bring both into the account before deciding whether they agree. A status label neither adopts mathematics nor determines the next commission.

The record files are the maintained collection; derived views can be generated from them. Lab engineering detail belongs in the [Lab docket](../CascadeLab/docs/EXTENSION_DOCKET.md), and protected case narratives and exposure records stay in the [restricted case-bank store](../ledger/README.md). Link a mathematical connection here when useful. For investigating and assembling the mathematics, the [Phase A](../GUIDANCE/PHASE_A.md) and [Phase B](../GUIDANCE/PHASE_B.md) advice provides the surrounding context.
