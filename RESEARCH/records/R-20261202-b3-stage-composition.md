+++
id = "R-20261202-b3-stage-composition"
kind = "idea"
status = "open"
targets = ["Book III"]
sources = ["Owner (Will Whittaker), message in the B3-A01 repair session, 2026-12-02 03:39 ET: Book III questions on the composition of stages; recorded by Claude in the historical B3-A01 repair session", "PR #11 stage-composition record, 3bfa883183bfeaffa834bfd9d786cd35e542da75, RESEARCH/records/R-20261202-b3-stage-composition.md; reconciled for the current public research memory without adopting a stage theory", "Will, broad exploration direction, 2026-12-02; RESEARCH/BOOK_III_OWNER_PROPOSALS.md#broad-exploration-is-the-default: reopen earlier proposals and pre-Phase-A questions for substantial connected or parallel research", "Managing reviews of B3-A05 and B3-A06 and substantial parallel commissions B3-A07–A10, 2026-12-02; COMMISSIONS/B3-REOPENED/README.md and FINDINGS.md (research, not adoption)", "B3-A10 managing review, 2026-12-02, COMMISSIONS/B3-A10/REVIEW.md; PR #36 head 166b6d6fe010d55a2608a99d45c5cd3b2bdd877b on exact N-r2; reviewed provisional research, not adoption"]
related = ["R-20261201-n-obl-state", "R-20261202-b3-pa-c06-order-change-recurrence", "R-20261202-b3-pa-c03-temporal-scope-instant-side", "R-20261202-b3-pa-c05-clocks-several-unanchored-dating", "R-20261202-b3-pa-d08-joining-histories-known-part", "R-20261202-b3-pa-c09-scope-audit-inherited-assumptions", "R-20261201-formation-transition", "R-20261202-state-formation-operations", "R-20261202-kinds-of-change", "R-20261202-observability-and-estimation"]
+++
# Composition of stages, alongside the composition of organization

**The Owner's question.** Book III should ask about compositional questions concerning *stages*, and not only those
concerning organization. The questions below are each given in the Owner's terms, followed by a provisional formulation.

- **Cyclic or acyclic.** Owner's terms: a state that returns ("on/off") versus one that does not ("deterioration or
  catastrophe etc."). Provisionally: does the stage structure admit a return to an earlier stage, and what changes when
  it does not?
- **Two steps or more than two.** Provisionally: what holds for a single transition, and what needs more than one?
- **All steps known or some unknown.** Provisionally: what can be said when intermediate stages occur but are not
  recorded?
- **Known beginning or the middle.** Owner's terms: "unknown beginning vs universe middle and such". Provisionally:
  inquiry that starts at an origin versus inquiry that enters a process already under way, whose earlier stages and
  start are not given.

The list is open-ended ("and such").

**Ordering, which is itself an open question.** The Owner expects these questions to come *after* the organizational
state questions, because state may first need to be more meaningful so that stages do not presuppose what they are
meant to explain. He also notes that "the opposite might be true". On that reading, some account of stages, such as
return versus no return, might be needed to say what a state is. Neither order is assumed here. Deciding the order is
part of the question.

**Where it touches existing records.**

- `PA-C06` asks when a return to an earlier configuration is significant, which is the cyclic case seen from
  observation.
- `PA-C05` covers undated or relative dating, which is near the unknown beginning.
- `PA-D08` covers histories known in part, which is near unknown steps.
- `PA-C03` covers transitions.
- `formation-transition` covers whether assembly and evolution commute, which is one meeting point of organizational
  and stage composition.
- Owner's "deterioration" is physical irreversibility. It is not the loss of warrant over time in
  `R-20261201-knowledge-deterioration` / `PA-D09`; keep the two apart.
- The prepared [Stages.lean](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/e0ef129380630292ab5f72163cc8bba8048bc5bc/COMMISSIONS/B3-A01/preparation/Stages.lean) indexes organizations by a stage. Its `oneStage_of_persist` result assumes a nonempty linear order of stages **and forward persistence of each link**. That result does not supply a general stage-composition theory. A linearly ordered sequence may revisit a state, so cyclic state behavior is not excluded by ordering the occasions alone. Unknown stages or non-persistent links need their own account, which bears on the scope audit in `PA-C09`.

**Current standing and direction.** The [original PR11 record](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/3bfa883183bfeaffa834bfd9d786cd35e542da75/RESEARCH/records/R-20261202-b3-stage-composition.md) supplied these questions and provisional formulations, not a mathematical return. Will's [broad exploration direction](../BOOK_III_OWNER_PROPOSALS.md#broad-exploration-is-the-default) brings them prominently into the active research program. Investigate families of stage and history constructions, their operations and contrasts, and how partial observations support claims across them. The questions about return, step count, missing stages and unknown beginnings are connected avenues of inquiry rather than four isolated required tests.

Connect this work with [observability and estimation](R-20261202-observability-and-estimation.md), [kinds of change](R-20261202-kinds-of-change.md), record continuation and the [full preparation corpus](../../sources/BookIII-preparation/README.md). State and stage formulations may develop together or expose a useful dependency in either direction. The reviewed identification and Harel fragments do not discharge this program, and another preliminary state probe is not a gate on it. The historical Book III hold is no longer a restriction on this record.

## Reviewed A10 evidence and live questions

[A10's managing review](../../COMMISSIONS/B3-A10/REVIEW.md) retains substantial connected results on exact N-r2. Returning to a full present implies periodic repetition under a single autonomous stationary update; conditional determinism with changing inputs is insufficient. A selected observed class can return without the full present returning. Monotone and strict potentials separate irreversible quantities from cycling coordinates.

Runs gives a constructive append law, local/global excursion criteria for unobserved stretches, and post-image inquiry from unknown beginnings. A reset can settle the present while the beginning stays open; unknown unrecorded occurrences can reopen the present even under deterministic evolution. The finite-cardinality bound concerns possible full presents under a total deterministic law and a fully specified word, not inclusion or monotonicity of every selected answer field.

Joint constructs a common word for two component histories exactly when shared events agree in order, under its word-and-endpoint interpretation. Three components can agree pairwise and still impose a cycle of ordering requirements; [PA-B03](R-20261202-b3-pa-b03-interacting-systems-common-history.md) retains that global compatibility question. Timed segments and partial-order histories remain substantial alternatives.

The general future-equivalence theorem in [PA-D07](R-20261202-b3-pa-d07-sufficient-records-summaries-growth.md) makes a useful state-from-histories construction available relative to chosen observations and operations. It does not settle one physical meaning of state or a required order for developing state and stage theory. Forty-three historical theorem bodies transfer in the specified Stages/Accounts fragments; forward persistence and supplied identity criteria retain their premises. No successor commission is issued.
