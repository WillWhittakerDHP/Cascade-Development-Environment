+++
id = "R-20261202-b3-stage-composition"
kind = "idea"
status = "open"
targets = ["Book III"]
sources = ["Owner (Will Whittaker), message in the B3-A01 repair session, 2026-12-02 03:39 ET: Book III questions on the composition of stages; recorded by Claude in the historical B3-A01 repair session", "PR #11 stage-composition record, 3bfa883183bfeaffa834bfd9d786cd35e542da75, RESEARCH/records/R-20261202-b3-stage-composition.md; reconciled for the current public research memory without adopting a stage theory", "Will, broad exploration direction, 2026-12-02; RESEARCH/BOOK_III_OWNER_PROPOSALS.md#broad-exploration-is-the-default: reopen earlier proposals and pre-Phase-A questions for substantial connected or parallel research", "Managing reviews of B3-A05 and B3-A06 and substantial parallel commissions B3-A07–A10, 2026-12-02; COMMISSIONS/B3-REOPENED/README.md and FINDINGS.md (research, not adoption)", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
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


## Substantial continuation issued, December 2, 2026

[A10](../../COMMISSIONS/B3-A10/README.md) reopens stages, missing beginnings/intermediate stages, recurrence, partial histories, clocks and lawful composition. Preparation already contains key transport, relative simulation, joint histories and quantitative temporal results. The historical basis requires transfer to N-r2, not another prerequisite finite probe. The [shared reopening](../../COMMISSIONS/B3-REOPENED/README.md) preserves the parent question and identifies the exact research sources. This update neither closes the record nor adopts the mathematics.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

The four stage questions were developed as one subject on runs of labelled transition systems ([Runs.lean](../../COMMISSIONS/B3-A10/histories/Runs.lean)). Return of a present is two occasions; periodicity follows only from a stationary deterministic law on full presents (`periodic_of_return`), not under a relation or for an observation class. A strict potential forbids every return while a selected class keeps cycling (`wear_and_switch`): deterioration and on/off are coordinates of one history. Runs cut and glue at every position without premises (`run_append_iff`). Missing stages are governed by excursions of the law (`throughout_iff_no_excursion`). Unknown beginnings are post-images of an unknown start set (`post`, `present_field_eq_post`); the present can be settled while the beginning stays open. On the ordering question, the return proposes that neither comes first absolutely: a consumer class plus histories constructs an observational state (future equivalence, [Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean) `le_fut`), and which carrier is 'the' present is consumer-relative ([Ladder.lean](../../COMMISSIONS/B3-A10/histories/Ladder.lean)). Open: timed histories, partial-order histories, hidden events, organization change mid-history. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.
