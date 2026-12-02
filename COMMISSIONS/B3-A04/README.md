# B3-A04 — Harel configurations as conditions of a bearer

**Issued 2026-12-02. Will approved this brief and its questions/scope.** Start from the `research/b3-a04-harel-state` handoff, pin its commit, and create a work branch; return a PR targeting that handoff. Research base: `d2eb294317b5df85b6358e3370ce1619e3bfd6cb`, the verified B3-A03 return, with its [reviewed limits](../B3-A03/REVIEW.md). The foundation is locked [N-r2](../B3-A01/FOUNDATION_LOCK.md); use the [research setup](../B3-A01/R2_SETUP.md) and [Phase A advice](../../GUIDANCE/PHASE_A.md). The adopted source remains unchanged.

Will asks whether we are adequately examining Harel's established work on state in higraphs. His broader question concerns what operations make simultaneous state meaningful for a bearer.

## The question

**Can Harel's configurations be interpreted as simultaneous conditions of one identified bearer, with existing Cascade mathematics preserving their meaning through one consequential operation? What must be supplied for that connection?**

Start with Harel's [1987 statechart example, §3, Figures 19–20, pp. 242–243](https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/Statecharts.pdf#page=12). Its cross-region guarded operation is a useful discriminator. Use another equally small, precisely sourced fragment if it better exposes the question; explain the choice.

## One focused experiment

1. **Establish the configuration interpretation.** Distinguish state-description nodes, configuration values and their bearer. Alternative modes may concern the same bearer; assigning a new physical bearer to every mode would change that question. Try suitable value or occurrence tags, attributes or another serious construction. Do not infer an impossibility from one failed placement of bearers in blobs.
2. **Make the connection survive an operation.** Compare the source fragment and the Cascade representation under its selected labelled operation, including the context its guard reads. Ask whether a retained subsystem description sufficient for a current question remains sufficient in that use. Preserve admissible cases and labelled outcomes, or give a precise separating example and repair. Establish the hypotheses for the actual construction; a renamed answer bit or an assumed bridge is insufficient evidence.
3. **Show the inquiry consequence.** Use a partially informed family to distinguish a present-state answer from an answer about the operation's possible results. Keep configuration, admitted family and supporting evidence distinct. The operation tests one use of state; it does not define state by predictive usefulness or settle irreducibility.

Inspect and reuse the existing `PriorArt.Harel`, `FinHigraph` and `Correspondence.Harel` construction where it applies, alongside relevant Book I–II field, composition or sufficiency results. The [1988 appendix](https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/VisualFormalisms.pdf#page=15) and N-r2's prior-art account identify the static inheritance. The [1996 configuration/status distinction, pp. 298–300](https://bears.ece.ucsb.edu/class/ece253/papers/harel96.pdf#page=6), helps delimit the information the chosen operation reads. Name any semantic choice; give the source's strongest relevant construction a fair comparison.

## Useful stopping point

Return one intelligible worked interpretation, a Lean-checked bridge or scoped obstruction, and the decisive loss or preservation result. Direct reuse of an established theorem is a good outcome. Have an independent critic challenge the carrier, meaning map and operational comparison. Update the few affected [state-formation records](../../RESEARCH/records/R-20261202-state-formation-operations.md). Fixed identification isolates this experiment; the general identity, organization and state questions remain open.
