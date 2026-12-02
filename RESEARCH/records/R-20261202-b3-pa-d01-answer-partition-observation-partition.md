+++
id = "R-20261202-b3-pa-d01-answer-partition-observation-partition"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D01"]
aliases = ["BookIII:PA-D01"]
requires = ["R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry", "R-20261202-b3-pa-c03-temporal-scope-instant-side"]
+++
# The answer partition, the observation partition, and settlement (Book III PA-D01)

**Original row:** Book III register `PA-D01` · The answer partition, the observation partition, and settlement. **Standing in the source:** partial. **Depends on:** PA-B01, PA-C03.

**Question.** For a defined, single-valued question on the case family, what are the answer classes; for a deterministic view, what are the observation classes; and when does the view, or one reported reading, warrant a definite answer?

**Remaining obligation.** (a) Instantiate both partitions on the sum-over-organizations family with a time-scoped question and a view indexed by the observer's location and time; the theorems above then apply, but the instantiation is not built. (b) The partition characterization on infinite admissible subtypes (an inherited open item). (c) A predicate separating 'answered by the record' from 'already confined by the family with no record', which the current 'determined' does not separate. (d) Settlement when readouts are themselves time-indexed or state-dependent.

**Discriminator.** One observation class that meets two answer classes: the view does not settle the question, and learning which organization obtains settles it on one branch and not on the other. A treatment that reports 'settled' for a reading whose class is empty has confused an empty family with a determined answer.

**Source IDs (as given).** Whole-condition questions: F5, P2, P3b, P4, B2b; Formal obligations: S0; Gen 9 coverage row (repealed): B1-R08; Foundation Register §4: XW-6; 34-parent reconciliation: D03; Child residual: G3-0532

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

**B3-A01 first return (2026-12-02, on locked N-r2; provisional), bearing on (d).** For a state coordinate with a dead-band law, a present reading settles the state outside the band and not inside it (`low_warrants_on`, `mid_underdetermined`). Over a three-stage record with an unknown beginning, the record settles the stage-2 state exactly when it touches an edge (`determined_iff_edged`). On an all-band record, any premise that settles it separates the two beginnings (`decider_reads_beginning`). Evidence: `COMMISSIONS/B3-A01/state/StateObservation.lean`.
