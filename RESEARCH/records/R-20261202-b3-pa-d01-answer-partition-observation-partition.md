+++
id = "R-20261202-b3-pa-d01-answer-partition-observation-partition"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-D01", "B3-A09 managing review, 2026-12-02 America/New_York, COMMISSIONS/B3-A09/REVIEW.md, PR #37 head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd on exact N-r2; provisional research, not adoption"]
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

## Reviewed A09 evidence and quantitative connections

[A09's review](../../COMMISSIONS/B3-A09/REVIEW.md) connects exact resolution, quantitative recovery, recursive observers and weighted evidence while keeping their different questions explicit. N-r2 Resolves is already relative to an admitted family, and resolves_iff_outcomes says every outcome has at most one answer; it does not assert that every outcome is possible. A09's distinction between an observer on consistent data and a set filter tracking inconsistency should therefore build on the existing family and nonemptiness machinery, not diagnose an absence of all conditional judgments in Book I.

The stability results show why an exact partition comparison does not measure numerical reliability. Distinct readings can determine distinct targets while arbitrarily small reading differences correspond to substantial target differences. Quantitative recovery asks for a supplied modulus and error model; a threshold criterion can be settled over a non-singleton interval of compatible values. See [PA-C02](R-20261202-b3-pa-c02-criterion-applied-value-equality.md).

A managing analytical discriminator keeps a proposed quantitative extension honest: for epsilon > 0, 0 is within epsilon of epsilon and epsilon is within epsilon of 2 epsilon, but 0 is not within epsilon of 2 epsilon. Approximate agreement is generally nontransitive and cannot simply replace equality in the answer-partition construction. Exact Boolean criteria retain ordinary answer partitions; overlapping tolerance neighborhoods and report compatibility call for their own relationships. This is an opportunity for quantitative foundations, not a newly formalized theorem or a closure of the original partition obligations.
