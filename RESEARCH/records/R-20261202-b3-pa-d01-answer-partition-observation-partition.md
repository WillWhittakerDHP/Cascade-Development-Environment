+++
id = "R-20261202-b3-pa-d01-answer-partition-observation-partition"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III preparation OPPORTUNITIES_AND_OBLIGATIONS.md, SHA-256 7cfe5b1c…100a, PA-D01; COMMISSIONS/B3-A01/preparation/Questions.md#pa-d01", "B3-A09 return 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd, COMMISSIONS/B3-A09/inquiry; COMMISSIONS/B3-A09/REVIEW.md"]
aliases = ["BookIII:PA-D01"]
requires = ["R-20261202-b3-pa-b01-organization-alternatives-inside-inquiry", "R-20261202-b3-pa-c03-temporal-scope-instant-side"]
+++
# Answer partitions, observation partitions and settlement

For a defined single-valued question, cases share an answer class when they give the same answer; for a deterministic view, they share an observation class when they give the same reading. When does that view resolve the question, and when does one reported reading determine an answer? The [preparation question](../../COMMISSIONS/B3-A01/preparation/Questions.md#pa-d01) asks this on organization-indexed, time-scoped families with location- and time-dependent observations.

## Resolution and nonempty evidence

N-r2's Resolves is already relative to an admitted family. As the [A09 review](../../COMMISSIONS/B3-A09/REVIEW.md) emphasizes, `resolves_iff_outcomes` says each outcome has at most one answer; it does not assert that every outcome is possible. A reading whose compatible class is empty does not determine an answer.

A useful discriminator is an observation class meeting two answer classes. Learning which organization obtains can settle the question on one branch but leave it open on another. An observer interpreted on consistent data and a set filter that also represents inconsistency can build on the existing family and nonemptiness machinery; they do not demonstrate an absence of conditional judgments in Book I.

Another distinction remains: a family can already confine a question before any reading is added. A predicate for information contributed by the record should distinguish that situation from an answer newly settled by it.

## Exact partitions and numerical reliability

Exact distinguishability does not measure stability. Distinct readings may determine distinct targets while arbitrarily close readings correspond to substantially different targets. Quantitative recovery needs a modulus, error model and relevant family. A threshold criterion can settle on a nonsingleton interval of compatible values; [PA-C02](R-20261202-b3-pa-c02-criterion-applied-value-equality.md) develops that connection.

Approximate agreement is generally nontransitive: for `epsilon > 0`, 0 is within `epsilon` of `epsilon`, and `epsilon` of `2 epsilon`, but 0 is not within `epsilon` of `2 epsilon`. This analytical example prevents replacing equality by closeness in the partition construction without further structure. Exact Boolean criterion answers still form ordinary partitions. Overlapping tolerance neighbourhoods and report compatibility need different relationships.

## Remaining instantiations

The full organization-indexed instantiation with temporal questions and observer location remains to be built and compared with the general inherited theorems. The preparation's infinite-admissible-subtype characterization is still a source-qualified open item to reconcile with those results. Time-indexed or state-dependent readouts and the distinction between prior confinement and record-contributed settlement remain substantive questions.

The provisional quantitative and observer results connect with these foundations but do not make an empty field determined or settle every original partition obligation.
