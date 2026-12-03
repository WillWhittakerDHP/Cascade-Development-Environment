+++
id = "R-20261202-b3-pa-e08-answers-recoverability-which-partition"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-E08", "B3-A10 managing review, 2026-12-02, COMMISSIONS/B3-A10/REVIEW.md; PR #36 head 166b6d6fe010d55a2608a99d45c5cd3b2bdd877b on exact N-r2; reviewed provisional research, not adoption", "B3-A09 managing review, 2026-12-02 America/New_York, COMMISSIONS/B3-A09/REVIEW.md, PR #37 head 8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd on exact N-r2; provisional research, not adoption"]
aliases = ["BookIII:PA-E08"]
requires = ["R-20261202-b3-pa-d06-times-record-locality", "R-20261202-b3-pa-e01-acts-inquiry-their-classes"]
+++
# As-of answers: recoverability, and which partition each verdict uses (Book III PA-E08)

**Original row:** Book III register `PA-E08` · As-of answers: recoverability, and which partition each verdict uses. **Standing in the source:** open. **Depends on:** PA-E01, PA-D06.

**Question.** After a revision act, which answers remain recoverable as of a prior state of the inquiry, and when the question's meaning or the case family has changed, which partition does each as-of verdict refer to?

**Remaining obligation.** (a) Two as-of questions for one past interval: what was warranted when the entry arrived, and what is warranted now about that interval; both must be answerable from the retained object. (b) With revision acts, 'held as of τ' must be defined on the prefix of the record including its acts; show which summaries lose it (latest-per-key; survivor set only). (c) When the family or the meaning of the question changes between the two inquiry states, each verdict is relative to its own (family, question) pair; a statement of when the earlier verdict transports to the later pair (same question, later family a restriction of the earlier) and when it does not. (d) Which archived conclusions survive an expansion of the language (inherited open item).

**Discriminator.** A verdict determined at inquiry state 1; at state 2 an organization alternative is removed and the whole-level word is reinterpreted. The state-1 verdict must be reported as an answer to the state-1 question on the state-1 family, and must not be compared with the state-2 verdict as if both partitioned one family.

**Source IDs (as given).** Whole-condition questions: P5e, R-asof; Child residual: G53, G06, G11, PROP-VII.8

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## Reviewed A10 evidence and live questions

[A10's review](../../COMMISSIONS/B3-A10/REVIEW.md) retains asOf_prefix for an initial inquiry state, fixed act semantics, fixed observation and a log prefix. It gives examples in which the present family forgets a prior answer. The bitemporal repair distinguishes the earlier accepted answer about one valid time from the revised accepted answer now about that same time, while retaining another coordinate in its product example.

These results support the two-index architecture but do not independently establish warrant. Recency selects among conflicting entries under policy; the newer report may be mistaken. Generic current uses the last eligible list entry and needs an admission-order invariant for a latest-stage interpretation.

The original changed-organization/changed-meaning discriminator remains open. Enriching the retained state with interpretations could support it, but the actual development does not yet recover the earlier question under its earlier meaning and grounds. A07's qualified as-made principle and transport theorem are relevant: original bindings or adequate translations may preserve content without retaining every representation literally. Mixed historical queries and revision consumers belong in [PA-D07](R-20261202-b3-pa-d07-sufficient-records-summaries-growth.md).

## Reviewed A09 evidence and live questions

[A09's review](../../COMMISSIONS/B3-A09/REVIEW.md) distinguishes forward filtering from recovering a physical past. Equal current compatible sets remain equal under the same fixed future updates (filt_future_eq), while merging dynamics can give equal current sets with different compatible initial sets (merge_loses_past). For globally injective deterministic dynamics, past_eq_preimage_of_injective recovers the full compatible initial family as the preimage of the current family under the known iterate.

Injectivity is a sufficient premise for that full-state result, not a general dividing line for historical inquiry. Analytically, a selected past question g is recoverable from an endpoint precisely when it is constant on the endpoint map's fibers within the compatible initial family P: Resolves P (f^[k]) g. For example, f(b,c) = (b,false) loses c but preserves the past value of b. Restrictions of the admitted domain can also make global injectivity unnecessary.

Recovery of physical conditions does not recover their earlier grounds or meaning. Even identity dynamics leave A10's independently supported and copied reports with the same present family but different withdrawal behavior. A09 does not supply source withdrawal, meaning-change or earlier-warrant semantics. Its future-answer map can include past-directed questions only on a carrier retaining enough history to define them; asking another question cannot restore data already erased from that carrier.

The exact relation between A09's future-answer map and A10's future equivalence is retained in [PA-D07](R-20261202-b3-pa-d07-sufficient-records-summaries-growth.md). Keep the original two as-of questions and the changed-organization/changed-meaning discriminator open. A shared treatment should preserve which physical time, inquiry stage, interpreted question and supporting grounds each verdict uses, with the adequacy of each retained summary tested against those consumers.
