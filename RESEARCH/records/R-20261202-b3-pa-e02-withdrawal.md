+++
id = "R-20261202-b3-pa-e02-withdrawal"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-E02", "B3-A02 Phase A return, 599b2a463fcc63cbd3cee33917dac87a3d9702f8, COMMISSIONS/B3-A02/attribution (provisional, on N-r2)", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-E02"]
requires = ["R-20261202-b3-pa-e01-acts-inquiry-their-classes", "R-20261202-b3-pa-e07-dependence-among-entries-corroboration"]
+++
# Withdrawal (Book III PA-E02)

**Original row:** Book III register `PA-E02` · Withdrawal. **Standing in the source:** open. **Depends on:** PA-E01, PA-E07.

**Question.** When one identified assertion is withdrawn, what exactly is the target (an entry, a source, a premise), which conclusions lose their support, when is the same answer, a reopened field or restored consistency warranted, and what happens to a later inference that cited it?

**Remaining obligation.** (a) Fix the target type: an entry identity, not its content. On Book I's premise record a premise is identified by its content, so withdrawing one of two equal premises leaves the constraint in place; state what distinguishes two entries with equal content (PA-E07). (b) The three outcomes as theorems on the chosen object: same answer when the withdrawn entry was redundant for the question; a reopened field when it was the only separator; restored consistency when it was one side of a conflict. (c) Entry-specific withdrawal compared with Book I's source-wide retraction on one case. (d) The effect on a later inference that cited the withdrawn entry (PA-E07). (e) What was warranted when the entry stood must stay answerable (PA-E08).

**Discriminator.** Three variants of one record supporting an answer: the withdrawn entry is the sole support; there is a second, independent entry for the same occurrence; there is an apparent second entry that is a copy of the first. After withdrawal the field must reopen in the first, stay determined in the second, and in the third depend on whether withdrawing an entry withdraws its copies. An account that cannot tell the second from the third fails.

**Source IDs (as given).** Whole-condition questions: RW; Foundation Register §4: CP-1; Child residual: G42

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

**Evidence from B3-A02 (provisional, on a fixed subject).** [Return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/599b2a463fcc63cbd3cee33917dac87a3d9702f8/COMMISSIONS/B3-A02/attribution/README.md).

- One supporting source alone and two source-labelled supports admit the same family. Withdrawing the first source reopens the one-source inquiry and leaves the two-source inquiry determined. The labels do not establish evidential independence.
- No function on admitted families, and none on content-identified catalogues, computes source withdrawal.
- The source-support summary (for each content, the sources asserting it) suffices for the demonstrated source-wide withdrawal; no sufficiency for every kind of revision or uniquely minimal representation was proved.

This reuses Book I §9.3–9.4 support mathematics for the demonstrated source-wide operation; it does not discharge the entry-specific target and dependence questions above. Constraints in `InputA` are unsourced, so existence claims made as constraints cannot be withdrawn by source; sourced anchor reports can. Part (a), copies versus independent entries, remains open: a copy and an independent entry have the same support summary, so dependence must be supplied (PA-E07).

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Entry tokens with a `rests` relation fix the target as an entry; withdrawing removes what rests on it. The register's discriminator is proved in all three variants (`Copy.discriminator`). Survival of an exclusion is decided by Book I supports (`exclusion_survives_iff`). No function of base, contents, active set and family computes withdrawal (`Copy.dependence_is_retained`). For withdrawal consumers the exact retained record is the withdrawal profile (`fut_withdraw_iff_profile`) ([Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean)). Open: what a later inference that cited a withdrawn entry should become under policies other than full propagation; deriving `rests` from a record.

**After the independent critique.** The critic proved that the dependence-filter withdrawal cannot express alternative support (union-distributive), is destructive under re-admission and disagreed with the objection semantics. The return rebuilds withdrawal on justification labels ([Justification.lean](../../COMMISSIONS/B3-A10/histories/Justification.lean): `In`, `in_diff_iff`, `exclusion_survives_iff_labels`, `Alt.alternative_support`, `readmit_restores`, `admit_withdraw_comm`); a later inference that cited a withdrawn entry survives exactly when some environment of its label avoids the withdrawal. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.
