+++
id = "R-20261202-a10-entry-dependence-book-i"
kind = "idea"
status = "open"
targets = ["Book I", "Book III"]
sources = ["B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories/Revision.lean (`Inquiry`, `withdraw`, `exclusion_survives_iff`, `Copy.dependence_is_retained`, `Correct.reference_vs_snapshot`) (provisional, on N-r2)", "B3-A02 return, 599b2a463fcc63cbd3cee33917dac87a3d9702f8, COMMISSIONS/B3-A02/attribution/README.md (InputA constraints are unsourced)"]
related = ["R-20261202-b3-pa-e02-withdrawal", "R-20261202-b3-pa-e07-dependence-among-entries-corroboration", "R-20261202-b3-pa-e03-correction-act-changes", "R-20261201-finite-premise-support"]
+++
# Proposed Book I extension: entries with identity and dependence

**Proposal (not applied).** Book I's premise records identify premises by content, and N-r2's `InputA.constraints` are unsourced. Withdrawal of an entry, a copy or an inference needs entry tokens with a supplied justification structure. A plain dependence relation is not enough: it cannot express alternative support (critic's `RevisionProbe.no_rests_for_alternative_support`). With justification labels (`Justification.lean`: `In`, `exclusion_survives_iff_labels`), and in the dependence-filter special case, Book I's supports decide whether an exclusion survives a withdrawal (`exclusion_survives_iff`, via `Support.recorded_iff_support`), withdrawals commute and compose by union, and no function of base, contents, active set and family computes withdrawal (`Copy.dependence_is_retained`). Correction then needs a further supplied policy for copies (reference against snapshot), which changes answers (`Correct.reference_vs_snapshot`).

**What would decide placement.** Whether the dependence relation and copy policy are inquiry-generic (Book I) or specific to temporal records (Book III); whether derived dependence (from shared witnesses, B3-A10 `Records.lean`) can replace supplied `rests`. This is an addition, not the repair of an error in N-r2.
