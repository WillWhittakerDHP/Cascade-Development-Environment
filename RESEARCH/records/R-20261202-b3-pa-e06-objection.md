+++
id = "R-20261202-b3-pa-e06-objection"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-E06", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-E06"]
requires = ["R-20261202-b3-pa-e01-acts-inquiry-their-classes", "R-20261202-b3-pa-e07-dependence-among-entries-corroboration"]
+++
# Objection (Book III PA-E06)

**Original row:** Book III register `PA-E06` · Objection. **Standing in the source:** open. **Depends on:** PA-E01, PA-E07.

**Question.** What does an objection challenge (an entry's content, its source's reliability, the law linking a reading to a phenomenon, a channel's meaning), who raises it, what force does it have under each admissible policy, and can the inquiry hold an unresolved, an accepted and a defeated challenge as three different states?

**Remaining obligation.** (a) Type the target of an objection and show that the four targets behave differently: content (a rival report); source reliability (a policy change for that source); a linking law (suspension of an inference, leaving the reading itself standing); a channel's meaning (the entry's compatibility relation becomes unknown). (b) Three policies on one case: record the dispute and change nothing; suspend the inference from the challenged entry; treat the objection as affirmative evidence of the contrary. State the field under each. (c) Reinstatement: an objection to the objector, and on which grounds the original evidence regains force; compare with the standing law's answer. (d) Adjudication of two contradictory retained statements needs an order on statements: a permutation-invariant selection rule either returns the contradiction or excludes a case some retained entry admits (inherited proposition, unported).

**Discriminator.** An inference from an indicator reading to a condition, with independent support for the reading. A second source disputes that the indicator monitors that condition. Under 'record' the field is unchanged; under 'suspend' it reopens while the reading stands; under 'affirmative contrary' it may be determined the other way or emptied. Then a third entry objects to the second source: the three policies must again give three statable fields.

**Source IDs (as given).** Whole-condition questions: RO; 34-parent reconciliation: E-G2-II-b; Child residual: THM-II.1+COR-II.2'+PROP-II.8+PROP-II.9+CONSTR-II.1-4, FUT-66

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Unresolved, upheld and defeated are three inquiry states: under each policy the unresolved family coincides with one resolved family (`unresolved_coincides`), and resolution separates them (`Objection.three_states`); credulous fields lie inside skeptical ones ([Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean)). Objections to laws are covered only by treating laws as catalogue entries; who raises an objection and its source reliability are not modelled.

**After the independent critique.** Objection now shares withdrawal's dependence semantics: a status under a policy withdraws the entries the policy does not keep (`objection_is_withdrawal`), so an upheld objection against an original removes its copies (`Copy.upheld_objection_removes_copy`, [Justification.lean](../../COMMISSIONS/B3-A10/histories/Justification.lean)). See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.
