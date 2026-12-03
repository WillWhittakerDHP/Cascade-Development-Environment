+++
id = "R-20261202-b3-pa-e07-dependence-among-entries-corroboration"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-E07", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-E07"]
requires = ["R-20261202-b3-pa-e01-acts-inquiry-their-classes"]
+++
# Dependence among entries: corroboration, copies, shared witnesses and downstream conclusions (Book III PA-E07)

**Original row:** Book III register `PA-E07` · Dependence among entries: corroboration, copies, shared witnesses and downstream conclusions. **Standing in the source:** open. **Depends on:** PA-E01.

**Question.** How do the effects of withdrawal, correction and objection depend on whether other entries independently corroborate the target, merely copy it, share its witness, or were inferred from it?

**Remaining obligation.** (a) A dependence relation among entries with at least three kinds: same witness (one observation occasion), copy (content derived from another entry), inference (content derived from other entries plus a law). (b) For each revision act and each kind, the rule for what happens to the dependent entry, stated as alternatives where policies differ. (c) The cascade case: withdrawing an entry that others depended on. (d) Independence as a premise that must be supplied: two entries with equal content are independent only if the record says so.

**Discriminator.** Entry b was inferred from entry a and a law; entry c independently observes what b asserts. Withdraw a. An account must say whether b falls (it should, unless it has other support) and that c stands; the field for the question b and c both bear on stays determined because of c. Remove c and repeat: the field reopens.

**Source IDs (as given).** Book III open mathematics: O16; Gen 9 coverage row (repealed): B1-R03; Child residual: N-rest.COV-B1-R03, G17

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Copy against independent corroboration is decided by supplied dependence (`Copy.copy_vs_independent`); for records about occurrences, corroboration against double counting is decided by supplied alignment (`Corroboration.count_fields`; unsupplied alignment is the union, `unknown_eq_union`) ([Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean), [Records.lean](../../COMMISSIONS/B3-A10/histories/Records.lean)). Shared witnesses between inferences are not yet modelled separately from copying.

**After the independent critique.** Three supplies must be kept apart: occurrence alignment, observation-process provenance (a shared observation, e.g. a copy) and a source reliability or fault policy. Under contents taken as true, an agreeing independent report adds nothing until something is withdrawn; under a fault policy a copy and an independent report already differ in the present answer (critic's `RecordsProbe.corroboration_changes_present_answer`). Coverage attribution across sources is a further supply (`RecordsProbe.own_coverage_forces_alignment`). A support-theoretic account of reliability is open. See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted; the parent question stays open at its full breadth.
