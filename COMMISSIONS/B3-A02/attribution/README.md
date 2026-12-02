# What must an attribution preserve? Designation, existence and revision

**Phase A return for [B3-A02](../README.md), downstream of locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md).** Nothing here is adopted, and Books I–II are unchanged. Revised after an [independent critique](CRITIC.md), which found a stronger native rival than the draft's.

**Scope clarified in the subsequent handoff review.** This explanation now incorporates the limits recorded for [B3-A03](../../B3-A03/NOTES.md). The [original returned explanation at `599b2a4`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/599b2a463fcc63cbd3cee33917dac87a3d9702f8/COMMISSIONS/B3-A02/attribution/README.md), critic's report and proof files retain their original identities. The clarifications below change no Lean statement or proof.

| File | Contents |
|---|---|
| [`Designation.lean`](Designation.lean) | construction and proofs |
| [`CriticProbe.lean`](CriticProbe.lean) | the critic's anchor encoding |
| [`check.py`](check.py) | finite enumeration, independent of Lean |

Will's hypotheses are in the [bearer](../../../RESEARCH/records/R-20261202-bearer-degrees-of-freedom.md) and [intended/observed](../../../RESEARCH/records/R-20261202-intended-observed-attribution.md) register entries.

## What was found

**The tested native reference interface cannot retain which absent candidate a claim designates.** Admissibility requires that denotation implies existence. The reference-formula semantics reads ordinary attributes and supplied organization at denoted bearers. Under the relevant premises, changing an absent candidate's attributes or supplied relations is therefore invisible to that interface (`absent_attribute_invisible`, `absent_organization_invisible`). Native existence formulas can still mention candidate tokens directly. This is an interface result; it does not classify N-r2's generic-family or general-signature mathematics. Additional structure can retain:

- what was called for;
- which report concerns the candidate;
- what organization the candidate was meant to have.

Two places to store those claims were compared on the same existence inquiry: a plan, an observer, and an uncertain report subject. Each was run through acceptance, withdrawal and reference correction.

- **Attribution account (this construction).** Designation is split from existence. `desig d` is the candidate a claim slot concerns, existing or not. `ex k` is Boolean existence. `spec k` is what an intended source calls for. N-r2's reference is recovered as designation of an existing candidate.
- **Anchor encoding (the critic's).** The candidates' claims become attribute flags of one existing anchor bearer: the site, or the inquiry itself. Standing couplings tie each flag to the candidate: `eA_k ↔ exists_ k`, plus "exactly one candidate is the report's subject". Every claim is an ordinary sourced N-r2 report.

**Both answer and update the tested inquiry correctly.** The anchor encoding gives each existence report its intended effect under one policy, for either polarity (`one_policy_both_polarities`). It answers "does the report concern candidate 1?" natively on an admitted input (`designation_native`). It corrects reference by one constraint edit, after which candidate 1 reopens and candidate 2 is determined (`correction_native`, `correction_reopens`). It keeps a plan's call for an absent item as a determined discrepancy (`discrepancy_native`). At this scope, then, **N-r2 suffices, and a new primitive is not shown necessary.**

**The constructions give candidate information different representations.** In the attribution account, existence, designation and intended content use the candidate index directly. The anchor encoding represents the tested claims through flags on an existing bearer and explicit couplings. Native reference by itself does not identify an absent designee, but the successful anchor construction can preserve the distinction elsewhere. This does not prove that every native reconstruction must have the same form. Interpreting either representation as concerning the same proposed subject requires the relevant supplied identification. A designation interface implemented through an anchor is a legitimate possible relationship between the accounts.

### Supporting results

1. **Native reference conflates designation and existence.**
   - Re-designate a claim slot among absent candidates, or between an absent candidate and nothing. The native world is unchanged (`absent_designation_invisible`).
   - Take the admitted site example: an observer reports there is no valve at site S, where planned items 1 and 2 were each to go. "Does the report concern 1?" separates two cases with one native world (`designation_separates`). Designating an absent candidate and designating nothing also share a native world (`absence_vs_nondesignation`).

   This is close to definitional, because the projection is built to forget designation. Its content is that native *reference* cannot hold the distinction. The anchor encoding holds it elsewhere.
2. **Naming acquires existence.** A description listed without `none` forces its referent to exist, and an absence constraint on it empties the family (`naming_trap`). With `none` listed, the constraint is satisfiable only by non-denotation (`absence_becomes_nondenotation`). By result 1, that non-denotation is indistinguishable from designating an absent candidate. An absence report attached to a description of its subject either assumes existence or turns into a claim that the description failed. The anchor encoding avoids this by attaching the report to an existing anchor.
3. **A weaker rival fails, and why.** Attach each existence claim to its candidate's own description `[k, none]`, through an auxiliary attribute coupled to existence.
   - A presence claim then needs `strict`, and an absence claim needs `ifDenotes` (`presence_polarity`, `absence_polarity`).
   - So no single source policy serves a mixed inventory (`no_single_policy`).
   - Splitting the source with a polarity translation `τ` restores both claims (`split_source_faithful`).
   - Correcting the candidate list alone leaves a stale coupling. The old candidate is still decided and the new one left open (`stale_coupling`).

   These limits belong to this encoding, not to N-r2. Result 2 is their cause.
4. **Recovery.** Every admitted N-r2 world is the image of a case, and native possible answers are exactly those of the images (`toWorld_ofWorld`, `native_possible_iff`). This shows native semantics factors through the case structure. It does not relate the attribution account's own admissibility to `InputA` or re-prove any Book I theorem. The existence clause moves into the domain condition rather than disappearing.

### The four-way field and Boolean existence

Will proposed that the four-way treatment of attribution arose from handling intended and observed existence honestly. Read every existence claim against one coordinate. The field of "does k exist?" is then the set of Boolean values consistent with every claim (`flat_field`), and the four told statuses map onto the four fields (`belnap_correspondence`):

| Told | Field |
|---|---|
| only *present* | {yes} |
| only *absent* | {no} |
| both | ∅, no admissible case |
| neither | {yes, no} |

Under that reading, a plan calling for a valve plus an observer finding it absent is a contradiction. Separate the roles, and actual existence is determined *no*, what was called for *yes*, and conformance *no* (`role_separated_discrepancy`). In the supplied separated account, with fixed designation and independently available existence/specification coordinates, the actual-existence field is settled by observed claims when the intended claims are jointly satisfiable (`separated_field`). This is not a general independence theorem for plans and actuality in every inquiry.

The correspondence is a restatement ("the field is the consistent values"). The role reading against a separate `spec` coordinate is stipulated, and these results hold the designation fixed. Read accordingly, the four-way structure is the told status under a role-forgetting acceptance. Existence stays Boolean in every case. The anchor encoding implements the same role separation as a separate called-for flag (`discrepancy_native`). The substance is **separating roles**, not a new primitive.

### Withdrawal: what a summary must retain

The commission's discriminator is legitimate in both accounts. Source A alone, and source-labelled supports from both A and B, admit the same cases. Withdrawing A reopens the first and leaves the second determined (`withdraw_discriminates`). Distinct labels do not by themselves establish independent evidence.

- No function on admitted families computes source withdrawal (`no_withdraw_on_admitted`).
- Nor does any function on content-identified catalogues (`no_withdraw_on_contents`).
- The source-support summary is enough (`withdraw_via_support`).

This is Book I's mathematics (`Supply.no_withdraw_on_families`, `Support.fam` indexed by entries, `Support.Alternatives`). It does not separate the rivals, because both keep sourced entries. In N-r2 the only gap is that `InputA.constraints` carry no source. Existence claims made as constraints cannot be withdrawn by source, while anchor reports can. A copy of A presented as B's claim has the same summary as an independent B. Telling them apart needs supplied dependence among entries (register PA-E02/E07).

### Organization and simultaneous state

**Organization.** The supplier-locality result makes an absent candidate's proposed organization invisible to the tested native reference-formula semantics (`absent_organization_invisible`). The attribution example keeps intended reach with the designated candidate. Actual reach is inapplicable under its stipulated existence presupposition, distinguished from designating nothing (`planned_organization`). Reach flags and suitable couplings suggest an anchor reconstruction, but a general organization-preserving translation was not established here. Broader family/signature constructions remain available to investigate.

**Simultaneous state.** Two inquiries admit only the joint configuration (on, off) of two channels. Withdrawing the same source leaves one with a joint, non-rectangular constraint and the other with a product (`withdraw_changes_rectangularity`). The statement is generic: equal intersections can have different factors. Its use here is that the formed family does not determine all retained grounds for revision. As in the [three-channel result](../../B3-A01/degrees/StateOperations.lean), a summary preserving present answers can omit information needed for a further operation. The chosen revision needs enough retained support; the demonstrated source-wide withdrawal can use the support summary above. No requirement to retain every original constraint or the whole history, uniquely minimal representation, or adequacy for all revisions was proved.

## What this would change in Books I and II

At this scope, no Book I or II theorem examined here needs a new hypothesis, and no amendment is required for the tested inquiry. Two possibilities for exposition or further construction are available:

- **Document the anchor pattern.** Describe this successful encoding of the tested claims, its explicit couplings and the interpretation of its candidate indices.
- **Develop a designation interface.** Introduce which candidate a claim concerns before asking whether it exists. The native-semantics factorization (`native_possible_iff`) supports one scoped connection, while co-designation and a general admissibility/update bridge remain to be developed.

These possibilities can be combined: an anchor may implement a designation interface. Expressive capacity, ease of use, mathematical structure and exposition are different considerations. A designation interface need not depend on proving that every anchor reconstruction fails.

Two observations hold under either option.

- **Cross-case identity of candidates.** Book I §3.1 permits one token to have different intended referents across interpretations. Fixed indices make the displayed functions mathematically well-defined. Reading an index as the same proposed subject across alternatives requires the relevant identification or correspondence, which the present examples supply rather than derive.
- **Unsourced constraints.** `InputA.constraints` are unsourced. The tested source-withdrawal operation needs a representation retaining its relevant source support. Anchor reports supply one such representation; earlier support mathematics supplies further machinery to investigate.

## Evidence and recheck

- **Foundation.** This was a fresh session. The r2 archive digest and native manifest (372 files) were checked against the lock. The runtime from the repair commit was patched as in [R2_SETUP](../../B3-A01/R2_SETUP.md), provisioned from the 1.0.0 minimal bundle and verified. Build key `0100a243…9dea` matched, and `B3Smoke` imported cleanly.
- **Lean.**
  - Running `lake env lean /abs/path/F.lean` from the r2 project elaborates `Designation.lean` and `CriticProbe.lean` with no errors, warnings or `sorry`.
  - The 30 theorems of `Designation.lean` and the 9 of `CriticProbe.lean` use only `propext`, `Classical.choice` and `Quot.sound`, a subset, or none.
  - The critic compiled its probe independently, and I recompiled it.
- **Adverse controls.** These ran in scratch copies and are not committed. Each fails at its added line:
  1. two different designations are equal;
  2. a strict absence report holds on the empty coupled world;
  3. withdrawing A from the A+B inquiry reopens;
  4. the role-forgetting and role-separated families coincide.

  A sanity line passes.
- **Finite enumeration.** `python3 -I -B COMMISSIONS/B3-A02/attribution/check.py` uses neither Lean nor the Lab. It re-derives:
  - native blindness on 12 cases;
  - the polarity table on all 9 coupled worlds;
  - the flat and separated fields and the Belnap correspondence for all 85 claim lists of length at most 3;
  - the support summary against direct withdrawal;
  - 2,412 ordered pairs of equal families, or equal content catalogues, that withdraw differently;
  - the rectangularity witness.

  It re-implements this construction's own encodings, so it checks their arithmetic, not whether a rival is strongest.
- **Stipulated, not proved.**
  - The role reading against `spec`.
  - Cross-case persistence of candidate names, in both accounts.
  - Both accounts' coupling constraints.
  - The constructed site and inventory examples.
- **Not performed.**
  - There was no original-record comparison or case-bank draw. No ledger snapshot was restored in this session, so no claim here concerns what a record warrants.
  - The Lab's relational evaluator was not used.
  - Identity across occasions, co-designation and merge/split were not tested.

## Critic's material objection and its disposition

The draft called the per-candidate-description encoding "the strongest native rival". On that basis it claimed that native N-r2 could not carry mixed-polarity sources, uncertain designation of absent candidates, or reference correction without coordinated rewriting. The critic's anchor encoding refutes all three in compiled Lean. **Adopted.** The headline, results 3–5, the four-way paragraph and the amendments were rewritten. The proposed amendments to Book I §§3.2 and 9.3 were withdrawn. The remaining objections and their dispositions are in [CRITIC.md](CRITIC.md).

## The next question

The issued follow-up is [B3-A03: what makes two attributions concern the same candidate?](../../B3-A03/README.md). It begins with simultaneous candidate identification and one consequential sourced revision, comparing the strongest existing reconstruction with an explicit identity account. Merge/split and cross-occasion re-identification are available discriminators where useful. The original prediction that an anchor must re-index every flag while designation changes one identification remains untested; both accounts may use indirection or correspondence maps.
