# What must an attribution preserve? Designation, existence and revision

**Phase A return for [B3-A02](../README.md), downstream of locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md).** Nothing here is adopted, and Books I–II are unchanged. Revised after an [independent critique](CRITIC.md), which found a stronger native rival than the draft's.

| File | Contents |
|---|---|
| [`Designation.lean`](Designation.lean) | construction and proofs |
| [`CriticProbe.lean`](CriticProbe.lean) | the critic's anchor encoding |
| [`check.py`](check.py) | finite enumeration, independent of Lean |

Will's hypotheses are in the [bearer](../../../RESEARCH/records/R-20261202-bearer-degrees-of-freedom.md) and [intended/observed](../../../RESEARCH/records/R-20261202-intended-observed-attribution.md) register entries.

## What was found

**In N-r2, an absent bearer carries nothing but its absence.** Admissibility requires that denotation implies existence. No description refers to an absent bearer, and every formula reads attributes and organization only at referred bearers. On an admitted world, changing any attribute or any supplied relation of a non-existent bearer therefore changes no admissibility condition and no answer (`absent_attribute_invisible`, `absent_organization_invisible`). The only native fact about an absent bearer is `¬ exists_ b`. Every other claim about a planned-but-absent candidate has to be stored somewhere other than on that bearer:

- what was called for;
- which report concerns the candidate;
- what organization the candidate was meant to have.

Two places to store those claims were compared on the same existence inquiry: a plan, an observer, and an uncertain report subject. Each was run through acceptance, withdrawal and reference correction.

- **Attribution account (this construction).** Designation is split from existence. `desig d` is the candidate a claim slot concerns, existing or not. `ex k` is Boolean existence. `spec k` is what an intended source calls for. N-r2's reference is recovered as designation of an existing candidate.
- **Anchor encoding (the critic's).** The candidates' claims become attribute flags of one existing anchor bearer: the site, or the inquiry itself. Standing couplings tie each flag to the candidate: `eA_k ↔ exists_ k`, plus "exactly one candidate is the report's subject". Every claim is an ordinary sourced N-r2 report.

**Both answer and update the tested inquiry correctly.** The anchor encoding gives each existence report its intended effect under one policy, for either polarity (`one_policy_both_polarities`). It answers "does the report concern candidate 1?" natively on an admitted input (`designation_native`). It corrects reference by one constraint edit, after which candidate 1 reopens and candidate 2 is determined (`correction_native`, `correction_reopens`). It keeps a plan's call for an absent item as a determined discrepancy (`discrepancy_native`). At this scope, then, **N-r2 suffices, and a new primitive is not shown necessary.**

**What separates them is where a candidate lives.** In the attribution account an absent candidate is still a bearer-level subject. Its existence, designation and intended content attach to it. In the anchor encoding it is an attribute index of another bearer. Its link to the bearer token that would exist is one standing biconditional per kind of claim. Native reference, co-reference, `refIs` and the supplier never reach it. N-r2 can carry a claim about an absent candidate only by moving the candidate out of the bearer domain into its attribute vocabulary. That is precise evidence for Will's claim that identity has its own structure: the only native structure that carries identity is reference, and it cannot carry identity for an absent candidate. Whether a flag-indexed candidate is *the same subject* as the bearer it would be is an identity question the semantics does not decide. It is the next question (below).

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

Under that reading, a plan calling for a valve plus an observer finding it absent is a contradiction. Separate the roles, and actual existence is determined *no*, what was called for *yes*, and conformance *no* (`role_separated_discrepancy`). In general, actual existence is settled by the observed claims alone whenever the intended claims are jointly satisfiable (`separated_field`).

The correspondence is a restatement ("the field is the consistent values"). The role reading against a separate `spec` coordinate is stipulated, and these results hold the designation fixed. Read accordingly, the four-way structure is the told status under a role-forgetting acceptance. Existence stays Boolean in every case. The anchor encoding implements the same role separation as a separate called-for flag (`discrepancy_native`). The substance is **separating roles**, not a new primitive.

### Withdrawal: what a summary must retain

The commission's discriminator is legitimate in both accounts. Source A alone, and A and B independently, admit the same cases. Withdrawing A reopens the first and leaves the second determined (`withdraw_discriminates`).

- No function on admitted families computes source withdrawal (`no_withdraw_on_admitted`).
- Nor does any function on content-identified catalogues (`no_withdraw_on_contents`).
- The source-support summary is enough (`withdraw_via_support`).

This is Book I's mathematics (`Supply.no_withdraw_on_families`, `Support.fam` indexed by entries, `Support.Alternatives`). It does not separate the rivals, because both keep sourced entries. In N-r2 the only gap is that `InputA.constraints` carry no source. Existence claims made as constraints cannot be withdrawn by source, while anchor reports can. A copy of A presented as B's claim has the same summary as an independent B. Telling them apart needs supplied dependence among entries (register PA-E02/E07).

### Organization and simultaneous state

**Organization.** The intended organization of a planned-but-absent item is invisible to every native formula under every supplier (`absent_organization_invisible`). The attribution account keeps it with the designated candidate. There, intended reach is determined, while actual reach is inapplicable: it presupposes existence. That inapplicability is distinguished from designating nothing (`planned_organization`). The anchor encoding would need reach flags plus a standing coupling to the supplier for each organizational key. The difference in where the candidate lives carries over unchanged from existence to organization.

**Simultaneous state.** Two inquiries admit only the joint configuration (on, off) of two channels. Withdrawing the same source leaves one with a joint, non-rectangular constraint and the other with a product (`withdraw_changes_rectangularity`). The statement is generic: equal intersections can have different factors. Its use here is that whether a whole-level compatibility is among an inquiry's constituents cannot be recovered from the formed family. As in the [three-channel result](../../B3-A01/degrees/StateOperations.lean), a summary that keeps every present answer need not be a congruence for a further operation: composition there, withdrawal here. Reusing and revising a state description needs the sourced constraints it was formed under.

## What this would change in Books I and II

At this scope, no Book I or II theorem needs a new hypothesis, and no amendment is required for the tested inquiry. There is a genuine choice for discussion:

- **Option 1: document the anchor pattern.** Book I §3 would state that claims about candidates that may not exist are attributes of an existing anchor, coupled to existence by standing constraints. It would also note the cross-case reading of candidate tokens this needs. Nothing changes order.
- **Option 2: a designation layer.** Introduce designation at the start of Book I's account of attribution, before existence and value. Define denotation as designation of an existing candidate. Native semantics then factors through it (`native_possible_iff`). Absent candidates remain bearer-level subjects of reference, organization and co-designation.

Option 2 earns its place only if identity operations (below) fail or become unmanageable on the anchor pattern.

Two observations hold under either option.

- **Cross-case identity of candidates.** Book I §3.1 says deliberately that "two interpretations may use one token for different things". Yet every cross-case existence or designation question here presupposes that a candidate name means the same thing in every case. Both accounts need this as supply, and Book I leaves it unstated.
- **Unsourced constraints.** `InputA.constraints` are unsourced. Existence claims should be made as sourced reports, through an anchor, if they are to be withdrawn by source.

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

**Can identity operations be performed on candidates stored as an anchor's attribute indices?** Two plans name the same planned-but-absent valve. Later the inquiry finds that two candidates are one, or that one candidate is two. Separately, a unit is replaced across occasions.

Compare the anchor encoding with a designation layer on three operations:

- co-designation (native co-reference is false when the candidate is absent);
- merge and split of candidates;
- re-identification across occasions, against PR #15's occupancy-by-reference rival and profile-quotient boundary.

The anchor encoding must re-index every flag and standing coupling to merge two candidates. A designation layer changes one identification. If the anchor encoding can merge without losing a question or answer, Option 1 suffices and identity's structure lives in the attribute vocabulary. If it cannot, the failing operation shows what Book I's account of bearers needs before attribution.
