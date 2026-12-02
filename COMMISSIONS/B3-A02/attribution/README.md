# What must an attribution preserve? Designation, existence and revision

**Phase A return for [B3-A02](../README.md), downstream of locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md).** Nothing here is adopted, and Books I–II are unchanged. The Lean is [`Designation.lean`](Designation.lean), and the independent enumeration is [`check.py`](check.py). Will's question and the hypotheses are in the [bearer](../../../RESEARCH/records/R-20261202-bearer-degrees-of-freedom.md) and [intended/observed](../../../RESEARCH/records/R-20261202-intended-observed-attribution.md) register entries.

## What was found

**N-r2's reference does two jobs.** `World.ref d` says which candidate description `d` concerns. Because admissibility requires that denotation implies existence, it also says that this candidate exists. A claim about a candidate that may not exist needs the first without the second. The attribution account here separates them:

- `desig d` is the candidate that a slot designates, existing or not;
- `ex k` is Boolean existence, as in N-r2;
- `spec k` is what an intended source calls for, read as its own coordinate.

N-r2's reference is recovered as designation of an existing candidate (`nativeRef`).

1. **Every N-r2 answer is recovered.** Every admitted N-r2 world is the native image of a case. Every native possible answer is an answer of an admitted case's image (`toWorld_ofWorld`, `native_possible_iff`). At the scope of N-r2's own language, the construction is conservative.
2. **The native language cannot see designation of an absent candidate.** Re-designate a slot among absent candidates, or between an absent candidate and nothing. The N-r2 world does not change. Every native formula, report, admissibility condition and answer therefore agrees (`absent_designation_invisible`). Suppose an observer reports that there is no valve at site S, where planned items 1 and 2 were each to go. On that admitted input, "does the report concern item 1?" is open across two cases with one native world (`designation_separates`). "The designated item is absent" and "the slot designates nothing" also have one native world while the first holds and the second fails (`absence_vs_nondesignation`). Here *existence*, *description non-denotation* and *which candidate a claim concerns* are distinct, and the native layer keeps only the first.
3. **Naming acquires existence.** Suppose a description is listed without `none`. Then admissibility forces it to denote an existing bearer, and an absence constraint on it empties the family (`naming_trap`). With `none` listed, the same constraint is satisfiable only by non-denotation (`absence_becomes_nondenotation`). By result 2, native non-denotation cannot be told apart from designating an absent candidate. An absence report thus either acquires an existence assumption from its subject's name or becomes a claim that the description failed.
4. **The strongest native rival works at a scope, with explicit supply.** Give each candidate its own description with candidates `[k, none]` and an auxiliary attribute `pres`. Couple them by two constraints: what the description denotes is present, and if the candidate exists the description denotes it. A presence claim is then a `pres = true` report, and an absence claim a `pres = false` report.
   - A presence claim has its accepted effect only under `strict`; under `ifDenotes` it is inert (`presence_polarity`).
   - An absence claim has its accepted effect only under `ifDenotes`; under `strict` it admits nothing (`absence_polarity`).
   - Policy is per source. An inventory source reporting one item present and another absent therefore has **no policy** that gives both reports their accepted effect (`no_single_policy`).
   - Split the source into a presence half and an absence half, and translate its acceptance through `τ`. Both claims then have exactly their intended effect, for acceptance and for recording alike (`split_source_faithful`).

   The rival therefore preserves the existence answers, acceptance and policy correction at this scope. It needs four supplies: the per-candidate description, two coupling constraints, the auxiliary attribute, and source splitting with a polarity translation. Withdrawal of a source must withdraw both halves.
5. **Reference correction separates the rivals.** Correct an absence claim from candidate 1 to candidate 2, with the evidence and physical situation unchanged. In the attribution account this is one change of designation. Candidate 1's field reopens, and candidate 2's is determined (`reference_correction`). In the native rival the claim's subject sits in two places: the description's candidate list and the coupling constraint. Change only the list, and every admitted world still makes candidate 1 absent while candidate 2's existence stays open (`stale_coupling`). Correction must be supplied as a coordinated rewrite of constraint syntax, not performed as a change of reference. Uncertain designation among absent candidates cannot be carried by native reference at all (result 2). The rival must add a further designation coordinate, which is the attribution account's primitive under another name.

**Answer to the central question at this scope.** Identity and existence are not independent coordinates in N-r2. Identity is read only through existence. For existence claims to keep their subject through introduction, acceptance, withdrawal and correction, an account must keep **which candidate each claim concerns independently of whether that candidate exists**. N-r2's family-level mathematics already suffices for the rest. This is evidence for Will's proposal that identity has its own structure. It is not a proof that every adequate foundation needs this particular primitive: a native encoding with an added designation coordinate is not excluded.

### The four-way field and Boolean existence

Will proposed that the four-way treatment of attribution arose from handling intended and observed existence honestly. The correspondence is now derived. Read every existence claim against one coordinate (`holdsFlat`). The field of "does k exist?" is then exactly the set of Boolean values consistent with every claim (`flat_field`). The four told statuses (Belnap's) map onto the four possible fields (`belnap_correspondence`):

| Told | Field |
|---|---|
| only *present* | {yes} |
| only *absent* | {no} |
| both | ∅ — no admissible case |
| neither | {yes, no} |

Under this reading the coherent discrepancy is a contradiction. A plan calls for the valve and an observer finds it absent, and the family is empty. Separate the roles: the plan's claim is read against what is called for, the observation against what exists. Actual existence is then determined *no*, what was called for is determined *yes*, and conformance is determined *no* (`role_separated_discrepancy`). In general the field of actual existence is the set of values consistent with the observed claims alone, provided the intended claims are jointly satisfiable (`separated_field`).

So the four-way structure is the told-status read through a role-forgetting acceptance. It is not a property of existence, which stays Boolean in every case. N-r2 avoids the empty family by giving the plan's source `record`. That preserves consistency at the price of making what the plan intended unanswerable. Through a description, intended content about an absent candidate is invisible to every native formula (N-r2's `unreferred_invisibleA`; result 7).

### Withdrawal: what a summary must retain

The commission's discriminator is legitimate in both accounts. Source A alone and sources A and B independently admit the same cases. Withdrawing A reopens the first and leaves the second determined (`withdraw_discriminates`).

- No function on admitted families computes source withdrawal (`no_withdraw_on_admitted`). This is the attribution-level form of N-r2's `Supply.no_withdraw_on_families`.
- Nor does any function on **content-identified** catalogues, because A's and B's claims have one content (`no_withdraw_on_contents`).
- The source-support summary, recording for each content the sources asserting it, is enough: withdrawal descends to it (`withdraw_via_support`).

This does **not** discriminate the attribution account from N-r2's complete machinery. N-r2's reports carry their source, and Book I's support theory (`Support.Alternatives`) is the same structure. What the native layer lacks is a source on *existence* claims. As constraints they are unsourced and identified by content. Through the result-4 encoding they acquire sources at the cost of the supply listed there. A copy of A presented as B's claim has the same summary as an independent B. Telling them apart needs supplied dependence among entries (register PA-E02/E07).

### Organization and simultaneous state

**Organization.** On an admitted world, two suppliers that differ only at a non-existent bearer give every formula the same value (`absent_organization_invisible`). The intended organization of a planned but absent item is therefore invisible to N-r2's language under every supplier. In the attribution account the intended claim stays with the designated candidate. Intended reach is determined while the actual-reach question is inapplicable, because it presupposes existence. Two cases differing only in the intended supplier share their native world (`planned_organization`). The split generalizes beyond attribute reports, and Book II's organizational attributions inherit the same issue.

**Simultaneous state.** Two inquiries admit only the joint configuration (on, off) of two channels. In one, source 0 observes that exactly one channel is active; in the other, that channel 2 is off. Source 1 observes channel 1 on in both. Withdrawing source 1 leaves the first with a joint, non-rectangular constraint and the second with a product of local constraints (`withdraw_changes_rectangularity`). Whether a whole-level compatibility is among the inquiry's constituents is not recoverable from the formed family. This is the same shape as the [three-channel result](../../B3-A01/degrees/StateOperations.lean): a summary that keeps every present answer is not a congruence for a further operation. There the operation was composition; here it is withdrawal. For state descriptions to be reused and revised, the formed family must carry the sourced constraints it was formed under.

## What this would change in Books I and II

This is a proposed reconstruction for discussion, not an amendment.

- **Book I §3.1.** Introduce *designation*, the candidate a description or claim concerns, before existence and attribution. Define denotation as designation of an existing candidate. `AdmissibleA.exist` then becomes a consequence of the definition rather than an admissibility clause. By `native_possible_iff` every existing reference-layer result is recovered on N-r2's language with its present hypotheses. The §3.1 sentence "nothing identifies bearers across interpretations" needs revisiting: candidate lists already use tokens as cross-case designations.
- **Book I §3.2.** Allow attributions whose content is existence and whose subject is a designated candidate. The record/accept distinction carries over. `ifDenotes` versus `strict` has no existence analogue once the subject is designated rather than denoted. Per-source policy cannot express a mixed-polarity existence source through the attribute encoding (`no_single_policy`).
- **Book I §3.4 and §9.3–9.4.** Constraints are unsourced and identified by content. Existence claims made as constraints cannot be withdrawn by source. Key the premise catalogue by entry and source beneath the reference layer; the support mathematics of §9.4 then applies unchanged.
- **Book II.** Atoms are read only at denoted, hence existing, bearers. Intended organization of a planned but absent constituent needs the same designation split. No Book II theorem examined here needs a different hypothesis.

**Placement.** Designation belongs at the start of Book I's account of attribution, before existence and value. This is a sequential change of the kind Will anticipated. The family algebra (§4), supports (§9) and fields (§2) are used as they stand.

## Evidence and recheck

- **Foundation.** This was a fresh session. The r2 archive digest and native manifest (372 files) were checked against the lock. The runtime from the repair commit was patched as in [R2_SETUP](../../B3-A01/R2_SETUP.md), provisioned from the 1.0.0 minimal bundle and verified. Build key `0100a243…9dea` matched, and `B3Smoke` imported cleanly.
- **Lean.** `lake env lean /abs/path/Designation.lean` from the r2 project elaborates with no errors, warnings or `sorry`. All 28 theorems use only `propext`, `Classical.choice` and `Quot.sound`, a subset, or none.
- **Adverse controls.** These ran in scratch copies and are not committed. Each fails at its added line:
  1. the two designations are equal;
  2. a strict absence report holds on the empty coupled world;
  3. withdrawing A from the A+B inquiry reopens;
  4. the role-forgetting and role-separated families coincide on the discrepancy.

  A sanity line, that withdrawing A from the A-only inquiry reopens, passes.
- **Independent enumeration.** `python3 -I -B COMMISSIONS/B3-A02/attribution/check.py` uses neither Lean nor the Lab. It re-derives native blindness on 12 cases, the policy-polarity table on all 9 coupled worlds, and the flat and separated fields and the Belnap correspondence for all 85 claim lists of length at most 3. It checks the support summary against direct withdrawal for 85 lists and both sources, and finds 2,412 ordered pairs of equal families, or equal content catalogues, that withdraw differently. It also checks the rectangularity witness.
- **Stipulated, not proved.**
  - Reading intended claims against a separate `spec` coordinate is an interpretation. The theorems hold of that reading.
  - The coupling constraints of result 4 are the rival's supply. Their fidelity to an actual planned item is a premise.
  - The site example and the inventory source are constructed discriminators.
- **Not performed.**
  - No original-record comparison or case-bank draw. No ledger snapshot was restored in this session, so no claim here concerns what a record warrants.
  - The Lab's relational evaluator was not used. It evaluates N-r2's language, which by result 2 cannot see the distinction at issue.
  - Identity across occasions and occupancy by reference (PR #15's open encoding) were not tested.
  - The rival with an explicit added designation coordinate was described, not formalized.

## Critic

See [CRITIC.md](CRITIC.md).

## The next question

Does designation also carry **identity**? Two plans may name the same planned-but-absent valve. Native co-reference requires both descriptions to denote, so it is false there; co-designation holds. Test whether co-designation, its correction (merge and split of candidates), and re-identification across occasions can be built on the designation layer. Use PR #15's occupancy-by-reference encoding and its profile-quotient boundary as the rival. If they can, existence, identity and organization claims about candidates share one subject structure, and the remaining question for state is which operations preserve it. If they cannot, the failing operation identifies what identity needs beyond designation.
