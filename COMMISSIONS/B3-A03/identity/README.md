# What makes two attributions concern the same candidate?

**Phase A return for [B3-A03](../README.md), on locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md).** Nothing here is adopted, and Books I–II are unchanged. Revised after an [independent critique](CRITIC.md); its material objection and disposition are at the end.

| File | Contents |
|---|---|
| [`Identity.lean`](Identity.lean) | designation account, anchor account, bridge, coupling characterization, per-kind agreement, merge, worked revision |
| [`Hybrid.lean`](Hybrid.lean) | the worked inquiry in native N-r2: an anchor with an identity flag, linked to native reference |
| [`CriticProbe.lean`](CriticProbe.lean) | the critic's own constructions |
| [`check.py`](check.py) | finite enumeration, independent of Lean and the Lab |

## What was found

**What makes several attributions concern one candidate is an identification of the inquiry's handles.** It is an equivalence, supplied and withdrawn by sourced claims like any other attribution. It is meaningful whether or not the candidate exists, because existence is one attributed degree of freedom among others.

**What identification forces to agree is not identity's business.** It depends on the kind of attribution:

- A degree of freedom borne by the subject (existence, an actual condition, what a plan calls for *de re*) must agree across identified handles.
- A kind borne by the label (what this plan lists under this entry) need not.

Which kinds are which is part of each kind's supplied meaning (`agreement_is_per_kind`).

**What revision needs is to store each claim where it was made.** That means at the handle it was made about, with its source, and not at the subject it is currently believed to concern.

- *Stored at the handle* (both accounts compared below): accepting, withdrawing or correcting an identification is one edit to one sourced claim. Every answer, and every source's support for it, is recomputed correctly.
- *Stored at the subject* (merging: rewriting β's claims as α's once α ≡ β is accepted):
  - for subject-level kinds, every present answer survives (`merge_conservative`);
  - the identification can no longer be withdrawn (`no_split_after_merge`);
  - the record credits the observer alone with a conclusion that rested on the identification as well (`merge_misattributes`);
  - for a label-level kind, merging can even turn a consistent inquiry into an empty one (`merge_breaks_handle_kind`).

A merge that looks harmless on present fields hides a loss that appears only on revision. This is an instance of Book I §6.4: a view sufficient now can fail after a revision.

### Three things kept apart

- A **handle** is a label the inquiry introduces with a claim: "the valve the plan calls for" (α), "the item the observer looked for at site S" (β). Handles are the inquiry's own vocabulary, so a handle is the same label in every case. That is the status Book I §3.1 already gives descriptions, and it is the one cross-case identification this account supplies.
- A **claim slot** is a sourced claim: a value of one kind at a handle, or "α and β concern one subject", or "two subjects".
- A **proposed subject** is what a handle designates *in one case*. Subject tokens are internal to a case and are read only through the handles. Book I §3.1 denies that bearers are identified across interpretations, and the construction never needs it.

Three acts are also separated. Introducing α and β makes the question "same subject?" meaningful. A source asserts the identification by a claim. Accepting that source makes the claim constrain the family. The family is Book I's `Support.fam` over the accepted sources, so Book I's supports, essential premises and withdrawal apply without change.

### The worked revision

A plan calls for α. An observer reports that β is not present. A schedule (source 2) says α and β are one item. Either item may be absent. Kinds: `called`, an intended attribution read *de re*, and `present`, actual existence.

| Inquiry state | α present? | α conforms? | same subject? | β present? |
|---|---|---|---|---|
| all accepted | **no** (determined) | **no** | **yes** | no |
| identification withdrawn | open | open | open | **no**, still the observer's |
| corrected to "two items" | open | open | **no** | no |

- **Accepted.** There is a determined discrepancy about one absent subject: called for, not present (`accepted_discrepancy`). Intended and actual content stay in separate kinds, so identification does not collapse them.
- **Withdrawn.** The question "is α present?" can be asked again because every support of its answer contained the identification. In Book I's terms, source 2 is `Essential` to that exclusion. The observer's determination about β survives unchanged (`withdrawal_reopens`, `observer_survives`).
- **Corrected.** With the identification corrected to "two items", the same holds, and the identity question is determined *no* (`correction_to_distinct`).

Without the identification, evidence about β does not settle α.

### Comparing the accounts

**Designation account.**

- A case gives each handle a subject (`σ`), each subject a value of each subject-level kind, and each handle a value of each handle-level kind.
- "Same subject" is `σ α = σ β`.
- Which kinds are subject-level is a parameter, `sub`.

**Anchor account.** This is the strongest existing-language reconstruction found. It is the B3-A02 critic's anchor, extended with identity:

- Every kind is an attribute flag of one existing anchor, indexed by handle.
- Every identification is a flag indexed by a pair of handles.
- Each claim is a sourced report on one flag.
- Standing **couplings** make the identity flags an equivalence relation and the subject-level flags congruent with it.

**Bridge.** For every choice of subject-level kinds, the two accounts agree.

- A flag assignment is the handle-level view of a designation case exactly when it satisfies the couplings (`coupled_iff_view`).
- Every claim reads the same in both (`sat_view`).
- So for every claim list and every set of accepted sources, the anchor family is the image of the designation family, and every handle-level question has the same field (`famA_eq_image`, `field_bridge`).

Translation therefore commutes with acceptance, withdrawal and correction alike (`withdraw_commutes`).

The bridge is close to definitional, because `view` is built to match. Its content has three parts:

1. It needs a realization: identity classes become subjects.
2. It is uniform in the claim list and the accepted sources. That uniformity is what makes every such revision commute.
3. It refutes B3-A02's predicted advantage. Neither account re-indexes anything to accept or withdraw an identification; the anchor does it by one report on one identity flag.

**The anchor implements a designation interface.**

**What the anchor must be supplied, and the actual trade.**

- **A missing coupling gives a wrong field.** If a flag assignment violates reflexivity, symmetry, transitivity or congruence for a subject-level kind, there is a *consistent* inquiry of at most two claims on which it admits an answer that designation excludes (`uncoupled_changes_field`). Independence of the four couplings is not claimed.
- **The designation account cannot get its laws wrong; the anchor can.** Equivalence and congruence are theorems of function composition in the designation account. In the anchor they are supplied constraints, and every one must be present.
- **Adding vocabulary.** Adding a handle or a kind is outside the bridge, and there a weaker form of B3-A02's asymmetry survives:
  - designation adds one handle;
  - the anchor adds standing couplings: pairs and kinds O(n·k + n²), plus transitivity triangles.
- **Accepting or revising an identification** costs the same in both accounts.

**Identification alone does not shrink a field.** If an inquiry says nothing about β, accepting "α is β" changes no field of a question that ignores β (`identification_alone_conservative`). This is the upstream form of PA-A01's discriminator: learning co-designation alone must not decide what is open.

**Equal profiles do not identify.** Two admitted cases agree on every value at α and β, and differ only in whether α and β concern one subject (`profile_not_identity`). An anchor that read identity off value flags would collapse them. This preserves the B3-A01 profile-collapse boundary.

### In native N-r2

`Hybrid.lean` runs the worked inquiry in N-r2 itself, for two handles.

- **Native co-reference requires existence.** On an admitted world, a declared description that co-refers denotes an existing bearer (`coref_forces_existence`). "α and β are the same absent candidate" therefore cannot be said with co-reference. This is the identity counterpart of B3-A02's naming trap.
- **The hybrid anchor.** It carries an identity flag reported by the identifying source. The handles are also native descriptions, each able to denote bearer 1, bearer 2 or nothing. Its couplings make:
  - "α's subject exists" equivalent to `denotes α`;
  - native co-reference equivalent to "identified and present" (`coref_iff_identified_present`, which restates the couplings).
- **The worked inquiry natively.**
  - Accepted: the discrepancy is determined, and neither description denotes (`accepted_discrepancy`).
  - Withdrawn, by changing the identifier's policy to `record`: α's presence and the identification reopen, and β's absence stays (`withdrawal_reopens`).
  - With the subject present, α and β natively co-refer (`present_identity_native`).

**The critic's three-handle probe locates exactly where native reference helps.** N-r2 co-reference is transitive among denoting descriptions. With per-pair couplings it therefore enforces transitivity of identity for *present* subjects (`CriticProbe.transitive_when_present`), but admits "1≡2, 2≡3, 1≢3" among absent ones (`CriticProbe.intransitive_absent_admitted`). Absent identification needs explicit triangle couplings.

The hybrid also links only existence and identity to native reference: the anchor's called-for flag is not tied to the native attribute of the referent (`CriticProbe.hybrid_attribute_disconnect`).

The hybrid deliberately does not tie handles to fixed bearer tokens. B3-A02's coupling `eA k ↔ exists_ k` put α and β on tokens 1 and 2, which builds their distinctness into the labels. The hybrid instead needs as many bearer tokens per description as there can be distinct present subjects, and that is a supply.

## What this would change in Books I and II

No Book I or II theorem needs a new hypothesis for this experiment. The earliest natural home is **Book I §3.1**. Book I already has the right cross-case vocabulary: descriptions persist across interpretations, and bearers do not. It lacks designation without denotation, and any statement of which attributions identification must preserve.

Two options are open for discussion with Will.

- **Option A: document the pattern.** Identity of possibly absent candidates is carried by sourced identity flags on an anchor, under equivalence couplings and congruence couplings for the subject-level kinds. Native co-reference is its present-subject restriction, and it supplies transitivity only there. Nothing changes order. The couplings are the reader's obligation, and `uncoupled_changes_field` says exactly what an omission costs.
- **Option B: designation before existence.** Let a description designate a candidate whether or not it exists. Make existence a degree of freedom of the candidate, and define denotation as designation of an existing candidate (B3-A02's `nativeRef`). Co-designation is then an equivalence by structure, and congruence is a theorem *for the kinds declared subject-level*. Option B must still say which kinds those are, so it does not decide what agreement a kind requires. Two further changes would follow:
  - Designating nothing would also be needed (see below).
  - Book I's co-reference would become the restriction of co-designation to existing candidates.

The result here makes Option A sufficient for the tested fragment, so Option B is not forced. Option B's gain is that identity's laws cannot be mis-supplied, and that adding a handle is cheap. Its cost is a reordering of §3.

**Two observations hold under either option.**

- **Store claims where they were made.** Revising an identification needs each claim at the handle it was made about, with its source. Neither the simplest merge nor the accepted family suffices. Merging into subjects is a legitimate *view* for present answers about subject-level kinds; it is not a legitimate *record*. No characterization of every sufficient summary is claimed.
- **Declare each kind's agreement.** Every kind of attribution needs a declared agreement under identification, as part of its supplied meaning. The *de re* reading of a plan makes "called for" subject-level. Reading a plan as listing its own entries makes it label-level, and then two of its entries may name one subject inconsistently without contradiction.

## Evidence and recheck

- **Foundation.** This was a fresh session.
  - The r2 archive digest and the native manifest (372 files) were checked against the lock.
  - The repair commit's runtime was patched per [R2_SETUP](../../B3-A01/R2_SETUP.md), provisioned from the 1.0.0 minimal bundle and verified.
  - Build key `0100a243…9dea` matched, and `B3Smoke` imported cleanly.
- **Lean.** Running `lake env lean /abs/path/F.lean` from the r2 project elaborates three files with no errors, warnings or `sorry`:
  - `Identity.lean`: 39 theorems;
  - `Hybrid.lean`: 9 theorems;
  - `CriticProbe.lean`: 5 theorems.

  The axiom audit (`#print axioms` on every theorem, in scratch copies) found only `propext`, `Classical.choice` and `Quot.sound`, or a subset of them.
- **Adverse controls.** These ran in scratch copies and are not committed. Each fails at the expected step:
  1. dropping the identification from the worked inquiry breaks `accepted_discrepancy`;
  2. replacing the merge by the identity renaming breaks `merged_records_agree`;
  3. dropping the existence-congruence coupling from the hybrid breaks the native `accepted_discrepancy`;
  4. claiming the critic's inquiry inconsistent under the plan-level reading fails where congruence would be needed.
- **Finite enumeration.** `python3 -I -B COMMISSIONS/B3-A03/identity/check.py` uses neither Lean nor the Lab. It covers three handles and two kinds:
  - **coupled assignments are views:** this holds with both kinds subject-level (116 of 32,768) and with `called` handle-level (176);
  - **the bridge**, for all 4,526 claim sets of size at most 3, under both readings;
  - **uncoupled assignments:** each of the 32,652 satisfies a designation-unsatisfiable list;
  - **missing congruence:** dropping it for `present` leaves "is α present?" open in the worked inquiry;
  - **the worked inquiry's table**, re-derived;
  - **the merge obstruction**, in every class of two-handle inquiries with equal merged record and equal accepted family;
  - **the per-kind listing inquiry.**

  It re-implements the construction's definitions. It checks their arithmetic and the bridge's uniformity on this range, not whether the anchor is the strongest rival.
- **Supplied, not proved.**
  - The handle vocabulary's persistence across cases.
  - The anchor bearer's cross-case identity.
  - Which kinds are subject-level.
  - The hybrid's token supply.
  - The constructed example.
  - That every handle designates some candidate. Designating nothing is not modelled. Following Book I §3.1, adding it would make identity a partial equivalence, change the reflexivity coupling, and separate "two subjects" from "not the same subject". It is a real extension, not a detail.
- **Not performed.**
  - There was no original-record comparison or case-bank draw, and no claim here concerns what a record warrants. The plan, observer and schedule semantics are stipulated report semantics, not an observation model.
  - The Lab's instruments were not used. Lean and an independent enumeration discriminated the claims.
  - Cross-occasion re-identification and relational (organizational) kinds were not tested.
  - No native bridge for `n` handles was proved.

## Critic's material objection and its disposition

The draft's designation account read every attribution at the subject. Identified handles therefore agreed on *every* kind. The critic compiled an inquiry ("the plan lists α, not β; α is β") that an anchor congruent only for existence admits and no draft designation case did. At handle level the anchor was more expressive, and the draft's coupling-necessity claim and its "per-kind" wording were wrong.

**Adopted and repaired in the construction.**

- Handle-level kinds were added.
- Subject-level kinds became a supplied parameter.
- The bridge was re-proved for every choice.
- Two new results were added: `agreement_is_per_kind` and `merge_breaks_handle_kind`.
- A consistent-inquiry form of the coupling result replaced the inconsistency-only form.
- Option B was restated so that it does not settle what a kind must preserve.

The critic's three-handle native probe is adopted as a finding: native co-reference supplies transitivity of identity only for present subjects. The remaining objections and their dispositions are in [CRITIC.md](CRITIC.md).

## The next question

**What must an organizational attribution preserve under identification, and what does a revision then do to an organized whole?** A relational kind such as "α is connected to γ" must respect identification in each argument, if it is subject-level at all.

- Intended organization may be label-level, as the plan's drawing of its own entries.
- Actual organization is subject-level.

So intended and actual organization can fall on opposite sides of the line that this return found for unary kinds.

Two tests would follow:

1. **PA-A01's remaining discriminator on this footing.** Two certainly co-designated handles are open between two differently organized candidates, and a whole-level question must keep both answers.
2. **One identification revision through an organized whole.** Carry it through and see what Book II's correspondences preserve.

Together these would show whether Option B's structural congruence is worth reordering Book I §3, or whether the anchor's supplied couplings remain manageable once kinds are relational and absent identification needs its own transitivity.
