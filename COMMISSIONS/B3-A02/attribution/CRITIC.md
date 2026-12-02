# Independent challenge

A fresh reviewer read the draft at commit `c630564` against N-r2's declarations and compiled its own probe, [`CriticProbe.lean`](CriticProbe.lean), on the verified r2 build. It also re-elaborated the candidate and ran `check.py`.

**Verdict.** The Lean is correct and the naming trap is real. The draft's central claim about N-r2 rested on a rival that was not the strongest.

## Strongest objection (adopted)

The draft attached each existence claim to a description of its candidate (`[some k, none]`). That single choice produces the polarity asymmetry, the source split, `τ` and the stale coupling. The critic's rival instead attaches every claim to an existing **anchor** bearer as attribute flags:

- one standing coupling per candidate, `attrIs eA_k anchor true ↔ exists_ k`;
- "called for" flags;
- designation flags, with "exactly one candidate is the subject".

Proved in `CriticProbe.lean`:

| Theorem | Result |
|---|---|
| `one_policy_both_polarities` | One policy serves both polarities. |
| `designation_native` | "Does the report concern 1?" is answered natively, yes in one admitted world and no in another, with both candidates absent. |
| `correction_native`, `correction_reopens` | Reference correction is one constraint edit, after which candidate 1 reopens and candidate 2 is determined. |
| `discrepancy_native` | A strict plan and a strict observer give a nonempty family with a determined discrepancy. |

**Disposition.** The draft's results 3–5 were re-scoped. The per-candidate encoding is now presented as a weaker rival whose limits come from the naming trap, not as a limit of N-r2.

The headline is now that an absent bearer carries nothing but its absence (new `absent_attribute_invisible`, alongside `absent_organization_invisible`). N-r2 can therefore carry such claims only by moving the candidate into an anchor's attribute vocabulary. Both accounts answer and update the tested inquiry. A new primitive is not shown necessary. What separates the accounts is where the candidate lives, and that leads to the identity question now posed as next.

## Other objections

| # | Objection | Severity | Response |
|---|---|---|---|
| 1 | "Strongest native rival" and the §3.2 amendment hold only for the chosen encoding. | fatal to that wording | Adopted. The wording was removed and the §3.2 amendment withdrawn. |
| 2 | Native blindness is close to definitional: `toWorld` forgets designation by construction. | scope | Adopted. The README now says so. It claims only that native *reference* cannot hold the distinction. |
| 3 | Book I §3.1 deliberately denies cross-case token identity, so "does the report concern candidate 1?" presupposes a supply. | scope | Adopted. Both accounts need cross-case persistence of candidate names. It is listed as stipulated and raised as an observation for Book I. The draft's claim that candidate lists "already use" tokens this way was withdrawn. |
| 4 | `native_possible_iff` factors native semantics through cases. It does not relate the account's own admissibility to `InputA` or re-prove Book I theorems, and the existence clause moves into `dom` rather than disappearing. | scope | Adopted. Result 4 is restated accordingly. |
| 5 | The central answer overreached. | scope | Adopted. Restated as above. |
| 6 | `stale_coupling` is a deliberately partial correction. | wording | Adopted. It is presented as a limit of the weaker encoding. |
| 7 | The §9.3 amendment is unnecessary: `Support.fam` already indexes by entries, and anchor reports are sourced. | scope | Adopted. Withdrawn. The remaining gap is unsourced `InputA.constraints`. |
| 8 | The four-way results hold designation fixed and restate "field = consistent values"; `spec` is stipulated. | wording | Adopted. Labelled, with the observation that the substance is role separation, which the anchor encoding also implements. |
| 9 | `planned_organization` holds by definition, and `actualReach` merged "designates nothing" with "designates an absent candidate". | wording | `actualReach` now distinguishes them (`none` versus `some none`). The definitional status is stated. |
| 10 | `withdraw_changes_rectangularity` is generic. | wording | Adopted. It is stated as generic; the README keeps only its use for state reuse. |
| 11 | `check.py` re-implements the candidate's own encodings. | wording | Adopted. |
| 12 | The README linked a missing CRITIC.md. | wording | This file. |

## Where the critic found the work sound

- All 28 draft theorem statements matched their docstrings, and none had vacuous hypotheses.
- `naming_trap` and `absence_becomes_nondenotation` are correct observations about native reference.
- The polarity results are correct for their encoding.
- The withdrawal discriminator is legitimate and was correctly reported not to separate the accounts.
- The "not performed" disclosures are accurate.
- The next question about co-designation and merge/split is well chosen: it is where the anchor rival is weakest.

## Recheck after repair

`Designation.lean`, now 30 theorems with the new `absent_unreferred` and `absent_attribute_invisible`, and `CriticProbe.lean` both elaborate on r2 with no diagnostics or `sorry`. The axiom audit is unchanged in kind. The four adverse controls still fail at their added lines, and `check.py` passes.
