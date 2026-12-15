# CE-23 — Engineering assessment of the Phase C trials CT-01 to CT-04

15 December 2026. Edition `c-trial-1`; candidate foundation `ct01-probe` (branch probe/ct01-answers-bot-top, base v1.0.1). Nothing was enacted in production and no foundation was adopted. Each statement below says how it was established.

## Verdict

The route works for one bounded subject and four successive commissions:
- the edition isolates the mathematics;
- the probe carries the candidate across successors;
- juries caught two real overstatements before they stood.

It is not yet ready for unattended cleanup commissions. Four gaps need engineering first, and two of them are bookkeeping that would otherwise mislead the next lead:
1. A concluded commission shows as "never preserved".
2. The sweep ledger never learns what a consolidation decided.
3. Probe receipts attribute every build to the probe's first commission.
4. `release_check` is not gated by the stop.

## 1. Consolidation in the working edition (read from the edition, `research_changes` on n279hkh9 and h76neym6 since 20:00Z)

| Card | Born | State now |
|---|---|---|
| n279hkh9 | CT-02 | current account of the subject; 6 revisions (CT-02 ×2, CT-03 ×1, CT-04 ×3) |
| a29kdqd5, k8qcgs9p | CT-01 (edition only) | retired, carried completely into n279hkh9 |
| fqzr6e6k | production | retired *in the edition*, carried completely into n279hkh9 |
| xh64k2gk, j2ye8jws, xdf432t6 | production | unchanged; n279hkh9 relates to or depends on them |
| h76neym6 | CT-04 | open question: which structures transfer every route to the top |

Event counts in the focus: CT-01 11, CT-02 15, CT-03 1, CT-04 3+.

What the account now says, in one line: route answers transfer along every connection map (`Form.Pres.ans_of_edgeHom`). This is equivalent as a theorem to `ans_of_hom`, the homomorphism-of-interpretations form, and both directions compile in the candidate.

Untidy remains:
- n279hkh9 still has its pre-carry relations `refines a29kdqd5` and `relates fqzr6e6k` beside the `carries`. The CT-02 archivist flagged them. CT-04 removed `refines k8qcgs9p`.
- The note on `carries k8qcgs9p` still describes the superseded general statement ("source edge closure only"). `research_relate` refuses to update the note of an existing relation ("relation already present"). Removing and re-adding a complete carry would briefly un-retire the target. Relation notes need an edit path.
- The card cites probe tree 939d73bb. The final tree, fe8f56d8 (receipt ct01-probe/2026-12-15T231337Z.json, passed), differs only in a docstring.
- j2ye8jws's title overstates ("a member only under resolution"). This is recorded in n279hkh9 but not corrected in j2ye8jws itself, which was outside scope.

## 2. Archivist enactment

- **CT-02:** one archivist ENACT, run after the critic-2 consolidation jury. All 6 writes landed, none was refused, and the selective-exposure control showed no collateral revision or exposure (return `004-archivist-1-ct02-archivist-1-enact`).
- **CT-03 and CT-04:** the card changes were written by the lead with `research_revise` after jury verdicts, not by an archivist ENACT.
  - The skill allows this in an edition, so nothing was broken. But the separation that ENACT provides (an enactor who reports what actually landed) was absent for three of the account's six revisions.
  - The CT-03 lead's revision also duplicated the card's H1 title, because the service prepends the title and the claim began with it. The service accepted it silently. The duplicate was fixed in CT-04.
- **Recommendation:** have `research_revise` refuse or strip a claim that begins with the card's own title. For consequential card changes in C, either require ENACT or have the revise result list the jury returns it implements.

## 3. Exposed experimental dependencies

These are read from the edition's sweep (run 5174f297, 22:46Z) with `sweep_candidates(query="CE17Lex", state="all")`.
- **CE17Lex.Bridges / Named:** 10 leads, all still state `new`, although CT-02 decided each one ("answered in the foundation"). They come from two pins (exp:58fbd638 and exp:e55d262f), so each lead appears twice.
- **What breaks against the candidate** (judged by CT-02 critic-1 and formalizer-1):
  - `ans_of_ans_bot_of_struct`;
  - the rfls `ans_of_ans_bot_type_eq`, `ans_of_ans_bot_type_eq'` and `ans_top_of_hom_type_eq`;
  - the first examples of Bridges.lean;
  - because Named.lean imports Bridges.lean, the whole of Named.lean, including unrelated theorems.
  
  All remain valid at their pins.
- **The sweep runs against the adopted build only.** It still offers leads on `ans_of_ans_bot` and `ans_top_of_hom`, which the candidate removes, and it cannot see `ans_of_edgeHom`.
- **Cards exposed:** none. `research_grounds` shows j2ye8jws and xh64k2gk unexposed in the edition. n279hkh9 depends on xh64k2gk, not the reverse.
- **Recommendation:** an ENACT, or a lead's conclusion, should mark the sweep leads it decided (`sweep_mark`) in the edition ledger. A cleanup commission would otherwise be offered settled leads as new.

## 4. Succession cost

| Commission | Gateway calls | Why it ended |
|---|---|---|
| CT-01 | 121 | deliberately interrupted (CE-23 succession test); preserved in 2 passes |
| CT-02 | 228 | concluded; stopped by the engineering lead |
| CT-03 | 61 | concluded; stopped by the engineering lead (22:48Z) |
| CT-04 | about 40 by the end | Owner's CE-23 response |

Figures are from `lab_usage` since 20:30Z.

- **Recovery worked from durable state alone:** the cards, the probe's uncommitted diff, and returns marked taken up across each boundary. No successor needed a transcript.
- **The stop cost real work once.** CT-03 was stopped while its lead was still working. The next edit to the probe was refused ("commission CT-03 is stopped"), and the Owner's follow-up needed a new commission (CT-04) to do 2 examples' worth of Lean.
- **The release build slot serializes probe checks.** One slot at about 7 minutes cold, under 1 minute incremental, gave 2 busy refusals in CT-03.
- **Recommendation:** have the engineering lead's stop check for running lead activity, or make "concluded" a lead's own act.

## 5. Production isolation (checked from outside the edition, REST without a commission)

- `research_get` in production returns 404 for n279hkh9, h76neym6, a29kdqd5 and k8qcgs9p.
- `research_grounds` in production gives fqzr6e6k, xh64k2gk and j2ye8jws as not retired, current heads themselves, unexposed. So the edition's retirement of fqzr6e6k did not reach production.
- The session hook refused every commission-scoped call that named no Phase C commission. It accepted a call naming *any* Phase C commission, which is how CT-04 was opened from the CT-03 session.
- **Leak found: none.**
- **Gap:** `release_check` takes no commission and ran on the probe after CT-03's stop (22:55Z). A stopped lead can still build. This is harmless here, because a build only checks, but it is inconsistent with the stop.

## 6. Readiness for cleanup commissions

| Ready | Not ready |
|---|---|
| Edition isolation, fail-closed routing, the probe as candidate, successor recovery from durable state, juries in C | **Concluded vs. stopped:** CT-02 and CT-03 show preservation "stopped and never preserved", though their work is in the cards. The session-start hint then invites a needless PRESERVE. Add a concluded stop that needs no preservation. |
| | **Sweep ledger:** decided leads stay `new` (§3). |
| | **Attribution:** every probe receipt and the job log attribute builds to CT-01 (the probe's creator), including the ones run under CT-03 and CT-04. Record the calling commission. |
| | **Openings bookkeeping:** CT-01's `003-lead-openings-1` is still listed unread, although archivist-3 preserved it. Have PRESERVE mark what it consumed. |
| | **One subject per probe:** cleanup commissions on different subjects would each need their own probe, and probes share the single build slot. |

## Mathematical outcome (for the record; the account is n279hkh9)

- The top transfer needs, of its structure, only two things: licensed connections, and endpoints that are unowned or owned by holders (`ans_top_of_edgeOK`). It needs nothing of the target.
- Those two conditions are sufficient, not necessary. Witnesses: `UnlicW`, `NonHolderW`, `HomNotToTop`, `Vacuous`.
- The interpretation-based `ans_of_hom` and the leaf-free `ans_of_edgeHom` are equivalent as theorems, with both directions in Lean, because routes never read the leaf list. `ans_of_hom` keeps the logical reading and an independent proof method.
- The jury lesson (what a proof, a construction and a conclusion each require) is now in the Critic's and Formalizer's design (PR #425).
- The characterization of the structures that transfer every route is preserved as h76neym6 for a possible future commission.
- Not a conclusion under the firm rule: there were no case-bank draws, and the reviews came from the same line of commissions.
