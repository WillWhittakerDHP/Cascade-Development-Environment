# A11 environment, practice and commission repair — proposal

**Prepared for Will on December 3, 2026 (America/New_York). Held for review; no A11 reissue, operational deployment or mathematical adoption.**

This proposal responds to Will's [supplied diagnostic](DIAGNOSTIC_AS_SUPPLIED.md) and his correction that excursions were an example of Book II reuse in Book III, not the organizing question. It was checked against `main` at `c9270eb5f3c9a7c6632814ccd73c17913af4bc87`, the issued A11 collection at `11eba4180c9d2d1c4231b75cdbf6bac83b917c4e`, and the [PR #41 return](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/41) at `d35708a54e2d68453a311f4512c5138531eaf393`.

The repair has three aims: make the required sources and instruments usable at session start; make omissions visible while they can still be corrected; and express the full mathematical assignment as reviewable obligations without prescribing its conclusions. The verified A11 results remain useful provisional research. They do not amount to completion of the issued synthesis.

## Read the drafts

| Deliverable | Contents |
| --- | --- |
| [Bank and ledger environment](ENVIRONMENT_BANK.md) | Exact canonical Lab location, protected distribution, autonomous branch setup, executable documentation defect, implementation files and checks. |
| [N-r2 runtime and directory](ENVIRONMENT_RUNTIME.md) | Foundation cache, explicit source profiles, setup and CI selection, import-aware planning, source-bound directory and trace changes, implementation files and checks. |
| [Practice replacements](PRACTICES.md) | Draft operative text for required coverage planning, random case assessment, Lab searches and traces, a recorded reread, and return accounting. |
| [Held replacement A11 brief](../REISSUE_DRAFT.md) | A complete proposed assignment, concrete source and junction obligations, checkpoint, earlier-book reconstruction and an itemized acceptance checklist. |
| [Managing and companion edits](MANAGING_EDITS.md) | Exact draft wording for the README, agent entry, handoff, Owner proposals, existing register and source/publication instructions. |
| [Supplied diagnostic](DIAGNOSTIC_AS_SUPPLIED.md) | Preserved input. Its assertions are qualified by the audit below rather than silently rewritten. |

All commands or capabilities explicitly marked **proposed** require implementation and verification. No new release, cache digest, issued base, protected access grant or successful case draw is invented in these drafts. The replacement commission remains held even if this proposal is published for discussion.

## Decisions made in this proposal

### 1. The bank is a CascadeLab asset

Make the bank a declared CascadeLab asset in `CascadeLab/INPUTS/GEN9_ASSET.json`. Its canonical private runtime location is `$CASCADE_HOME/CascadeLab/INPUTS/Cascade_Gen9_Case_Bank_Companion.zip`; update `cascadelab bank` to resolve this location by default. The frozen archive digest fixes its identity. The public repository contains the asset manifest, sampler and provisioning contract. The narratives and ledger arrive through the existing protected store, outside the public Git checkout. The protected store is the durable distribution and ledger-reconciliation service, not a competing mathematical home for the bank.

This resolves the location question without publishing protected records. Moving the ZIP into this public Git repository or its public release assets would contradict the recorded visibility decision. Will need not decide between a usable Lab and protected storage: both serve distinct purposes. A change to public visibility or permission to expose the records would be a separate Owner decision; this proposal does not request it.

### 2. A session receives a usable checkpoint before it is commissioned

Provision the exact archive and a read-only, externally anchored ledger checkpoint as a protected session package. A commission authorizes a uniquely named isolated branch from that checkpoint. The session uses the existing `bank branch` operation and returns its branch snapshot for reconciliation. It does not acquire the canonical writer identity or wait for a live Owner checkout to begin.

Branching is already implemented. The main repair is reliable delivery, authorization and correct commands, not inventing another ledger. Preserve every exposure and collision. Current unresolved history means exploratory assessment, never an unsupported fresh/unseen claim. A missing protected package is an issuance/setup defect to report explicitly.

### 3. Draws are mandatory for substantive Phase A work

Require preregistered assessment of at least one consequential inquiry claim and one consequential organization claim using actual random case-bank selection. Use the existing 4–5 eligible-family, cross-domain practice as the normal sampling plan; explain any smaller available sample. Do not cherry-pick the claims after viewing cases, silently reroll inconvenient draws, or substitute authored examples or generated fixtures.

There is no exemption merely because the Lean is abstract. Test the proposed interpretation, represented distinctions, or reach of use. A record does not validate a theorem, and a theorem does not validate an encoding. Record a genuine unavailable-bank, access, integrity or eligibility blocker, continue other authorized work, and report the assessment requirement as incomplete. An explained zero draw is an honest blocked requirement, not automatic completion. Pure editorial or environment maintenance is outside this substantive research requirement.

### 4. Coverage is a requirement; the mathematical outcome remains open

Before new research Lean, require a plan covering every assigned source group and named junction, with original returns examined rather than replaced by reviews. Each A01 investigation and each A02–A10 return must enter the eventual synthesis through an actual port, bridge, developed comparison or mathematically reasoned rejection. A skipped comparison is not a rejection. A token theorem per row is not required.

Use an independent plan check before building, then record a mid-course reread. The manager checks scope coverage and missing supply, not which theorem should be true. If live managing review is unavailable, the issuance receipt may designate an independent checkpoint reader in advance; it cannot grant that reader authority to reduce the scope. New ideas within the remit may proceed without a new permission request.

## What the repository audit confirms and qualifies

| Diagnostic point | Audit finding and consequence |
| --- | --- |
| A11 was too narrow | The original brief has several substantive junctions and an all-return synthesis remit. The delivered connected Lean covers a much smaller subset. The managing review already preserves its useful results and remaining breadth. The completion judgment must be explicit. |
| Excursions became the center | The Owner's original instruction calls this “just the most obvious instance.” The issued commission calls it a “central test.” The latter was a managing/commission-writing error. Replace that current framing wherever it is repeated while preserving the historical issued brief. |
| The bank is accessible on GitHub | The public tree supplies bank tooling, source metadata and ledger guidance; it does not supply the frozen narratives or an authoritative real ledger. GitHub access by itself is insufficient to draw. |
| A live Owner checkout is necessary | A single canonical writer needs checkout coordination. An isolated research branch does not, once the authorized protected archive and anchored snapshot are supplied. Existing documentation partly hides this route, and one documented `restore --branch` form does not create a writable branch. Use the actual `bank branch` command. |
| N-r2 has no session-ready foundation or directory | Default setup and Lab identity remain original N. The research runner separately selects N-r2; its patched runtime still advertises the original-N foundation artifact. A cold r2 build therefore cannot use that artifact. Add a real r2 artifact and source-aware Lab selection rather than relabeling original-N outputs. Reusable CI caches do exist; it is too strong to say every invocation must rebuild. |
| `--full` was unnecessary | Not established. A11's dependency chain imports `Mathlib.Tactic`. The issued source guide and research CI themselves prescribe `--full`. Replace the blanket instruction with import-aware planning, but do not blame the investigator for following it or promise that native-minimal contains the needed closure. The diagnostic also conflates installed/peak disk figures with network download sizes; the runtime draft preserves the measured distinction. |
| No theory search/read happened | The return supplies no substantial primary-source comparison for the requested junctions. The diagnostic reports the investigator's own process; the repository alone does not prove that no external search occurred. Require actual source accounts and comparisons, not unverifiable process claims. |
| All feedback/temporal work was absent | The return includes a temporal trap and the critic develops robust viability. These do not complete the stored-capacity, uncertainty, feedback and stateful-preparation encounter. Describe the missing scope accurately without erasing the contributions. |
| Draws and tools were clearly mandatory already | Earlier guidance expressly permits abstract investigations without draws and treats much Lab use as advice. Some interpretation claims still called for assessment, but the repair must remove contradictory exceptions prospectively rather than pretend the new rule was already unambiguous. |

Repository evidence: [issued A11](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/11eba4180c9d2d1c4231b75cdbf6bac83b917c4e/COMMISSIONS/B3-A11/README.md), [issued source/setup guide](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/11eba4180c9d2d1c4231b75cdbf6bac83b917c4e/COMMISSIONS/B3-A11/SOURCES.md), [current managing review](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/c9270eb5f3c9a7c6632814ccd73c17913af4bc87/COMMISSIONS/B3-A11/REVIEW.md), [Phase A guidance](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/c9270eb5f3c9a7c6632814ccd73c17913af4bc87/GUIDANCE/PHASE_A.md), [protected ledger arrangement](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/c9270eb5f3c9a7c6632814ccd73c17913af4bc87/ledger/README.md), and the exact code paths identified in the two environment drafts.

The primary investigator remains responsible for following the broad brief, using actual assigned sources and reporting omissions. The manager is responsible for making source access workable, detecting early narrowing, correcting contradictory instructions and judging coverage separately from proof verification. Better provisioning cannot supply that judgment by itself.

## Implementation and approval sequence

1. Review this proposal and the complete held brief. Preserve the supplied diagnostic and the original issuance/return/review as historical evidence.
2. Implement the agreed environment and guidance changes on an identifiable work branch. Make existing contradictory operative text agree; do not leave an old permissive paragraph beside a new mandatory one. Validate bank operations with synthetic fixtures and source/cache/index behavior against their actual identities. No real case draw is needed for this documentation/tooling repair.
3. Produce and verify the N-r2 foundation cache and directory, then have an authorized publisher make the pinned release artifacts available. The artifact byte digests and publication receipt are outputs of this work, not guessed fields in a draft. Test a cold session and a reused session. Retain the explicit original-N profile.
4. Provision a protected archive and anchored ledger checkpoint using existing authorized access. If the intended investigator has no access path, obtain the specific access grant before issuance. Confirm a writable isolated branch without printing protected data or claiming canonical writer authority.
5. Assemble a source-complete continuation handoff with the original A01–A10 returns, restored preparation, reviewed A11, current register and repaired environment instructions. Verify origins and source hashes. Pin a new comparison base and identify the plan reviewer. Do not reuse an old issuance receipt as though it authorized this continuation.
6. **Only after Will approves reissuing A11**, issue the revised commission and its exact receipt. The plan checkpoint must occur before new research Lean. The eventual return answers the acceptance checklist item by item.

Implementation authorization and the A11 reissue are distinct. Approving work on the environment does not release the held mathematical assignment. Passing CI does not adopt research mathematics.

## What actually needs Will's decision

- **The revised commission and its reissue:** expressly held by Will. Approve the proposed remit and checkpoint arrangement before it is issued.
- **Protected access and standing ledger stewardship:** grant any missing access to the chosen session and designate the managing steward who may issue checkpoints, reconcile returns and maintain the canonical pointer. Existing instructions reserve that pointer to the Owner, so standing delegation must be explicit if it has not already been granted. This removes repeated live checkouts; it does not ask Will to choose the bank’s mathematical home again.
- **Release publication through an authorized Owner route:** the current repository assigns tags/releases to the Owner. Preparation and verification can be completed first; the actual publishing action must follow that arrangement or an explicit delegation.

The canonical Lab location, branch-based session workflow, mandatory draw practice, coverage accounting and source-bound reuse records are concrete recommendations made here. They do not need to be sent back as unresolved design questions. Public release of case narratives, changing repository visibility, adopting a new mathematical foundation and automatically commissioning a successor are outside this proposal.


## Review and checks on this proposal

The audit inspected the named repository guidance, actual bank CLI/ledger code, source selection, setup and research-runner paths, N-r2 directory/trace handling, and A11's real inherited import graph. An independent reader reviewed the held brief and practice/companion drafts for breadth, contradictory replacements, accidental issuance and unnecessary approval gates; the substantive corrections were incorporated.

A synthetic-only reproduction confirms that current `restore --branch` remains read-only and the existing `bank branch` route yields a writable branch; validation and status succeed. Its script and recorded output are linked in the bank draft. No real bank archive or narrative was fetched, selected or opened. The frozen archive pin was checked against the manifested Lab declaration, not against unavailable real bytes.

The held brief has 40 distinct acceptance identifiers, including separate rows for all twelve prior investigations. Local review links resolve and the staged proposal passes whitespace/diff checks. The proposal adds only held drafts, the supplied diagnostic and synthetic audit evidence. It changes no operative guidance, source lock, runtime code, release, ledger or issued commission. Proposed command extensions and future acceptance tests have not been run or described as delivered capabilities.
