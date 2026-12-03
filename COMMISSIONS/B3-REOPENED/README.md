# Book III Phase A — reopened investigations

**Issued under Will's December 2, 2026 authorization.** This implements the revised [managing handoff](../BOOK_III_PHASE_A_HANDOFF.md) and [original proposals and controlling direction](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md). Broad, coherent exploration is the default. Read the [connected findings](FINDINGS.md) and the reviews of [A05](../B3-A05/REVIEW.md) and [A06](../B3-A06/REVIEW.md) before treating their examples or theorems as the boundaries of the questions.

**Subsequent explicit decision:** after the four return discussions, Will commissioned [A11](../B3-A11/README.md) to synthesize all Phase A and the preparation and develop possible earlier-book reconstruction. This follows the new substantive request; it does not make these four subjects permanent tracks. The [new source guide](../B3-A11/SOURCES.md) includes the original A01 state return and restored preparation prose omitted from the first common handoff.

## The four inquiries issued for this reopening

| Commission | Substantive question | Handoff branch |
| --- | --- | --- |
| [A07 — Bearer, attributed meaning and changing presentations](../B3-A07/README.md) | What makes differently structured attributions concern one proposed bearer, and what survives changes of identification, organization, interpretation or support? | `research/b3-a07-attribution-meaning` |
| [A08 — Organized conditions and families of operations](../B3-A08/README.md) | How do meaningful conditions arise, combine and change, and what operations explain the relationships among parts, wholes, context and feedback? | `research/b3-a08-organized-state` |
| [A09 — Observability, estimation and experimental inquiry](../B3-A09/README.md) | What can observation and experiment establish, and how do dynamics, uncertainty, organization and model choice change the answer? | `research/b3-a09-observability-estimation` |
| [A10 — Histories, records and inquiry through change](../B3-A10/README.md) | How can partial histories and revisable records support temporal claims, continuation, correction and answers as of an inquiry stage? | `research/b3-a10-histories-revision` |

Each branch starts with the same source collection and current broad guidance. Each investigator should create a new work branch and return a PR to the corresponding handoff. The [publication receipt on main](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/COMMISSIONS/B3-REOPENED/PUBLICATION.md) pins the issued common commit. Branch separation supports parallel work; it does not prescribe a dependency sequence or four isolated formalisms.

**Direction established through the four return discussions:** these are not permanent tracks. Will asks that our discussion update the [live research register](../../RESEARCH/README.md), keeping questions available without automatically issuing a replacement commission. The managing reviews of [A07](../B3-A07/REVIEW.md), [A08](../B3-A08/REVIEW.md), [A09](../B3-A09/REVIEW.md) and [A10](../B3-A10/REVIEW.md) record substantive findings, corrections and connections. A09's future-answer map now connects exactly to A10's future equivalence at matching data; experimental feasibility, uncertainty and dependence of reports sharpen the shared inquiry. No further commission is issued by these updates; the number and grouping of future inquiries should follow the mathematics and discussion.

These are substantial bodies of inquiry. Learn relevant theories from their prose, mathematical architecture, motivations, applications and disagreements. Follow connected leads, try ambitious alternatives and develop substantial Lean mathematics. There is no quota of papers, examples or lemmas. A sharply scoped conclusion can be valuable within a broad investigation; the brief does not require another preliminary small probe before the larger work begins.

## What has been reopened

Read the [46 preparation questions](../B3-A01/preparation/Questions.md), [conceptual opening](../B3-A01/preparation/Opening.md) and [source map](../../sources/BookIII-preparation/README.md). Earlier questions about organization-dependent types, intended/actual/observable/warranted meanings, state operations, partial histories, clocks, record languages, shared witnesses and revision remain live. The preparation already contains substantial connected mathematics. Its historical Second Assembly basis must be distinguished from current N-r2; its existence must not be forgotten when choosing a new question.

The four inquiries may challenge the foundations and organization of Books I and II, propose new primitives or better reconstructions, and develop replacement Lean mathematics in research modules. The exact adopted source remains available for comparison. Mathematical adoption and a major Phase B assembly are separate decisions.

Role and later-book demands are legitimate connections in every stream. Assigned duty, equipped capacity, enabled response, realized contribution and warranted inference may require different carriers and operations. Study those differences when they illuminate the inquiry; book placement is not a reason to defer learning.

## Source and verification

The foundation is the exact [N-r2 receipt](../B3-A01/FOUNDATION_LOCK.md): source commit `1487703e509dd1acffe533448e7d486028aa15e1`, archive SHA-256 `4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4`, native manifest SHA-256 `3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8`, 372 native files, Lean 4.35.0 and the receipt's Mathlib pin. The default environment selects original N; use [R2_SETUP](../B3-A01/R2_SETUP.md).

The research handoffs include byte-identical source directories from the earlier provisional returns, with their origin and file hashes in [SOURCE_ORIGINS.json](SOURCE_ORIGINS.json). They also contain the manager's A05 review probes. This collection makes earlier work available in one checkout without adopting it or merging the original return PRs. Current root guidance and live records take precedence over old scope language in historical returns. Their old briefs still govern fair evaluation of those returns.

Pin the handoff **before** creating the work branch. From the repository root, substitute the selected branch below:

```sh
git switch research/b3-a08-organized-state
CASCADE_RESEARCH_BASE=$(git rev-parse HEAD)
git switch -c research/b3-a08-investigation
python3 -I -B scripts/research-lean.py plan --base "$CASCADE_RESEARCH_BASE"
python3 -I -B scripts/research-lean.py check --base "$CASCADE_RESEARCH_BASE" --full
```

Keep the pinned base in the return so another session can reproduce the command. Automatic research CI uses the full pinned cache; manual dispatch can still select the minimal closure. `--full` provides the exact pinned Mathlib cache for imports outside the minimal native closure. Use `--file` for an explicitly reused entry point when appropriate. A cached foundation and freshly elaborated research are different evidence; state what was actually checked. Historical preparation has separate projects and requires an explicit transfer before its results can be claimed on N-r2. Do not change the locked extraction.

## Bring the findings together

Share versioned findings while they can change another investigator's questions. Useful junctions include meaning across changing organizations; the difference between admitted condition, enabled operation and realized response; joint compatibility versus separate marginals; and what a summary preserves under observation, continuation and revision. These are discussion points, not mandatory deliverables.

Independent critics should be able to challenge the framing, read sources on their own terms, develop serious alternatives and change the mathematics. A critic is not confined to finding a false lemma in the lead's model. Preserve productive disagreement and explain which premises or evidence decide it.

Return teachable understanding, connected mathematical results, meaningful failures and the questions that have become more interesting. Update the live parent records; a successful fragment does not exhaust its parent inquiry. Record an obligation when an intended dependent claim needs missing supply, and retain other promising connections as opportunities. Protect case-bank material under the existing guidance and use it when substantive applicability warrants it.

The managing discussion will compare the returned accounts at their actual hypotheses and interpretations, reconcile overlapping record edits, and examine consequential earlier-book changes. That synthesis remains open to changing this organization of the work.
