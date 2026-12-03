# B3-A11 — Sources, mathematical routes and verification

Read the [commission](README.md) for the intellectual remit. This guide makes its sources usable together. The issued source-complete branch is `research/b3-a11-integrative-synthesis`; its exact commit is in the [publication receipt on main](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/main/COMMISSIONS/B3-A11/PUBLICATION.md). The commissioning documents on `main` link the same evidence, but the original return directories are collected on the handoff branch.

## Begin with the full questions

Read [Will's original proposals and latest synthesis instruction](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md), the [current managing handoff](../BOOK_III_PHASE_A_HANDOFF.md), [Phase A advice](../../GUIDANCE/PHASE_A.md), and the [research register's connected questions](../../RESEARCH/README.md). The [46 original preparation questions](../B3-A01/preparation/Questions.md) remain useful. The restored [preparation prose](../../sources/BookIII-preparation/prose/README.md) now supplies the original abstract opening, extensive opportunities and obligations, and theorem commentary, alongside all the preserved Lean. Read the conceptual arguments and source mathematics together.

The current direction authorizes broad exploration and consequential earlier-book reconstruction. Historical scope instructions and statuses in old prose remain evidence of their moment; they do not override this commission. The source guide is a map to investigate, not a completion checklist or a requirement to audit every file before doing mathematics.

## Exact earlier-book comparison

The authoritative [N-r2 foundation receipt](../B3-A01/FOUNDATION_LOCK.md) and [research setup](../B3-A01/R2_SETUP.md) identify:

| Identity | Exact value |
| --- | --- |
| Source/runtime commit | `1487703e509dd1acffe533448e7d486028aa15e1` |
| Source archive SHA-256 | `4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4` |
| Native manifest SHA-256 | `3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8` |
| Native source files | 372 |
| Build key | `0100a243e0214a15e1591280e1b01fbb808584aa33212ffb53b0edb3c2629dea` |
| Lean | 4.35.0 |
| Mathlib commit | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

Use the receipt to resolve and verify the actual source. Read the earlier books' explanatory development as well as declarations. The default environment still selects original N; use the explicit N-r2 setup. Preserve the locked extraction. An isolated candidate replacement may change the mathematics, but must have its own source identity and checks against the consumers claimed to use it.

## All Phase A returns

The handoff preserves these directories at their exact source bytes. [SOURCE_ORIGINS.json](SOURCE_ORIGINS.json) records every file's origin, Git blob and SHA-256. It collects **101 return/support files, including 64 Lean files**, across all ten commission numbers. A01 contains three investigations. Existing current briefs, managing reviews, verification evidence and reconciled records come from main at `41f23c8490ffb8f1843b87d5547e9938f1ce70fb`, plus this commissioning update.

| Investigation | Exact source and directory | Read for |
| --- | --- | --- |
| A01 initial state, PR #12 | [`17674f6e`, `B3-A01/state`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/17674f6ec36a5e15145d09cfbac6229848327cbf/COMMISSIONS/B3-A01/state) | Declared cuts, state readouts, completeness, supervenience, per-channel factorization and the critic's repair of an independence premise. This was missing from the earlier combined handoff. |
| A01 supplied meaning, PR #13 | [`462ad811`, `B3-A01/meaning`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/462ad811ac44bd4ac2b15bdefa13265fc67ffdb7/COMMISSIONS/B3-A01/meaning) | Supplied interpretation and meaningful coordinates. This live head changes only two README lines relative to the older collected snapshot; the mathematics is unchanged. |
| A01 degrees and operations, PR #15 | [`81f52f14`, `B3-A01/degrees`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/81f52f147623b18b10424e075130d5de2b4b7030/COMMISSIONS/B3-A01/degrees) | Degrees of freedom, logical structure and operations. |
| A02, PR #17 | [`599b2a46`, `B3-A02/attribution`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/599b2a463fcc63cbd3cee33917dac87a3d9702f8/COMMISSIONS/B3-A02/attribution) | Attributed possibilities, support and withdrawal beyond the admitted family. |
| A03, PR #20 | [`d2eb2943`, `B3-A03/identity`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/d2eb294317b5df85b6358e3370ce1619e3bfd6cb/COMMISSIONS/B3-A03/identity) | Sourced identification, changing grounds and anchors; read the [review](../B3-A03/REVIEW.md). |
| A04, PR #24 | [`8914598a`, `B3-A04/harel`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/8914598a2a5cd3e448e9df1b2705dffe07111e6a/COMMISSIONS/B3-A04/harel) | Configuration, inquiry and guarded operations; [review](../B3-A04/REVIEW.md). |
| A05, PR #27 | [`3559da1c`, `B3-A05/exterior`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/3559da1cc73d3a95e9812e4c0c7be7614f429560/COMMISSIONS/B3-A05/exterior) | Whole/part recovery, interface compatibility and time; [review](../B3-A05/REVIEW.md), including the independent coverage correction. |
| A06, PR #29 | [`2e58251b`, `B3-A06/observability`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/2e58251b85232b012d83819e1437f978395d8e93/COMMISSIONS/B3-A06/observability) | Functional observation, filtering, linear recovery and interface criteria; [review](../B3-A06/REVIEW.md). |
| A07, PR #33 | [`889866c9`, `B3-A07/attribution`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/889866c907bca42fe451dee24dec5665bdd3e8f1/COMMISSIONS/B3-A07/attribution) | Attributed carriers, identification, presentations, response and revision; [review](../B3-A07/REVIEW.md). |
| A08, PR #32 | [`5527db8e`, `B3-A08/organized`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/5527db8e96987a98d45e7d52a043065be5180bd2/COMMISSIONS/B3-A08/organized) | Sections, grouping, conjunctive splitting, formation, operational state and feedback; [review](../B3-A08/REVIEW.md). |
| A09, PR #37 | [`8546faa9`, `B3-A09/inquiry`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd/COMMISSIONS/B3-A09/inquiry) | Experiments, recovery, observer closure, future information, costs and weighted filters; [review](../B3-A09/REVIEW.md). |
| A10, PR #36 | [`166b6d6f`, `B3-A10/histories`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/tree/166b6d6fe010d55a2608a99d45c5cd3b2bdd877b/COMMISSIONS/B3-A10/histories) | Retention, history joining, transport, clocks and justified withdrawal; [review](../B3-A10/REVIEW.md). |

The A05 managing probe, `COMMISSIONS/B3-A05/exterior/A05Review.lean`, is collected separately from `a55503a78af2507dab09d974972ab513afb0ce70`; its [receipt](../B3-A05/review/A05Review_Verification.json) remains available. Original return PRs remain separate from adoption. Read the returned critics and meaningful failed revisions alongside final claims.

**Classify evidence correctly:** 62 of the Lean files are current positive sources, including the A05 probe. A01's `StateObservation_INVERTED.lean` is a deliberate expected failure; its `critic/StateObservation_revision1.lean` is an earlier comparison source with overlapping declarations. Preserve both, keep them out of an ordinary positive integrated build, and do not silently substitute the earlier revision for the repaired result. Collection verifies source identity; it does not claim a fresh proof replay of every return.

## The recovered preparation

The exact original `Cascade_BookIII_Formalization_and_Research_Register.zip` has SHA-256 `7786b666a504c8c890c806f20a19df3fda4efbfe0b67e2a4e7c3ca516ed7a03d`. Its restored [prose guide and provenance](../../sources/BookIII-preparation/prose/README.md) link `BOOK_III.md`, `OPPORTUNITIES_AND_OBLIGATIONS.md` and `THEOREMS.md`. These extend the earlier opening excerpt and question extraction substantially. Historical statuses remain visible, and protected case-assessment details have marked omissions. The restored register is a historical source; the current living records remain under `RESEARCH/records/`.

The [preserved corpus](../../sources/BookIII-preparation/README.md) contains 531 Lean files and nine Lake/toolchain files: 65 files in the prepared project, 236 in its historical Second Assembly foundation, and 230 in the replay project. The Book III entry reaches 55 modules. Of the 531 Lean files, 525 are byte-identical to the archive; six have documented public-source edits. All nine configuration files are byte-identical. Its historical foundation is the November 30 Second Assembly, not N-r2.

| Preparation route, relative to `sources/BookIII-preparation/` | Questions to bring into the synthesis |
| --- | --- |
| `lean/BookIII/State/Present.lean`, `Stages.lean`, `Accounts.lean` | Equipped/effective organization, aggregate conditions, changing descriptions, recurrence and information lost by stage marginals. |
| `lean/BookIII/History/` and `Draft/History.lean` | Common histories, cuts, joints, moving segments, keyed transport and relative simulation. |
| `lean/BookIII/Records/` | Anchored constraints, shared hidden witnesses, record interpretation, soundness, coverage, forgetting and temporal arrangements. |
| `lean/BookIII/Time/` | Thresholds, rates, durations, averaging and the limits of aggregate temporal information. |
| `replay/Dynamics18/ASIMath/` | Formation, coupled response, inputs, timed histories, replacement, feedback and actual downstream uses of earlier-book mathematics. |
| Restored `prose/THEOREMS.md`, especially its later development | Moving-segment transport, hidden-witness criteria, recutting, typed edits, scope corrections and the consequences for earlier consumers. |

The recovered commentary already connects historical `MixClosed` and `KMixClosed` with Book I middle exchange, and exhibits factorization as a real consumer. Its later transport theorem reaches moving segments under a segment-fitting premise; whether transport forces that premise remains open there. The hidden-witness criterion distinguishes an exposed verdict from an undetermined numerical value or ending present. Recutting preserves selected history content while changing its presentation. These are substantive predecessors and rivals for the new synthesis, with their exact historical hypotheses still to be inspected and transferred.

Study this work on its own terms, then establish the transfers or replacements you need. Successful historical replay is evidence about its historical source. It does not automatically make the result a theorem on N-r2. Equally, lack of a prior N-r2 port is no reason to ignore its ideas. The two historical projects have colliding `Cascade` and `BookIII` module names; build them separately:

```sh
(cd sources/BookIII-preparation/lean && lake build ASISource BookIII)
(cd sources/BookIII-preparation/replay/Dynamics18 && lake build BookIIIReplay BookIIIHist)
```

## Promising connections in the actual mathematics

These anchors locate questions; inspect their full definitions and hypotheses before using them.

| Connection | Existing anchors and a substantive question |
| --- | --- |
| Traversal and state-dependent interfaces | N-r2 `Cascade/Excursion.lean` (`steps_iff_summary`, `route_iff_summary`, `route_congr_summary`), `Combined/Summary.lean` (`summary_exact`, `summary_not_adjacency`), `Cascade/Assembly.lean` (`field_of_amalg`, `amalg_iff_exchange`, `order_exact_iff`, correlation failures); A05, A06 `Interface` and critic, A08 `Grouping`. Which summaries preserve the shared realization needed by a whole-state consumer? |
| Attributed and organized carriers | A07 `Presentations`, `Correspondence` (`transport_iff`, `transport_comp`, `internal_counterpart_iff`) and `Response`; A08 `Sections` (`sigma_equiv_padded`). Which changes preserve meaningful attributions and operations as well as current answers? |
| Formation and continued behavior | A07 `Formed`, `field_formed_eq_iff`; A08 `Formation`; A10 `Ladder` (`formedAdm`, `formedAt_conservative_iff`); preparation `Present` and `CoupledFormation`. What is the common construction, and where are different quantifiers or successor premises essential? |
| Future information and sufficient updates | N-r2 `Observation.resolves_iff_factor`, `Sufficiency.image_update_iff`, `updated_field_recoverable_iff`; A06 conditioned filtering; A09's canonical future-answer map; A10 `Retention`; preparation transport. Can shared Lean support both physical and inquiry operations, including useful mixtures? |
| Relational composition and witness exchange | N-r2 `Relational.RightSat`, `MiddleExchange`, `me_of_rightSat`; A10 `Ladder` (`transport_iff_keySim`, `rightSat_iff_transport`, `middleExchange_of_keySim`); preparation `TransportCriterion` and anchored records. Where does a proposed composition need one shared witness rather than separate witnesses? |
| Grounds, evidence and uncertainty | N-r2 `Support.fam`, `determined_iff_excludes`, `recorded_iff_support`, `Alternatives`; A07/A10 revision, A09 filtering and quantitative bounds, A08 feedback. What must be retained or warranted for the later consumer, and what additional quantitative meaning is supplied? |

The source paths above are relative to the verified N-r2 Lean root or the named return directory. They do not certify the desired bridge. In particular, the A09–A10 future-information correspondence in the current managing account is an analytical comparison to be developed or challenged, not an already collected shared formal library.

## Build the integrated research against its actual sources

Record the issued source-complete commit before editing. Use it as the comparison base, rather than main: historical files collected on the handoff include a deliberate negative control. From the repository root:

```sh
git switch research/b3-a11-integrative-synthesis
CASCADE_RESEARCH_BASE=$(git rev-parse HEAD)
git switch -c research/b3-a11-investigation
python3 -I -B scripts/research-lean.py plan --base "$CASCADE_RESEARCH_BASE"
python3 -I -B scripts/research-lean.py check --base "$CASCADE_RESEARCH_BASE" --full
```

Include that exact base and the actual commands/results in the return. Put new research under `COMMISSIONS/B3-A11/` with coherent, unique module identities. The runner automatically selects N-r2 for ordinary B3-A commission Lean. If placing research under `RESEARCH/`, explicitly pass `--foundation N-r2`. `--full` selects the full pinned Mathlib resources; it does not transfer historical preparation, mean every file was checked, or substitute for an integrated entry point. Use `--file` for additional explicitly reused consumers where appropriate and inspect the plan.

Several original returns use short local imports such as `Attribution`, `CriticProbe`, `Config` and `Revision`. Importing one source under both short and qualified identities can duplicate declarations, and qualifying an outer import does not fix its inner imports. A07 `Response` imports its local critic. A09 directly imports A06 `Filter` as `«B3-A06».observability.Filter`. Create consistent normalized ports or shared modules, retain origins, and actually compile the combined consumers. Preserve the byte-identical source snapshots rather than making unrecorded historical edits.

For a consequential replacement of the earlier foundation, use an isolated project or unambiguous research namespace, preserve its manifest and toolchain identities, and check its claimed downstream consumers against that actual source. The locked N-r2 runner cannot certify a modified foundation merely because its modules retain the same `Cascade` names. Use the existing verification instruments where they apply; supply a reproducible candidate build where they do not. Distinguish a verified cached foundation, freshly elaborated research, historical replay and a newly proved transfer. The commission needs meaningful verification of the mathematics it claims, with its limits stated accurately.
