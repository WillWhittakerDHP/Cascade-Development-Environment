# Book III pre-Phase-A questions and mathematics

Start from either the [46 original research questions](../../COMMISSIONS/B3-A01/preparation/Questions.md) or the mathematics in [BookIII.lean](lean/BookIII.lean), whose imports reach all **55 modules** under [BookIII/](lean/BookIII/). The [live research register](../../RESEARCH/README.md#the-whole-pre-phase-a-preparation) links every original question to its current record. This directory preserves the larger **531-file Lean corpus**, including its historical foundation and replay projects; the source identity and counts are recorded below.

Will's [broad exploration direction](../../RESEARCH/BOOK_III_OWNER_PROPOSALS.md#broad-exploration-is-the-default) makes the whole preparation available for renewed investigation. Read the questions, explanatory discussion, alternative formulations and proofs together. Follow relationships across them and into established mathematics; current commissions need not be confined to the modules or examples previously selected. The [connected research fronts](../../RESEARCH/README.md#connected-book-iii-research-fronts) provide entry points without prescribing a reading sequence or a checklist.

**Historical foundation.** The prepared project uses the November 30 Second Assembly as its local Lake dependency. Current Book III research uses [locked N-r2](../../COMMISSIONS/B3-A01/FOUNDATION_LOCK.md). A preserved Lean result is evidence on its named foundation. Inspect its statement, definitions and dependencies, and establish the relevant transfer before claiming it for N-r2 or a proposed replacement. The historical basis is a qualification on reuse, not a reason to defer studying the material.

## Explore questions and mathematics together

The [complete substantive preparation prose](prose/README.md) is now restored from the exact original archive: the abstract opening, full opportunities-and-obligations account, and theorem commentary. Read it with the Lean. The [provenance receipt](prose/PROVENANCE.json) records original/public hashes and marked public-source omissions; historical statuses remain historical, while current questions live in the research register.

| Work | Source |
|---|---|
| Present, stages and competing accounts of state | [State](lean/BookIII/State/) |
| Histories, cuts, logging and transport | [History](lean/BookIII/History/) |
| Observation, constraints, revision and occurrence-anchored records | [Records](lean/BookIII/Records/) |
| Time, thresholds and comparisons | [Time](lean/BookIII/Time/) |
| Earlier formulations, ports, procedures and worked examples | [All Book III modules](lean/BookIII/) |
| Historical ASI source imports and the local Second Assembly | [ASI sources](lean/historical/) · [Second Assembly](basis/assembly/NATIVE/LEAN/) |
| Dynamics18 replay and the historical consumers | [Replay entry](replay/Dynamics18/bookiii_replay/BookIIIReplay.lean) · [Six consumers](replay/Dynamics18/bookiii_hist/BookIIIHist.lean) |

The original questions range across subject and whole-level meaning (PA-A), organization and joint cases (PA-B), values, time and laws (PA-C), observation and records (PA-D), inquiry acts and revision (PA-E), adequacy and source coverage (PA-F), and role and later subjects (PA-G). Their historical groupings can be changed for a productive investigation. For example, operating-state observations can reveal organization, record revision can change what is warranted about an unchanged physical interval, and temporal models may help articulate state rather than merely follow it. These connections deserve investigation on their own terms; their placement in a later book does not postpone learning from them.

The [original question text](../../COMMISSIONS/B3-A01/preparation/Questions.md) is a fixed source reference. Its live records preserve evidence, remaining questions and subsequent dispositions. Update those records when research changes their standing, retaining valid earlier results at their demonstrated scope. Reading or reopening a question does not itself discharge it or adopt the associated mathematics.

## Build

From the repository root, run the following in a checkout with Lean 4.35.0 and the pinned Mathlib dependencies. Each command starts in its own Lake project. Both manifests pin Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. On a fresh network-enabled checkout, `lake exe cache get` from each project restores its Mathlib cache before the build.

```sh
(cd sources/BookIII-preparation/lean && lake build ASISource BookIII)
(cd sources/BookIII-preparation/replay/Dynamics18 && lake build BookIIIReplay BookIIIHist)
```

The two projects have different modules named `Cascade` and `BookIII`. Build them in the directories shown so that Lake resolves each import against the intended source. The prepared project resolves the Second Assembly by its original relative path. The historical replay uses its own monolith.

## Source identity

Source archive: `Cascade_BookIII_Formalization_and_Research_Register.zip`, SHA-256 `7786b666a504c8c890c806f20a19df3fda4efbfe0b67e2a4e7c3ca516ed7a03d`. This directory carries all 531 Lean files and all nine Lake and toolchain files under the archive's `Formalization/{lean,basis,replay}` paths. The research project has 65 Lean files, the assembly has 236, and the replay project has 230.

525 Lean files and all nine configuration files match the archive byte for byte. In the [entry module](lean/BookIII.lean) and five [Records](lean/BookIII/Records/) modules (`Aggregate`, `Anchored`, `Constraint`, `OrderRecord`, `Regressions`), the public copy omits protected draw commentary. In `OrderRecord`, two finite examples also use neutral identifiers under `FourEvents` and `SequentialTest`. Their types, numerical values, relations and proof steps are preserved under a consistent renaming. The original wording and provenance remain in the source archive.

[Commission source map](../../COMMISSIONS/B3-A01/SOURCES.md) · [Original research questions](../../COMMISSIONS/B3-A01/preparation/Questions.md)
