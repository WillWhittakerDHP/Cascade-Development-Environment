# Book III pre-Phase A Lean sources

Start with [BookIII.lean](lean/BookIII.lean). Its imports reach all 55 modules under [BookIII/](lean/BookIII/). The project uses the November 30 Second Assembly as its local Lake dependency. It records the mathematics available during preparation. To use a result in the commissioned Book III work, check its statement and dependencies on the foundation named in the [state commission](../../COMMISSIONS/B3-A01/STATE.md).

| Work | Source |
|---|---|
| Present, stages and competing accounts of state | [State](lean/BookIII/State/) |
| Histories, cuts, logging and transport | [History](lean/BookIII/History/) |
| Observation, constraints, revision and occurrence-anchored records | [Records](lean/BookIII/Records/) |
| Time, thresholds and comparisons | [Time](lean/BookIII/Time/) |
| Earlier formulations, ports, procedures and worked examples | [All Book III modules](lean/BookIII/) |
| Historical ASI source imports and the local Second Assembly | [ASI sources](lean/historical/) · [Second Assembly](basis/assembly/NATIVE/LEAN/) |
| Dynamics18 replay and the historical consumers | [Replay entry](replay/Dynamics18/bookiii_replay/BookIIIReplay.lean) · [Six consumers](replay/Dynamics18/bookiii_hist/BookIIIHist.lean) |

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
