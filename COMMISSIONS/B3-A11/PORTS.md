# B3-A11 · Module identities, reuse and ports

All B3-A11 research Lean lives under `COMMISSIONS/B3-A11/synthesis/` with qualified module names `«B3-A11».synthesis.<Name>` and namespaces `B3A11.<Name>`. No returned source was edited. The integrated entry point `«B3-A11».synthesis.Synthesis` imports every module below in one environment.

## Returned modules imported unchanged

| Returned module | Imported as | Used by | Why it imports cleanly |
| --- | --- | --- | --- |
| A10 `histories/Revision.lean` (`166b6d6f…`) | `«B3-A10».histories.Revision` | `Retention`, `Interfaces`, `State`, `Synthesis` | Imports only N-r2 and Mathlib. `Fut`, `runOps`, `le_fut`, `fut_act`, `fut_obs`, `fut_anti`, `fut_equivalence`, `summary_suffices_iff` are used, not re-proved. |
| A10 `histories/Ladder.lean` | `«B3-A10».histories.Ladder` | `Formation` | Its own short imports `Joint` → `Runs` resolve to the A10 directory; no other module in the build uses those short names. `Formation`, `formed`, `Deadlocked`, `formed_at_iff`, `formed_conservative_iff` are used. |
| A08 `organized/Formation.lean` (`5527db8e…`) | `«B3-A08».organized.Formation` | `Formation` | Imports only N-r2 and Mathlib. `Sys`, `formedAt`, `Viab`, `AInv`, `AInvDomain`, `viab_largest` are used. |

## Port (verbatim definitions, recorded origin)

| Origin | Ported declarations | Location | Reason |
| --- | --- | --- | --- |
| A09 `inquiry/critic/CriticProbe.lean` at `8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd` | `runU`, `fut` (identical bodies) | `Retention.lean`, section `A09Port` | The A09 critic imports `LinearRecovery`, `Observers`, `Experiments`, `InformationStates` by short names, and `InformationStates` imports A06 `Filter`. Importing it beside other returns would bring A09's whole local graph under short names. The two definitions needed are eight lines; they are ported verbatim and bridged to A10 by theorem (`a09_fut_eq_iff_a10_fut`). |

## N-r2 declarations used directly

`Cascade.Excursion`: `Steps`, `WSteps`, `WSteps.append`, `WSteps.mono`, `Sealed`, `InStep`, `OutStep`, `Exc`, `Summary`, `Route`, `RouteW`, `steps_iff_summary`, `route_congr_summary`. `Cascade.Observation`: `Resolves`, `Restates`, `resolves_self`, `Resolves.trans`, `restates_iff`, `restates_iff_coarsest`. `Cascade.Answer.Field`: `Field`, `Field.Determined`. `Cascade.Supply`: `Conservative` (through A10's statement).

## Relationship to the earlier sources, classified

| Result | Relationship |
| --- | --- |
| `Passage.wsteps_iff_summary` | **Common generalization** of N-r2 `steps_iff_summary` to weighted relations; the N-r2 statement is **recovered as a specialization** (`steps_iff_summary_via_weighted`) and checked against N-r2's own theorem in the same file. |
| `Passage.exterior_steps_iff`, `exterior_route_congr` | **Direct reuse** of N-r2 proofs at the complementary split (`sealed_dual`). |
| `Passage.plug`, `plug_congr`, `plug_two` | **New construction** in organization form (independent proof); not derived from N-r2's theorem, though it states the same phenomenon for a context-plus-part decomposition. |
| `Interfaces` full-abstraction theorems | **New**; soundness uses `plug`, completeness uses the empty context. The bounded-route summary is the abstract counterpart of N-r2's computational `Combined.summary_exact` (least weights through hidden interiors); no formal bridge to that listed construction is claimed. |
| `Retention.a09_fut_eq_iff_a10_fut` | **Bridge theorem** turning the A09 managing review's analytical correspondence into Lean; A10 imported, A09 ported. |
| `Retention.refines_futMap` | **Re-proof through reuse**: A09's Nerode statement re-derived from A10's `le_fut` with Book I's `Resolves`. |
| `Formation.a10_from_question` | **Generalization**: A10's `formed_conservative_iff` re-derived as the identity-question case of a question-relative coverage theorem, and checked against A10's statement. |
| `Formation.a08_eq_a10_iff` | **Bridge** between A08's and A10's distinct "formed" constructions. |
| `Whole.isolates_iff` | **Reconstruction** of A05's stipulated criterion as a theorem about routes in an organized graph. It is a different model from A05's (no depths, charge or detection), so it is a rival derivation, not a port of A05's Lean. |

## Excluded from the positive build

A01's deliberate negative control `StateObservation_INVERTED.lean` and comparison source `critic/StateObservation_revision1.lean` are untouched and not imported. Historical preparation Lean (Second Assembly) is read as evidence and not imported; no transfer to N-r2 is claimed for it.
