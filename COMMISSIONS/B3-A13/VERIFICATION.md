# B3-A13 · Verification on Cascade 1.0.1 (RR-15)

RR-15 (retrospective recovery, 10 December 2026) re-elaborated B3-A13's Lean on the active build so that the historical branch `research/b3-a13-investigation` (@ `bbd3e1b0830878eb378da4943269f5b9a61d593d`) can be retired.

| Item | Value |
| --- | --- |
| Workspace | `rr15-a13` (branch `lab/rr15-a13`), commission RR-15, participant `lead` |
| Foundation | Cascade 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`, Lean 4.36.0 |
| Check | `lean_check` fresh elaboration with the research admission audit (no `sorryAx`) |

| Module | SHA-256 prefix | Same bytes as historical? | Declarations | Axioms (1.0.1) |
| --- | --- | --- | --- | --- |
| `state/Change.lean` | `6b524043e43b` | yes | 56 | `propext`, `Classical.choice`, `Quot.sound` |
| `state/Views.lean` | `133cec971b49` | yes | 26 | `propext`, `Classical.choice`, `Quot.sound` |
| `state/Replacement.lean` | `c5c9d73da5b1` | yes | 32 | `propext`, `Quot.sound` |
| `critic/CriticProbe.lean` | `494dc3641ee0` | yes | 60 | `propext`, `Classical.choice`, `Quot.sound` |
| `state/Bridge.lean` (new, RR-15) | see commit | — | 19 | `propext`, `Classical.choice`, `Quot.sound` |

No porting was needed: every original file elaborates unchanged. Two differences from the historical record:

- `Change.lean`'s module-level axiom set now includes `Classical.choice` (historically `propext`, `Quot.sound`). The source is unchanged, so the difference comes from the 1.0.1 build's Mathlib, not from the statements.
- `CriticProbe.lean` emits deprecation warnings (`if_true`, `if_false`, `if_pos`, `Set.mem_setOf_eq`). They do not affect statements and were left so the file stays byte-identical.

Not carried forward: `VERIFICATION.json` and `VERIFICATION-logs/` (the historical N-r2 runner output, superseded by this check), and the copy of B3-A12's attachment Lean that the branch carried (byte-identical to A12's own commit `63fcec7a`, not A13's work).

No case-bank draws were made historically or in this recovery for A13's interpretive claims.
