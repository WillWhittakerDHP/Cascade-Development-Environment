# B3-A13 · Verification

## Identity

| Item | Value |
| --- | --- |
| Comparison base | `99442c8` (`research/book-iii`, "Issue B3-A13 …") |
| Work branch | `research/b3-a13-investigation` |
| Foundation | locked N-r2: archive SHA-256 `4af9ec4a…5ec4`, build key `0100a243…9dea`, Lean 4.35.0 |
| Foundation build | compiled from source in this session (the bundle's N build key differed, so the runner refused it and rebuilt; 438 modules, no errors). Mathlib from the pinned cache. |
| Full report | [VERIFICATION.json](VERIFICATION.json) (runner JSON, unedited) |

## Command and result

From the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base 99442c8 --full \
  --json-out COMMISSIONS/B3-A13/VERIFICATION.json
```

`"ok": true` — fresh elaboration of exactly the listed modules.

| Module | SHA-256 prefix | Persisted declarations | Axioms |
| --- | --- | --- | --- |
| `B3-A13/state/Change.lean` | `6b524043e43b` | 56 | `propext`, `Quot.sound` |
| `B3-A13/state/Views.lean` (imports N-r2 `Cascade.Answer.Field`) | `133cec971b49` | 26 | `propext`, `Classical.choice`, `Quot.sound` |
| `B3-A13/state/Replacement.lean` | `c5c9d73da5b1` | 32 | `propext`, `Quot.sound` |
| `B3-A13/critic/CriticProbe.lean` | `494dc3641ee0` | 60 | `propext`, `Classical.choice`, `Quot.sound` |
| `B3-A12/attachment/Attachment.lean` | `1d49b09c43e2` | 60 | standard three |
| `B3-A12/attachment/Hiding.lean` | `cdba31956cfc` | 14 | standard three |
| `B3-A12/attachment/Modes.lean` | `28badd3fc2c3` | 15 | standard three |

No `sorry` in any persisted declaration. The A12 files are byte-identical to the A12 return (their SHA-256 prefixes match A12's own verification record); they are included because this branch brings them from commit `63fcec7a` onto the Book III line.

## Limits

- Fresh elaboration covers the seven listed modules. N-r2 was compiled in this session; Mathlib came from the pinned cache.
- The critic's probe restates the A13 definitions it needs rather than importing the modules; its theorems concern those restated definitions, whose bodies match.
- Deprecation warnings from this toolchain's Mathlib (e.g. `Set.mem_setOf_eq`) appear in the probe and do not affect statements.
- No case-bank draws were made, by investigator or critic. No historical preparation Lean was replayed.
