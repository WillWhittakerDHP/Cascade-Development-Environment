# B3-A12 · Verification

## Identity

| Item | Value |
| --- | --- |
| Issued comparison base | `bc5121de41f6472f84e9c6c4d6fe00c361b4de04` (`research/book-iii`) |
| Work branch | `research/b3-a12-investigation` |
| Foundation | locked N-r2: archive SHA-256 `4af9ec4a…5ec4`, 372 native files, build key `0100a243…9dea`, Lean 4.35.0, runtime `CascadeRuntime-1.1.0-candidate-r2` |
| Foundation build | prepared in this session by the research runner; later runs reused it (N's own proofs not re-checked by the kernel in those runs) |
| Full report | [VERIFICATION.json](VERIFICATION.json) (runner JSON, unedited) |

## Command and result

From the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base bc5121de41f6472f84e9c6c4d6fe00c361b4de04 --full \
  --json-out COMMISSIONS/B3-A12/VERIFICATION.json
```

`"ok": true`. Research verification: *fresh elaboration of exactly the listed modules; inherited foundation/dependency builds may be cached*.

| Module | SHA-256 prefix | Persisted declarations | Axioms |
| --- | --- | --- | --- |
| `attachment/Hiding.lean` | `cdba31956cfc` | 14 | `propext`, `Classical.choice`, `Quot.sound` |
| `attachment/Attachment.lean` | `1d49b09c43e2` | 60 | same |
| `attachment/Modes.lean` (imports `Attachment`) | `28badd3fc2c3` | 15 | same |

No `sorry` and no `sorryAx` in any persisted declaration. Compiler controls ran as the runner reports them.

## Limits

- Fresh elaboration covers the three listed modules; N-r2 and Mathlib came from the prepared and pinned builds.
- `Hiding.lean` reuses N-r2's `fieldEq_iff_amalg` and `rect_iff_product` definitions; `Attachment.lean` reuses `CyclicMarginals.cyclic`. No Book I–II statement was reproved or modified.
- Linter warnings (unused simp arguments, unused `done`) are silenced in `Attachment.lean` by option; they do not affect the statements.
- No case-bank draws were made and no historical preparation Lean was replayed.
