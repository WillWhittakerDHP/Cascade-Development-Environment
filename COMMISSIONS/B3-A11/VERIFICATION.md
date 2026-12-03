# B3-A11 · Verification

## Identity

| Item | Value |
| --- | --- |
| Issued comparison base | `11eba4180c9d2d1c4231b75cdbf6bac83b917c4e` (`research/b3-a11-integrative-synthesis`) |
| Work branch | `research/b3-a11-investigation` |
| Foundation | locked N-r2: archive SHA-256 `4af9ec4a…5ec4`, 372 native files checked against the manifest, build key `0100a243…9dea`, Lean 4.35.0, runtime `CascadeRuntime-1.1.0-candidate-r2` |
| Foundation build | **freshly compiled and kernel-checked in this session** (first runner invocation: `lake build`, 438 modules, 906 s; Mathlib and dependencies from the pinned cache), then re-verified and reused |
| Full report | [VERIFICATION.json](VERIFICATION.json) (runner JSON, unedited) |

## Command and result

From the repository root:

```sh
python3 -I -B scripts/research-lean.py plan  --base 11eba4180c9d2d1c4231b75cdbf6bac83b917c4e
python3 -I -B scripts/research-lean.py check --base 11eba4180c9d2d1c4231b75cdbf6bac83b917c4e --full \
  --json-out VERIFICATION.json
```

`"ok": true`. Research verification: *fresh elaboration of exactly the listed modules; inherited foundation/dependency builds may be cached*.

| Module (entry points selected automatically: all new B3-A11 Lean) | SHA-256 prefix | Persisted declarations | Axioms |
| --- | --- | --- | --- |
| `synthesis/Passage.lean` | `442f26817234` | 58 | `propext`, `Classical.choice`, `Quot.sound` |
| `synthesis/Retention.lean` | `d94eafb2e599` | 72 | same |
| `synthesis/Interfaces.lean` | `4a1cb16aad33` | 126 | same |
| `synthesis/Formation.lean` | `8d498b7619ac` | 23 | same |
| `synthesis/Whole.lean` | `263a6b7494dc` | 61 | same |
| `synthesis/State.lean` | `435c5ddbe90b` | 14 | same |
| `synthesis/Synthesis.lean` (integrated entry; imports all of the above and the critic) | `e9e130f9e623` | 2 | same |
| `synthesis/critic/Critic.lean` | `b762271d0635` | 102 | same |

Returned dependencies freshly elaborated as imported by these entry points, unchanged: A10 `Revision.lean`, `Ladder.lean`, `Joint.lean`, `Runs.lean`; A08 `Formation.lean`. All pass with the same three axioms. No `sorry`, no `sorryAx` in any persisted declaration. Compiler controls: `ValidLint` passes with its warning; `FalseProof`, `Sorry`, `HiddenSorry` are rejected as expected.

The file SHA-256s in the report equal those of the committed files. The check ran with these files present; the commit `557a6f3` contains the same bytes.

## Integration

`Synthesis.lean` imports every module in one environment, together with the returned A08 and A10 modules and the critic's module, and proves two conjunctive theorems that draw on all of them (`B3A11.synthesis_junction`, `B3A11.criticism_junction`). Elaborating that entry point shows the module identities coexist without duplicated declarations: A10's short-named `Joint`/`Runs` resolve in A10's directory, and the A09 critic's short-named graph is not imported (two definitions ported verbatim; see [PORTS.md](PORTS.md)).

## Limits

- Fresh elaboration covers the listed research modules and their local imports; Mathlib came from the pinned cache.
- The persisted-declaration audit does not cover anonymous `example`s; the two `example`s (one each in `Passage` and `Formation`) only restate N-r2/A10 statements for comparison.
- Historical preparation Lean (Second Assembly) was read, not replayed or transferred.
- During development each module was also elaborated in a local staging loop against the same foundation build; that loop is not evidence beyond the runner result above.
