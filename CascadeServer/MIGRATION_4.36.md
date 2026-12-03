# Cascade 1.0.0 on Lean 4.36.0 / Mathlib v4.36.0 — compatibility result

**Result: incompatible as adopted.** Cascade 1.0.0 (N-r2) does not compile unchanged against Lean `v4.36.0` (`611c117b…`) and Mathlib `v4.36.0` (`fc4f59e5…`). Build `1.0.0+lean4.35.0` remains the ordinary build. No `.lean` file was edited, and no compatibility candidate has been prepared: two of the three fixes are proof repairs, which the server commission excludes, so the decision belongs to the Owner.

## How it was tested

A deployment copy of `NATIVE/LEAN` from the exact 1.0.0 archive, with only these changes: `lean-toolchain` set to `leanprover/lean4:v4.36.0`, the lakefile's Mathlib `rev` set to the `v4.36.0` tag commit, and `lake update mathlib` (Lake rewrote `lake-manifest.json`: plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli moved to Mathlib v4.36.0's pins). Then `lake exe cache get` (official cache, 9,117 files) and `lake build` of the default targets. The `.lean` tree digest was checked unchanged before and after.

## Failures (a lower bound: modules importing a failed module were not attempted)

| Module | Error | Nature |
| --- | --- | --- |
| `Cascade/Language/Basic.lean:182` | `failed to compile definition, consider marking it as 'noncomputable' because it depends on 'answer', which is 'noncomputable'` (the definition under `open Classical in` after `Question.field`) | Compiler: 4.36 no longer silently skips code generation here. Marking it `noncomputable` leaves its mathematical meaning unchanged, but code that evaluates it (native checks, the `cascade` executable) could be affected. Needs checking. |
| `Cascade/Family.lean:47` | `Invalid projection … hm has type ?m.10.1 x✝` in `Field.mono (fun _ hm => hm.1) q` (proof of `restrict_field_sub`) | Elaboration-order change. A proof-term repair (e.g. a binder type ascription) would leave the theorem statement unchanged. |
| `Combined/Public.lean:1968` | `unsolved goals` | A tactic proof no longer closes under the newer Lean/Mathlib. Needs a proof repair; the statement is untouched. |

Warnings also appear on 4.36 that do not block the build: Mathlib's module-system advisories, `dif_pos` deprecation, and the unused-`<;>` linter.

## What a compatibility candidate would be

The candidate would be named `1.0.1-rc.1`, a patch release if every change is a compatible correction, or recorded as a separate build adaptation if the Owner prefers. It would sit on a branch of the `Cascade` repository, with exactly the minimal changes above, a fresh build of every module, the native checks and controls, an axiom comparison against 1.0.0, and a statement-by-statement diff showing no definition or theorem statement changed. It is not adopted until the Owner registers the release and moves `active_release`.
