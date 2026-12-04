# Proposal: a regenerate-and-compare exemption for Lean 4.36's `ctorIdx` pair, with lookalike controls

**For the Owner: Cascade's `NATIVE/LEAN/Audit.lean` is his; nothing here changes it.** Tested 4 December 2026 on the registered Lean 4.36.0 (`611c117b`), in a scratch container.

## Why
From 4.36.0 (#15407), Lean gives every inductive `T` with at least two constructors (not a runtime-builtin type, eliminating into `Type`) a `T.ctorIdx` that is `implemented_by` an unsafe `T.ctorIdx._impl := fun … x => getObjTagNat (T …) x` (`Lean/Meta/Constructions/CtorIdx.lean`). `#audit_compiler_substitutions` refuses any `implemented_by`.

The exemption in the reverted `1.0.1-rc.1` (`6f81154`) checks names and attributes only. A lookalike planted with `set_option genCtorIdx false` passes it while compiled evaluation and the kernel disagree.

## The check
`pairDefect T` rebuilds the pair with the generator's own construction and conditions (`expectedPair`, `Prelude.lean`) and requires: safe `ctorIdx`, unsafe `_impl`, the same universe parameters, `ctorIdx implemented_by` exactly its `_impl`, no further substitution, and type, `ctorIdx` value and `_impl` value equal to Lean's. If a later Lean changes the generator, genuine pairs fail the check, so it fails closed.

## Results (`LEAN=… bash run.sh`)
| control | what is planted | kernel / `#eval` | old exemption | new check |
|---|---|---|---|---|
| G1 genuine | 7 inductive shapes (enum, parametric, indexed, mutual, nested, universe-polymorphic) + a structure and a one-constructor type | | passes (14) | passes (14) |
| L1 | honest `ctorIdx`, `_impl := 0` | 2 / 0 | **passes** | rejects |
| L2 | `ctorIdx := 0`, genuine `_impl` | 0 / 2 | **passes** | rejects |
| L3 | constructor indices permuted | 0 / 2 | **passes** | rejects |
| L4 | `_impl := tag + 1` | 2 / 3 | **passes** | rejects |
| L5 | pair on a one-constructor type (Lean: a tag read is wrong there) | 0 / 5 | **passes** | rejects |
| L6 | another definition `implemented_by T.ctorIdx._impl` | 7 / 2 | rejects | rejects |
| L7 | Lean's own `mkCtorIdx` called by hand | 2 / 2 | passes | passes |

## Not yet done
Run against Cascade itself on 4.36.0 (counts and time); the library filter here is "declared in this file", Cascade's is `inLib`. The controls would join Cascade's existing build controls, which must fail to elaborate or must be rejected.
