# lean_verify: a kernel replay of research Lean, with a receipt (P1, 5 December 2026)

## The gap
`lean_check` elaborates research files freshly and runs the admission audit (no `sorryAx`; axioms listed). Elaboration is the elaborator's word that each declaration passed the kernel. Lean code can bypass that: a declaration added straight to the environment with the kernel check off is accepted by elaboration and invisible to the axiom audit, because it uses no axioms.

**Measured (server, workspace `eng-libp01-101`, build `1.0.1+lean4.36.0`):** a module adds `planted_false : False` with `Environment.addDeclCore … (doCheck := false)`, then proves `False` from it. `lean -o` exits 0. `leanchecker Planted` and `leanchecker-paranoid Planted` both reject it: *declaration type mismatch, 'planted_false' has type True but it is expected to have type False*.

## The tool
`lean_verify(workspace, files, paranoid=false)` runs `lean_check`'s exact path (`research-lean.py compile_target`) with one addition. After each module compiles and passes the audit, while its `.olean` is still staged, its declarations are replayed through Lean's kernel by `leanchecker`, independent of the elaborator. `paranoid=true` adds `leanchecker-paranoid`. A rejection fails the module.

For each entry point whose modules all pass, it writes `RECEIPTS/verify/<path>.json` into the workspace checkout. A receipt records:
- each module's path, module name and sha256;
- its axioms and declaration count;
- each replay checker's verdict and time;
- the foundation build, Lean version and workspace HEAD;
- what the receipt does and doesn't mean.

A failing verify deletes that entry point's older receipt, so any receipt on disk describes the files as verified. Receipts are published with the work (`workspace_publish`), so a reviewer can check the digests against the files.

## Cost
Replay is per research module, not the whole environment: about 7 s each for `leanchecker` and for `leanchecker-paranoid` on LIB-P01's `Refinement` (135 declarations), on top of elaboration.

## What it doesn't do
- **It doesn't replay the foundation or Mathlib.** The build's `lake_check` (step 50, in `identity.json`) and `ops_native_check` (all five bundled kernels on the foundation's export) cover those.
- **It doesn't run the external kernels** (lean4lean, con-leche, con-ron, nanoda) on research modules. Their export includes every dependency, so each would replay all of Mathlib: about 1 GB and up to 12 GB of memory. That's too big for a research job (6G).
- **It decides nothing.** Like `lean_check`, it's evidence for a review, not a conclusion.

## Where the pieces are
- `scripts/research-lean.py`: `replay()`, and `compile_target(…, replay_kernels=())`, which defaults to no replay, so CI is unchanged.
- `CascadeServer/sandbox/elab.py`: `verify [--paranoid] FILE…` and `write_receipts`.
- `CascadeServer/gateway/cascade_gateway/app.py`: `lean_verify` (MCP and REST; permission `lean`).
- Tests: `CascadeServer/tests/lean_verify_test.py`.
