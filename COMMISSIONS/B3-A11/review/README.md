# A11 verification receipt

The [managing review](../REVIEW.md) assesses PR #41 at returned head `d35708a54e2d68453a311f4512c5138531eaf393`, compared with issued base `11eba4180c9d2d1c4231b75cdbf6bac83b917c4e`.

## Completed proof evidence

[GitHub Actions run 47036049576](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/actions/runs/47036049576), job `144012392050`, completed successfully. Its `research-lean-evidence` artifact is `15687363379`; the downloaded ZIP matches the published SHA-256 `2ceea8bc26bfb61e20f6832a9dee0d149a429f46cfd267e44f3b547070fd0cff`.

[SOURCE_BOUND_VERIFICATION.json](SOURCE_BOUND_VERIFICATION.json) is the unchanged `research-check.json` from that artifact. It records:

- The exact submitted head above and PR merge checkout `0eb76c1fefe2ee56d4f2b93b88d4bdff266a586f`.
- All eight changed A11 modules and their five local A08/A10 dependencies freshly elaborated: thirteen distinct modules and forty-four elaborations, including repeated dependency builds.
- Successful persisted-declaration audits: 458 declarations in A11, 981 across the distinct modules, including generated declarations; only `propext`, `Classical.choice` and `Quot.sound` reported.
- Expected compiler-control outcomes: valid lint-warning source accepted; a false proof, ordinary `sorry` and a named declaration with its `sorry` warning suppressed rejected.
- No A11 warnings; recorded pre-existing lint/deprecation warnings in A08 `Formation` and A10 `Revision`.
- Locked N-r2, a fresh foundation build in CI, verified dependency pins, and a successful final source/runtime recheck. This does not claim a fresh proof build of Mathlib.

## Independent source binding

[SOURCE_BINDING.json](SOURCE_BINDING.json) records the managing comparison with a clean checkout at the exact returned head. Every one of the thirteen distinct compiled-source hashes matches, and the compiled set covers every changed Lean file. The report's archive, native manifest, source commit and build key match the N-r2 foundation lock.

A separate local full-selection replay was stopped after this complete passing CI evidence was obtained and bound to the source. It is not presented as a completed local check. The completed evidence is the CI run and its preserved report, supplemented by the independent source comparison.

The checker invocation is defined in the returned `.github/workflows/research-lean.yml`, using the issued base above and `scripts/research-lean.py check`. The [N-r2 setup](../../B3-A01/R2_SETUP.md) documents reproduction. Compiler checking verifies the formal statements; it does not establish the physical adequacy of supplied models, architectural necessity or claims absent from those statements. Explicitly suppressed anonymous examples remain outside the persisted-declaration audit, as the checker states. Managing counterexamples and proposed repairs in the review are analytical unless separately identified as existing Lean.
