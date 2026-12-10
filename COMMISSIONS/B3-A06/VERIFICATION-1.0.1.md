# B3-A06 on Cascade 1.0.1 (RR-15)

The README and CRITIC files under `observability/` describe the commission as it was run on the locked N-r2 foundation and keep that wording as history. This note records how the same work stands on the active release.

- **Build:** 1.0.1+lean4.36.0-1657eb89fad5eb75, workspace `rr15-a06-a09`, branch `lab/rr15-a06-a09`. The work was first carried here at commit `669544bb624570f0c8b8667d7528af302e345de5`.
- **Historical source:** `research/b3-a06-observability-claude` at `2e58251b85232b012d83819e1437f978395d8e93`. That branch is retired, and the commit is kept by the tag `archive/research/b3-a06-observability-claude`.
- **Lean:** the 5 modules are byte-identical to the historical source, checked by sha256 against `COMMISSIONS/B3-A06/review/SOURCE_BOUND_VERIFICATION.json` on main.
  - All elaborate with `lean_check` and contain no `sorry`.
  - They use the standard axioms only; `Interface.lean` uses propext alone.
  - The only new warnings are deprecations of `Module.End.mul_apply`.
- **Scripts:** both were re-run on 10 December 2026 with Python 3.13 and numpy, on files whose git blob hashes equal the historical ones.
  - `observability/check.py` (seed 20261202) exits 0 with all 13 checks ok, including:
    - `structural_pbh_generically_insufficient`: 48 of 3072 patterns;
    - `pnas_path_criterion_with_target_selfloop`: 1536 agree, 0 disagree;
    - `consistent_eq_filt_grid`: 200 trials.
  - `observability/critic_pbh_exact.py` exits 0 with 48 discrepant patterns, 144 draws with all eigenvalues rational, and the exact PBH test passing on all 144.
  - Both reproduce the historical figures exactly.
- **Records:** the research cards that cited the historical commit were re-pointed to the commit above (RR-15 returns 004 and 011).
