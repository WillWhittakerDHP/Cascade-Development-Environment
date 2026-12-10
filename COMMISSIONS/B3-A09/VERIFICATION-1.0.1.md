# B3-A09 on Cascade 1.0.1 (RR-15)

The files under `inquiry/` (README, SOURCE_JUDGMENTS, VERIFICATION.json, critic/CRITIC.md) describe the commission as it was run on the locked N-r2 foundation and are kept as history. This note records how the same work stands on the active release.

- Build: 1.0.1+lean4.36.0-1657eb89fad5eb75, workspace `rr15-a06-a09`, branch `lab/rr15-a06-a09`, first carried at commit `669544bb624570f0c8b8667d7528af302e345de5`.
- Historical source: `research/b3-a09-work-claude` at `8546faa9be8b9f79b3d6de5fb8cf73017e8df4bd` (branch retired; commit kept by tag `archive/research/b3-a09-work-claude`).
- Lean: all 6 modules (InformationStates, LinearRecovery, Observers, Experiments, Probabilistic, critic/CriticProbe) are byte-identical to the historical source (sha256 against `inquiry/VERIFICATION.json`), elaborate with `lean_check`, no `sorry`, standard axioms only. Imports of `«B3-A06».observability.Filter` resolve unchanged. Only new warnings: deprecations of `Module.End.mul_apply`. Some declaration counts are lower than the historical figures (e.g. Experiments 137 vs 156); the source is identical, so this is how the newer toolchain counts auxiliary declarations.
- Script, re-run 10 December 2026 (Python 3.13, numpy): `inquiry/check.py` exits 0, 12/12 checks passed, matching the historical result.
- Research cards that cited the historical commit were re-pointed to the commit above (RR-15 returns 004 and 011).
