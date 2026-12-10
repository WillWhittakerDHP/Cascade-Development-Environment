# B3-A08 on Cascade 1.0.1 (RR-15)

README.md and REVIEW.md in this directory describe the commission as it was run on the locked N-r2 foundation; their Verification wording is kept as history. This note records how the same Lean stands on the active release.

- Build: 1.0.1+lean4.36.0-1657eb89fad5eb75, workspace `rr15-a08`, branch `lab/rr15-a08`, first carried at commit `65074903006883cc580ad3e9325fe4514288df19`.
- Historical source: `research/b3-a08-work-organized-conditions` at `5527db8e96987a98d45e7d52a043065be5180bd2` (branch retired; commit kept by tag `archive/research/b3-a08-work-organized-conditions`).
- Result: all 7 modules under `organized/` are byte-identical to the historical source and elaborate with `lean_check`, no `sorry`, standard axioms only (propext, Classical.choice, Quot.sound). No changes were needed.
- Declaration counts reported by the 1.0.1 audit differ slightly from the historical figures (e.g. Formation 69 vs 73, Step 88 vs 86); the source is identical, so the difference is in how the newer toolchain generates and counts auxiliary declarations.
- Research cards that cited the historical commit were re-pointed to the commit above (RR-15 returns 001 and 008).
