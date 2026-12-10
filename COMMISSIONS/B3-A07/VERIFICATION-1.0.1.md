# B3-A07 on Cascade 1.0.1 (RR-15)

README.md and REVIEW.md in this directory describe the commission as it was run on the locked N-r2 foundation and keep that wording as history. This note records how the same Lean stands on the active release.

- **Build:** 1.0.1+lean4.36.0-1657eb89fad5eb75, workspace `rr15-a07`, branch `lab/rr15-a07`. The Lean was first carried here at commit `15058c290f0bb94524939b78cb622dda0d61288c`.
- **Historical source:** `research/b3-a07-attribution-meaning-work` at `889866c907bca42fe451dee24dec5665bdd3e8f1`. That branch is retired, and the commit is kept by the tag `archive/research/b3-a07-attribution-meaning-work`.
- **Result:** all 12 modules under `attribution/` elaborate with `lean_check`, with no `sorry`, and use the standard axioms only (propext, Classical.choice, Quot.sound).
- **Changes:** one proof line. In `attribution/Change.lean:170`, inside `CascadeResearch.A07.field_formed_eq_iff`, the call `Field.mono (fun _ hc => hc.1) q` now names its set argument explicitly, as `Field.mono (Γ := {c | c ∈ Adm ∧ HasSucc Resp u c}) (fun _ hc => hc.1) q`. Lean 4.36 elaborates the arguments in a different order and could not infer that set. The theorem statement is unchanged. Every other Lean file is byte-identical to the historical commit.
- **Records:** the research cards that cited the historical commit were re-pointed to the commit above (RR-15 returns 002 and 007).
