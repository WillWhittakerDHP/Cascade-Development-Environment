---
id: G9R-B-04
title: Finite support — when an exclusion by infinitely many premises already follows from finitely many; the Scott comparison
kind: open-question
status: partially-resolved
classification: genuine-obligation
books: [I]
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["work/1March06/lean_candidate/Revision.lean:351-396", "work/1March06/deliverables/BOOK_I_1March06_CANDIDATE.md:33-55", "work/1March07/closeout/RULING_VERIFICATION.md:30-65", "work/1March06/review/stage1/STAGE1_FORMULATION_ANSWERS.md:42-69,182-201", "work/1March06/review/stage2/REVIEW_STAGE2_RF.md:72-84,156-166"]
recovery_records: [B-20, B-01, B-37]
n_evidence: [Cascade.Support.fam, Cascade.Support.Excludes, Cascade.Support.exists_support, Cascade.Support.Infinite.no_support, Cascade.Support.Infinite.none_essential, Cascade.Substitution.Cofinite.jointly_not_replaceable, Cascade.Substitution.replaceable_iff_jointly_of_finite, Cascade.Supply.withdraw_field_sup, Cascade.Supply.famOf_perm]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/FiniteSupport.lean", "RESEARCH/gen9-recovery/lean/Gen9Recovery/FiniteViews.lean"]
depends_on: [G9R-B-01]
importance: high
---
## Historical observation (Gen 9)
Owner directive part 1 asked for "the Scott-style question of finite support", including the adverse case where every finite stage is mixed and only the limit settles, and "the properties a practical record system would need to avoid that failure". Steward's `Revision` chapter: `adverse_limit` on `Option ℕ` (`adverseChain n` = `none` and all `some m`, `m ≥ n`; every stage Mixed for `(· = none)`, the limit entails it). Sufficient conditions for `Entailed (chainLimit F) φ → ∃ n, Entailed (F n) φ`: `finite_stage_of_finite_rivals` (`{s | F 0 s ∧ ¬φ s}` finite), `finite_stage_of_finite`, `finite_stage_of_stabilizes`. Reviewer corrections: stabilization is not a special case of finite rivals; "withdrawal preserved iff redundant" was only "if". Left open: (i) the compact case — "Cantor space, cylinder records and a query on one coordinate have infinitely many rivals, yet settle finitely"; the reviewer expected a theorem "accounts compact, records closed, query clopen"; (ii) a limit that is inconsistent while every stage is inhabited (`Fₙ = {m ≥ n}`); (iii) Scott's entailment relation, continuous lattices and domain completion "not imported"; (iv) never exercised on drawn material.

## Present assessment against Version N (2026-12-01)
N's premise catalogues (`Cascade.Support.fam base prem S`, antitone in `S`) are the right setting: a chain of stages is a catalogue indexed by ℕ, and "the limit settles" is `Excludes … Set.univ`-style exclusion by the whole catalogue. N establishes the finite case (`exists_support`) and the adverse case twice (`Support.Infinite.no_support`; `Substitution.Cofinite.jointly_not_replaceable`, which is Gen 9's `adverse_limit` with `0` in place of `none`). N does not state any positive result for infinite catalogues, and `PRIOR_ART.md` has no Scott entry.
Recovered here over N's definitions (kernel-checked, `Gen9Recovery.EvalB2.finite_support_of_finite_rivals`): if only finitely many background situations answer in `X`, then an exclusion of `X` by *any* catalogue `C` already follows from a finite subset of `C`. This is Gen 9's finite-rivals condition, catalogue-indexed instead of chain-indexed, and it is query-relative exactly as Gen 9 found.
Gen 9 item (ii) is in N's terms the remark of Book I §9.4 "Emptiness": an infinite conflict with every finite subfamily nonempty — the same theorem with `X = Set.univ` shows it cannot happen over a finite background and N's `Infinite` example shows it can otherwise.

## Residual question and next discriminator
(1) Compactness theorem, unproved in Gen 9 and in N. Suggested Lean target over N: for a topological space `M`, `base` compact, every `prem p` closed, and `{m | q m ∈ X}` closed (e.g. `q` continuous into a discrete space, `X` arbitrary): `Excludes base prem q X C → ∃ T : Finset P, ↑T ⊆ C ∧ Excludes base prem q X ↑T`. Proof sketch: the sets `base ∩ {q ∈ X} ∩ ⋂_{p∈T} prem p` are compact, directed downward and have empty intersection; Mathlib's finite-intersection property for compact sets applies. The Cantor/cylinder case is the instance `M = ℕ → Bool`. Finite rivals is the instance with a discrete finite rival set.
(2) Whether (1) is the answer to the Owner's "properties a practical record system would need": my reading is that it gives one sufficient design rule (records are closed conditions on a compact space of situations; questions are clopen), alongside finite rivals and stabilization. Whether those three exhaust the practical cases is open and is an Owner-facing question, not a theorem.
(3) Scott comparison: token-level information systems (consistency predicate + entailment on finite sets) versus N's catalogues. A precise bridge would be: a catalogue is an information system when `Con T := (fam base prem T).Nonempty` and `T ⊢ p := fam base prem T ⊆ {m | prem p m}`; Scott's axioms hold; "every exclusion has finite support" is then algebraicity of the induced closure. Not formalized anywhere.
(4) N's presentations (`Form.Pres`) have unboundedly many undeclared leaves; whether route questions over them have finite support in the above sense is implied by the sandwich theorem for its class but is not stated as such.
