# B3-A13 · Verification on Cascade 1.0.1 (RR-15)

RR-15 is a retrospective recovery, carried out on 10 December 2026. It re-elaborated B3-A13's Lean on the active build so that the historical branch could be retired. That branch was `research/b3-a13-investigation`, at `bbd3e1b0830878eb378da4943269f5b9a61d593d`. It has now been retired, and the commit is kept by the tag `archive/research/b3-a13-investigation`.

| Item | Value |
| --- | --- |
| Workspace | `rr15-a13` (branch `lab/rr15-a13`), commission RR-15, participant `lead` |
| Foundation | Cascade 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`, Lean 4.36.0 |
| Check | fresh `lean_check` elaboration, with the research admission audit (no `sorryAx`) |

| Module | SHA-256 prefix | Same bytes as historical? | Declarations | Axioms (1.0.1) |
| --- | --- | --- | --- | --- |
| `state/Change.lean` | `6b524043e43b` | yes | 56 | `propext`, `Classical.choice`, `Quot.sound` |
| `state/Views.lean` | `133cec971b49` | yes | 26 | `propext`, `Classical.choice`, `Quot.sound` |
| `state/Replacement.lean` | `c5c9d73da5b1` | yes | 32 | `propext`, `Quot.sound` |
| `critic/CriticProbe.lean` | `494dc3641ee0` | yes | 60 | `propext`, `Classical.choice`, `Quot.sound` |
| `state/Bridge.lean` (new, RR-15) | see commit | — | 19 | `propext`, `Classical.choice`, `Quot.sound` |

No porting was needed: every original file elaborates unchanged. There are two differences from the historical record:

- `Change.lean`'s module-level axiom set now includes `Classical.choice`; historically it was `propext` and `Quot.sound` only. The source is unchanged, so the difference comes from the 1.0.1 build's Mathlib, not from the statements.
- `CriticProbe.lean` emits deprecation warnings (`if_true`, `if_false`, `if_pos`, `Set.mem_setOf_eq`). They do not affect any statement, and they were left so that the file stays byte-identical.

Not carried forward:
- `VERIFICATION.json` and `VERIFICATION-logs/`, the historical N-r2 runner output, which this check supersedes.
- The copy of B3-A12's attachment Lean that the branch carried. It is byte-identical to A12's own commit `63fcec7a` and is not A13's work.

No case-bank draws were made for A13's interpretive claims, either historically or in this recovery.

## Later RR-15 Lean on the same modules

These files are on other lab branches. They import the files above, and all were checked on the same build with standard axioms only.

- `state/ReviewProbeRR15.lean` at `lab/critic-rr15-state-change` `c658d5e1` (critic-1): `present_injective_iff`, `present_forgets_past_fixed_law`, `intended_not_injective`, `bool_separates_card`.
- `state/PriorRestrictedSufficiency.lean` at `lab/critic-rr15-state-attribution` `00d26c3f` (critic-2): `present_sufficient_on_iff`.
- `state/Openings.lean` at `lab/formal-rr15-openings` `a4324b86` (formalizer-4), covering three topics:
  - relativized present sufficiency and its linear instance;
  - future-equivalence states for each class of repair and installation operations;
  - non-product views, and the boundaries of separation and gluing.
