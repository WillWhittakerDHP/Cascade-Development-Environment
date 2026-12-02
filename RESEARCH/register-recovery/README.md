# Register recovery (CL-05): Lean over Version N

A research tree that recovers mathematics the Research Register migration found open. It imports Version N and never
writes into it. Nothing here is adopted into the canonical books.

| module | result | register record |
|---|---|---|
| `RegisterRecovery.Renaming` | supplier-generic bearer renaming: `fsemA_ren`, `admissibleA_ren`, `answerOfA_ren`, `possibleAnsA_ren`, `semanticAnswerA_ren` | `R-20261202-fr-input-renaming-theorem` (FR:XW-4) |
| `RegisterRecovery.RenamingOrg` | renaming an organization's model renames its atom signature (`Org.atoms_ren`); hence `semanticAnswer_ren` for whole inputs | same |

Build and audit, from the repository root after provisioning:

```sh
. scripts/env.sh && RESEARCH/register-recovery/lean/build.sh --axioms
```

Expected output: `[ok]` for each module and `AUDIT OK` (axioms ⊆ propext, Classical.choice, Quot.sound; no `sorry`).
The renaming covers the declarative semantics. N's executable routes are equal to it on their own classes by N's
theorems, and are not restated here.
