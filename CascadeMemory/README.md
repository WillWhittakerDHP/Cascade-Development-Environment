# The corpus

Lean is the sole maintained source of Cascade's mathematics. The corpus is the Lean under this directory, one home per declaration in a tree organized by mathematics (`landscape` shows its current shape). It builds on the adopted foundation, which keeps its own standing. Placing a result here confers no adoption.

- **Declarations.** Definitions, theorems, limits with their witnesses, and open statements as constants of type `Cascade.Wanted`. `proof_wanted` and `sorry` stay in workspaces. No declaration refers to a case: applications are bank entries that cite the Lean by name and digest.
- **Glosses.** A docstring fixes the reference of a primitive, a modelling convention or a misleading term. Theorems carry none (`integrity.py`).
- **Generated.** Facts, families, the index, views, leads and comparisons are computed from the Lean after each integration and served by the server. Nobody edits them, and when a build fails the last coherent edition stays up and says so.
- **Kept apart.** Reviews are keyed to declaration digests in the review store. Conclusions about the world are in the case bank.

A file's module is its path (`CascadeMemory.Form.LeafClaim.PortionFormulas`), and its declarations carry their final names (`Cascade.Form.LeafClaim.PortionFormulas.LF`): `CascadeMemory.` becomes `Cascade.` on adoption.

| You want | Where |
| --- | --- |
| To see what mathematics there is, and open one part | `landscape`, `development` |
| To find a statement | `search_theorems` |
| To know whether something already exists under another name | `existing` ([guide](../.claude/specialists/EXISTING_MATHEMATICS.md)) |
| To change the corpus | a revision in a workspace ([guide](../.claude/specialists/CORPUS.md)) |
| To merge, rename or move | `migrate` ([guide](../.claude/specialists/EXISTING_MATHEMATICS.md#changing-mathematics-is-separate)) |
| To know what a change did | `migrate(action="assess")`, and the check before it joins `main` |
