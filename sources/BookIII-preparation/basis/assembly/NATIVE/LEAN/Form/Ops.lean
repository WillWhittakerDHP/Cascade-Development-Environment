import Form.Ops.Basic
import Form.Ops.Decompose
import Form.Ops.Checks
import Form.Ops.Frame
import Form.Ops.Revise
import Form.Ops.Attach
import Form.Ops.Individuate
import Form.Ops.AttachSource
import Form.Ops.Alternatives

/-!
# Form.Ops — operations on presentations, with correspondences

Throughout, "old" refers to the presentation an operation is applied to (its referents,
completions and questions) and "new" to the presentation it returns.

Each operation is an actual constructor on presentations.  Its contract is proved about the
completion families, not placed in a record field.  The kinds of change are kept apart, and the
operation names say what they do to what:

| operation | kind | contract |
|---|---|---|
| `expose P w parts opn present` | **decompose a whole into declared parts** (identity of `w` kept; parts are new, distinct referents) | reduct `redC` maps new completions to old ones (`expose_red`); old questions are answered through it unchanged (`expose_ans`); with parts of unsettled existence every old completion is itself a new completion (`expose_cover`), so old answer fields are preserved exactly (`fieldA_expose_eq`).  This is coverage of the old family, not literal surjectivity of `redC` on raw `Comp` values (ownership of inactive numbers is unconstrained) |
| `observePresent`, `observeAbsent`, `establish` | **evidence** | the new family is exactly the old family intersected with the observed proposition (`observePresent_iff`, `observeAbsent_iff`, `establish_iff`); evidence grants no permission |
| `attach P x w c`, `attachS` | **resolve where a whole-level connection lands** (evidence) | exactly an intersection (`attach_iff`); over the parts of a closed whole the alternatives are exact (`attach_split`) |
| `normalize` | **record entailed existence** | no completion changes (`normalize_iff`) |
| `declarePossible`, `openBnd` | **scope revision (widen)** | every old completion remains (`declarePossible_sup`, `openBnd_sup`); determined answers can change (`Form.Demo`) |
| `closeB`, `withdrawPossible` | **scope revision (narrow)** | restrictions (`closeB_sub`, `withdrawPossible_sub`) |

There is no interior-closure operation (`closeI`) in this layer: an exposed whole stays open, and
the closed-whole examples are authored as such.

Equality of answer fields for old questions is derived from these family relations
(`fieldA_*`), never assumed.
-/

/-! ## Where each family lives

| module | operations |
|---|---|
| `Form.Ops.Basic` | declared mentions and answer fields |
| `Form.Ops.Decompose` | exposing the declared parts of a whole |
| `Form.Ops.Checks` | executable premise checks for `expose` (the checked forms of the other operations, `attachC` and `introB`, sit with them) |
| `Form.Ops.Frame` | presentations with the same declared tree: the shared infrastructure of the operations below |
| `Form.Ops.Revise` | evidence, scope and normalization on a fixed declared tree |
| `Form.Ops.Attach` | resolving where a whole-level connection lands |
| `Form.Ops.Individuate` | introducing a fresh top-level referent (`introduce`) |
| `Form.Ops.AttachSource` | source-side attachment |
| `Form.Ops.Alternatives` | exact splitting into alternatives (`alts`), and the budgeted procedures `askAlts` and `askAltsCore` |
-/
