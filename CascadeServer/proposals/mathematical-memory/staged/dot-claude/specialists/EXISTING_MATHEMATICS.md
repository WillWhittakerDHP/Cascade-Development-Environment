# Does this mathematics already exist?

<!-- needs: the consolidation index built over the one corpus tree (the tools’ `tree_root` setting pointed at the corpus, DESIGN §12), and regenerated and checked with the other generated material instead of committed by hand (DESIGN §6) -->

“Is there already a definition equal to this one, perhaps under another name?” and “Does my new file restate something we have?” have a direct answer. Cascade keeps an index of its Lean, foundation and corpus together, that identifies each definition and statement by what it is, not by what it is called, and groups the ones that are equal, proved equivalent or worth reading together into families. Asking is read-only and takes about a second. Nobody is required to ask.

## Asking

Run the Lab’s `python_script` in any workspace of your commission with `script` `CascadeMemory/consolidation/existing.py`. Every specialist and lead who holds `python_script` can.

| You wonder | `args` |
| --- | --- |
| What is equal or proved equivalent to this declaration, and where does that family stand? | `["name", "Cascade.Observation.Resolves"]`; a last component such as `"Resolves"` works, and `"--callers"` adds the callers by file |
| Does the Lean I am writing restate something that exists? | `["file", "<path of the module you are writing>"]`; only that file and what it imports from the workspace is elaborated |
| What is in this family, on what evidence, and what was decided about it? | `["family", "<id>"]` |
| Which families remain unconsolidated, and why? | `["residuals"]` |
| What does the index cover, and what has consolidation removed so far? | `["coverage"]` |

The [tools’ own page](../../CascadeMemory/consolidation/README.md#ask-what-already-exists-read-only) gives the options, the costs and how the index is refreshed. `lab_status` names the revision and build the server’s copy describes. Where `inspect_definition` or `search_theorems` returns a `consolidation` field, it is the same family information, attached to the declaration you were already reading.

## What an answer warrants

- **The same digest** (`copies`, `already_exists_as`) is structural identity: the same construction or statement once every Cascade constant is identified by its content. Use the existing declaration. A deleted name answers with its survivor.
- **A proved equivalence or an alias** is a compiled theorem relating the members. The family’s `standing` says what was decided about it: merged, or kept apart as a justified difference with the separating reason. Read that reason before proposing to merge or to keep both.
- **A lead** (a loose or reordered match, converse implications, half of an iff, a special case) is something to read. It establishes no relation. `special_case` and `alias_definition` are where an existing more general declaration shows.
- **No match** says only what the index holds. Every answer names the revision, build and date of the index and says in one line when some units were left out. Lean written since then is compared through `file`.

For generalizations and specializations by instantiation use `search_theorems(match="related")` and the Loogle index. For users use `trace_dependencies`. These complement the index.

## Changing mathematics is separate

Planning, running and verifying a migration (`migrate.py plan`, `run`, `verify`, in [the same directory](../../CascadeMemory/consolidation/README.md#changing-mathematics)) edits Lean sources and deletes definitions. It is run by whoever holds authority to change those sources under the commission, in the commission’s revision. The tools confer no authority, and a question never starts a migration. `verify` compares every surviving declaration’s digest before and after, which is the evidence that a migration preserved the mathematics. The index is rebuilt after a change, by the same page’s refresh steps. One call plans all of this for a changed definition, file or module and, under a commission, carries out the merges the engine supports: [the consolidation routine](../../CascadeMemory/consolidation/README.md#the-consolidation-routine).
