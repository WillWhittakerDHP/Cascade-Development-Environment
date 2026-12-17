# Does this mathematics already exist?

<!-- needs: the consolidation index built over the one current population (DESIGN §4) and refreshed by the server with currency stamps (DESIGN §6); `existing` and the migration tool as first-class Lab tools (DESIGN §12) -->

“Is there already a definition equal to this one, perhaps under another name?” and “Does my new file restate something we have?” have a direct answer. Cascade keeps an index of its Lean, foundation and corpus together, that identifies each definition and statement by what it is, not by what it is called, and groups the ones that are equal, proved equivalent or worth reading together into families. Asking is read-only and takes about a second. Nobody is required to ask.

## Asking

Call the Lab tool `existing` with the words below. It is read-only and needs no workspace, except with `file`, which elaborates a module in the workspace you name. The same reader runs through `python_script` with `script` `CascadeMemory/consolidation/existing.py`, and gives the same answers.

| You wonder | `args` |
| --- | --- |
| What is equal or proved equivalent to this declaration, and where does that family stand? | `["name", "Cascade.Observation.Resolves"]`; a last component such as `"Resolves"` works, and `"--callers"` adds the callers by file |
| Does the Lean I am writing restate something that exists? | `["file", "<path of the module you are writing>"]`; only that file and what it imports from the workspace is elaborated |
| What is in this family, on what evidence, and what was decided about it? | `["family", "<id>"]` |
| Which families remain unconsolidated, and why? | `["residuals"]` |
| What does the index cover, and what has consolidation removed so far? | `["coverage"]` |

The [tools’ own page](../../CascadeMemory/consolidation/README.md#ask-what-already-exists-read-only) gives the options and the costs.

## Which mathematics an answer describes

Answers describe one population: the adopted foundation build and the corpus at its current revision on `main`. Each declaration appears once, at its home. Every answer names the revision, the build and the time it was generated, and says `current: true` when that revision is the corpus head and that build is the adopted one. Otherwise it says why it isn't current. The server refreshes the index whenever the corpus or the foundation changes, so there is nothing to rebuild or check before asking. Every answer also states what the index couldn't cover: units that didn't compile, and anything left out, counted.

Mathematics under active investigation is reached on purpose. `file` compares a module you are writing, and a population naming a workspace or revision compares that Lean. Hits are labelled by population. Naming a workspace gives no access to it: it is read only if you could already read it, and the answer says so when you can't. Lean at earlier commission commits belongs to historical search and never appears here. Where `inspect_definition` or `search_theorems` returns a `consolidation` field, it is the same family information, attached to the declaration you were already reading.

## What an answer warrants

- **The same digest** (`copies`, `already_exists_as`) is structural identity: the same construction or statement once every Cascade constant is identified by its content. Use the existing declaration. A deleted name answers with its survivor.
- **A proved equivalence or an alias** is a compiled theorem relating the members. The family’s `standing` says what was decided about it: merged, or kept apart as a justified difference with the separating reason. Read that reason before proposing to merge or to keep both.
- **A lead** (a loose or reordered match, converse implications, half of an iff, a special case) is something to read. It establishes no relation. `special_case` and `alias_definition` are where an existing more general declaration shows.
- **No match** says only what the index holds. Every answer names the revision, build and date of the index and says in one line when some units were left out. Lean written since then is compared through `file`.

For generalizations and specializations by instantiation use `search_theorems(match="related")` and `match="pattern"`. For users use `trace_dependencies`. These complement the index.

## Changing mathematics is separate

Planning, running and verifying a migration, and renaming or moving declarations, namespaces and modules, all edit Lean sources. These are the migration tool's `plan`, `run`, `rename`, `move` and `verify`, the Lab form of `migrate.py` in [the same directory](../../CascadeMemory/consolidation/README.md#changing-mathematics). It is run by whoever holds authority to change those sources under the commission, in the commission’s revision. The tools confer no authority, and a question never starts a migration. For a merge, `verify` compares every surviving declaration’s digest before and after. For a rename or move, it checks every declaration against the intended renaming: the same declarations, and each statement and definition the same once the renaming is applied. That is the evidence that the mathematics was preserved. When the change reaches `main`, the server refreshes the index.
