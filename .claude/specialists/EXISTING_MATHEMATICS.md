# Does this mathematics already exist?

“Is there already a definition equal to this one, perhaps under another name?” and “Does my new file restate something we have?” have a direct answer. Cascade keeps an index of its Lean, foundation and corpus together, that identifies each definition and statement by what it is, not by what it is called, and groups the ones that are equal, proved equivalent or worth reading together into families. Asking is read-only and takes about a second. Nobody is required to ask.

## Asking

Call the server tool `existing` with one of the arguments below. It is read-only and needs no workspace, except with `files`, which elaborates what you are writing in the workspace you name.

| You wonder | `existing(…)` |
| --- | --- |
| What is equal or proved equivalent to this declaration, and where does that family stand? | `name="Cascade.Observation.Resolves"`; a last component such as `"Resolves"` works, and `callers=true` adds the callers by file |
| Does the Lean I am writing restate something that exists? | `workspace="<name>", files=["<path of the module you are writing>"]`; only that file and what it imports from the workspace is elaborated |
| What is in this family, and what relates its members? | `family="<id>"` |
| Which families remain unconsolidated? | `residuals=true` |
| What does the index cover? | `coverage=true` |

## Which mathematics an answer describes

Answers describe one population: the adopted foundation build and the corpus at its current revision on `main`. Each declaration appears once, at its home. Every answer names the revision, the build and the time it was generated, and says `current: true` when the corpus revision, adopted build and the deployed generators and configuration all match the inputs that produced the answer. Otherwise it says why it isn't current. The server refreshes the index whenever its inputs, generators or configuration change, so there is nothing to rebuild or check before asking. Every answer also states what the index couldn't cover: units that didn't compile, and anything left out, counted.

Mathematics under active investigation is reached on purpose. `files` compares a module you are writing, and `search_theorems(population="workspace:<name>")` searches your commission’s Lean. Hits are labelled by population. Naming a workspace gives no access to it: it is read only if you could already read it, and the answer says so when you can't. `inspect_experimental` compiles a file your commission has published from a workspace and gives a declaration’s type and axioms. Where `inspect_definition` or `search_theorems` returns a `consolidation` field, it is the same family information, attached to the declaration you were already reading.

## What an answer warrants

- **The same digest** (`copies`, `already_exists_as`) is structural identity: the same construction or statement once every Cascade constant is identified by its content. Check the intended use.
- **A proved equivalence or an alias** is a compiled theorem relating the members. The family’s `standing` says whether it was merged, waits on a foundation edition or is not consolidated.
- **A lead** (a loose or reordered match, converse implications, half of an iff, a special case) is something to read. It establishes no relation. `special_case` and `alias_definition` are where an existing more general declaration shows.
- **No match** says only what the index holds. Every answer names the revision, build and date of the index and says in one line when some units were left out. Lean written since then is compared through `files`.

For generalizations and specializations by instantiation use `search_theorems(match="related")` and `match="pattern"`. For users use `trace_dependencies`. These complement the index.

## Changing mathematics is separate

`migrate` works in a workspace and carries every user along. A call plans and changes nothing. `apply=true` does it, for whoever may publish that workspace.

| You want | `migrate(workspace, action=…)` |
| --- | --- |
| To merge an equivalent family into one construction | `"consolidate"` |
| To rename declarations and namespaces | `"rename"`, a whole batch of old and new names together |
| To move modules | `"move"` |
| To get ready for the first rename or move in a workspace | `"prepare"`, which takes most of an hour |
| To see what the changes do to the existing mathematics | `"assess"` |

To move one declaration into another existing module, move it by hand and build. `"assess"` recognizes a move that keeps the statement and content. When it says a correspondence is ambiguous, name it in the message of a commit of the change, as `Moved: OLD=NEW`, or `Removed: NAME` for a cited declaration removed on purpose.

Verification accounts for every declaration that disappeared, checks the survivors and compares each rename with the intended mapping. It lists as residue each retired name still present in text outside the build. A retired name can denote a specific instance, as `A_noPersp` denotes `A False`. A significant difference in proof dependencies can point to an independent argument worth keeping. The server refreshes the index on integration.

### What a migration reports

The run `migrate` prints identifies families, scope, equivalence evidence, translations, survivors, deletions, callers, residue, builds and unresolved checks. Your answer adds only what it cannot supply, such as the declaration that separates two constructions you kept, or what blocks an unfinished migration.

Count actual deletions. Four copies made one is three deletions. Four copies linked by a proof leave the consolidation unfinished.
