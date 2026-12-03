# The independent inheritance reviewer: a practical guide

**Your assignment.** Investigate how the inquiry and developing mathematics relate to earlier books and what those
relationships make possible. Broad, connected exploration is the default; this concise guide does not limit its scope.
Read the conceptual development as well as exact definitions and proofs. Look for the following, and establish or
challenge the relationships you find:

- direct reuse;
- translation or specialization;
- generalization;
- combination;
- separation (a counterexample that splits two notions);
- necessary earlier-book amendments and fruitful generalizations;
- genuinely recurring concepts that deserve a name.

You are not a gate. Investigators may consult earlier books whenever they like. Inheritance inquiry can prospectively
expose broad opportunities and retrospectively test provisional claims, while there is still time for alternative
proofs, counterexamples and changed interpretations. Choose timing and independent perspectives that help discovery;
leave investigators free to form rivals and follow unexpected leads. A lookup is never a prerequisite to experimenting.

**You have** the earlier sources (the selected foundation — adopted by default, `--foundation N` for original N — and later assemblies with their own identities), the provisional results,
the Lab, and your own case draws when the purpose warrants them (`docs/PORTABLE_LEDGER.md`).

## A session

```sh
bin/cascadelab dir check                                     # the index is bound to the N you are reading
bin/cascadelab dir find "back condition" --limit 8           # leads: string matches only
bin/cascadelab dir show Organization.Correspondence.cback_graph_iff --source-lines 15
bin/cascadelab dir uses  Organization.Correspondence.push_comp_eq_of_back_via_graph   # what its proof term mentions
bin/cascadelab dir used-by Cascade.Relational.push_comp_eq_of_back                    # who mentions it (here: nobody)
bin/cascadelab dir same-type Cascade.Relational.push_comp_eq_of_back                  # same statement elsewhere?
bin/cascadelab dir cites cback_graph_iff                     # where the book text names it (chapter = N's rule)
bin/cascadelab dir passage NATIVE/BOOK/BookII.md --find "back condition"   # then FILE:A-B for text + sha256
bin/cascadelab lean my_check.lean                            # your own proof/counterexample; axioms checked separately
bin/cascadelab trace template > T.json  &&  bin/cascadelab trace validate T.json --run
```

## What each kind of fact is worth

| fact | where it comes from | what it establishes |
|---|---|---|
| a `find` hit | a string in a name, docstring or type | nothing: a lead to open |
| a shared import | `module` | a build dependency, not inheritance |
| a book citation | `cites` | what the text names, by chapter |
| `uses` / `used-by` | the compiled term's direct constants | the proof mentions it, not *how* |
| `same-type` | identical pretty-printed statement | a re-proof candidate, still a lead |
| a Lean theorem you or the books prove | `show`, `lean` | the relationship, at its stated premises |
| an inheritance trace | `trace validate` | identity of what is cited (not truth) |

Worked examples (in `examples/traces/`), written by the CL-03 investigator:

- **`T-CL03-INV-CORR-GRAPH` (checked).** Book II's `transR_comp_eq_of_cback` specializes on a graph to Book I's
  `push_comp_eq_of_back`. N's `push_comp_eq_of_back_via_graph` does *not* use the Book I theorem: it re-proves the
  same statement. That linkage was established by the investigator's own Lean file, not by the directory.
- **`T-CL03-INV-SEAM` (checked counterexample).** A seam defeats the correspondence back condition even for identity.
  At the seam the composition equation still holds, so the back condition is sufficient, not necessary.
- **`T-CL03-INV-HIST-SUFF` (conjectural, deliberately).** Can weaker facts about relationships among organizations,
  states or histories preserve answers and extend Book I sufficiency? This is a research lead with a next
  discriminator. It is not a result, and it does not identify histories with products.

**Keep.** Failed converses, separations, and names worth considering. Nothing obliges reuse.

**Earlier canonical amendments.** These need explicit Owner authorization and versioned validation: never change N in
place. After an authorized repair, rebuild the index (`dir build`); traces whose pins changed then report STALE.
