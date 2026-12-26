# Working in the corpus

The corpus is Cascade’s maintained research Lean: one coherent build against the adopted foundation, one home per declaration. A good contribution may be a sharper hypothesis, a limit with its witness, a theorem connecting two developments, a precisely stated open question or the removal of a needless distinction. The Lean says what is established, what it assumes and what it rests on. Nothing else has to.

The unit is the **declaration**, and its home is a **module**. Name a question’s subject by the full Lean name, the module when the home matters, and the revision or digest when the version matters. Readings, development views and lists are generated from the declarations. Cite the declarations they point to.

## Where the work lives

| What you are working on | Where it lives |
| --- | --- |
| The corpus as published | `main`, read at the deployed checkout, which can lag GitHub |
| The commission’s changes to the corpus | The commission’s **revision**: a server workspace holding the corpus at its base, and the edits. Find it with `workspace_list(commission=…)`. |
| Scratch, competing constructions, unfinished proofs, `proof_wanted`, `sorry` | A workspace of your own |
| A change to the adopted foundation | A probe. The corpus stays on the adopted release. |

| You want | Call |
| --- | --- |
| The base, the branch and the files changed | `workspace_status` |
| What became of each declaration, which uses broke, and what the comparison could not settle | `migrate(workspace, action="assess")`, which says what the check before a merge would say |
| To search what the revision has written, unpublished edits included | `search_theorems(population="workspace:<name>")` |
| The reviews at a declaration, and whether they are outrun | `inspect_definition` |
| What coming up to a newer `main` would rewrite, and what conflicts | `workspace_sync(main="plan")`. Nothing changes until someone applies the plan. |

## Contributing

Write directly where the mathematics is, under your participant ID. Put a limit beside the result whose scope it establishes, a missing hypothesis in the theorem that needs it, a corrected statement where the wrong one stood. Check the changed modules and their dependents before you go. Everything in a revision is provisional until the lead settles it. A lead who wants only a reading says so.

Keep to the modules you were asked about. Mathematics that belongs elsewhere can be placed there as a new declaration. Whether anything existing there is rewritten is the lead’s decision. In A and B, leave downstream repair open when it falls outside the inquiry.

| Acting as | Permitted change |
| --- | --- |
| Investigator | Write, revise, reorganize or delete declarations within the investigation. |
| Critic | Contribute an independent result, limit or counterexample. Record a review with `review_declaration`. Leave the declarations under review as they stand. |
| Formalizer | Develop declarations at their home in the revision. |
| Architect | When asked, contribute a theorem connecting developments, or a structural result that shows an obstacle. |
| Lexicographer | Write glosses when asked. Under NAME and CONSOLIDATE, rename, move, merge and delete across every consumer. |
| Archivist | None when finding mathematics and homes. Under ENACT, exactly the settled portions of a C replacement that the lead named. |
| Banker or Librarian | None in the corpus. They work in the case bank and the Library. |
| Juror, witness or reader of a candidate replacement | None in that capacity. |

The Teacher and Migration assistant have separate remits.

**What is already there.** A nearby construction may be a copy, an equivalent under a translation, a specialization, a generalization or genuinely distinct. `search_theorems` (by name, statement, docstring or shape), [`existing`](EXISTING_MATHEMATICS.md), `inspect_definition`, `inspect_experimental`, `compare_unfolded`, `trace_dependencies` and `find_related_mathlib_results` are there when you want them.

**The home.** A result goes where its construction lives, a connecting theorem with the treatment of that relationship. Mathematics two developments need is stated once and imported. A module path is a mathematical name, never a commission or version label. The check on `main` refuses a registered commission ID in a module path or namespace.

**The Lean forms.**

| Object | Lean form |
| --- | --- |
| Definition or construction | `def`, `structure`, `inductive`, `class`, `instance` |
| Established result | `theorem` with no `sorry` |
| Conditional result | `theorem` with the unsettled statement as an explicit hypothesis. Established, and usable wherever the hypothesis is supplied. |
| Open statement: a conjecture, question, existence question, unresolved specification or obligation a development needs | A named constant of type `Cascade.Wanted`, assumed by name and resolved by an ordinary theorem |
| Limit | A theorem whose conclusion denies a weakened statement or separates two properties |
| Witness | The construction a limit uses. An existing construction serves where it can. |
| Model | A construction representing a kind of situation, with modelling premises as hypotheses of what is proved about it. Mathematics only: it names no case and holds no evidence. Applications live in the case bank, which cites declarations by name and digest. |
| Interpretation | A short gloss on a primitive symbol or modelling convention |

`Wanted` is the only maintained form of open mathematics. The corpus holds neither `sorry` nor an axiom beyond the standard three, and its check refuses them.

**Not yet recordable is a result.** Some findings cannot yet be stated as mathematics. Say so in your answer, with the obstruction. A useful partial formulation can go in as declarations. Never put prose in the corpus, or manufacture a declaration, to have something to place. A declaration, a `Wanted`, a comment or a gloss is never a container for how someone thought.

**Glosses.** A docstring says only what the Lean cannot: the reference of a primitive symbol that faces the world, a modelling convention stated once at the primitive it governs, or a one-line reading where a primitive’s name misleads. It never carries an argument, a justification of a definition or a claim beyond the statement. A theorem carries no docstring, and the corpus check refuses one: its meaning is its statement, and its reading is generated. Proof comments that help someone follow a difficult proof are ordinary Lean craft.

## Warrant

Warrant is computed from the compiled environment. A declaration is **established** when its proof has no `sorry` and uses only the standard axioms. A `Wanted` is settled only by an exact proof of its statement, or refuted by a proof of its negation. A proof under extra hypotheses leaves it open. A proved equivalence between two open statements answers neither.

A checked proof establishes its formal statement under its hypotheses. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution)). A case used to build a witness or an application is never independent evidence for it. Never claim that an unchecked proof transfers.

## What a change reaches

Connections between declarations are their actual dependencies. A connection worth asserting is a theorem with distinct content: an equivalence, a useful specialization, a limit. No declaration is created merely to record a relationship to existing mathematics. A connection to a source, a case, a review or a Laboratory result is recorded in that store, citing the declaration by name and digest.

Changing a statement, a definition or a gloss reaches further than the line edited. The revision computes that reach and shows the uses it breaks. Reviews of digests that moved are shown as outrun, kept and never carried forward. A `Wanted` may become settled or unsettled, and a limit may stop defeating what it defeated. Leave a settled declaration as it stands and take a late finding about it to the lead. Permission to contribute a result never authorizes indirect rewriting of what it uses.

An authorized writer can delete a declaration that contributes nothing: a duplicate, a superseded statement, a distinction nothing separates and nothing uses. Keep a limit or witness that does mathematical work. Leave a use that loses its ground visibly broken and say where the missing step lies.

If two contributors reach the same declaration, read what now stands before changing it. If it already suffices, finish. A disagreement stays visible as a review, or as a limit or counterexample beside the declaration. Never trade rewrites.

## Independence

A reader asked to judge a declaration starts from its statement, the definitions it unfolds through and its dependencies. Form the first reading before opening the reviews and contributions around it. Give the Critic the declarations and the intended claim, never the defense. While you judge a declaration, leave it as it stands.

A review records the verdict, the declarations examined with their statement, definition-closure and gloss digests, the reviewer’s independence, and the scope as hypotheses or declaration names. A `narrowed` or `fails` verdict names its ground: the hypothesis, declaration, limit, evidence or intended claim at fault. A fidelity review also records the intended claim. The record holds no commentary. Your reasons go in your answer. An objection that can be stated mathematically belongs in the corpus as a limit or counterexample.

Whoever contributed to a declaration is a witness for it. Taking a new participant ID makes nobody a fresh reader. A sealed examination stays out of the revision altogether.

## Settled scope

The lead alone settles, after judgment: named declarations or modules of the revision that are to stand. Settling resolves no research question. For a consequential replacement in C, the lead asks the Archivist to [ENACT](../agents/cascade-archivist.md#enact) exactly the settled portions, or assigns an equivalence among them to the Lexicographer. A declaration whose digest changed since settlement needs fresh judgment.

A commission lead or the Owner may publish the revision. A specialist may publish only a workspace they created under that commission, to its own `lab/*` branch. The lead publishes the revision, unsettled work included, to a verified remote branch before closing. Commit messages say what changed. Concurrent revisions of the same modules are reconciled when they are integrated, and a conflict that needs judgment goes to the leads. The lead of the commission brings its finished revision to `main` with `scripts/land.py`, once it is settled and its checks pass ([landing](../../GUIDANCE/README.md#landing-a-revision)). What Will decides stays with Will: what the foundation asserts, and adoption.
