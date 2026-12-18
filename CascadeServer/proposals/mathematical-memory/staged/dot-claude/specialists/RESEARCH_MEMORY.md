# Contributing to the maintained corpus

The corpus is Cascade’s maintained research Lean: one coherent build against the adopted foundation, one home per declaration. A good contribution may consist of a sharper hypothesis, a limit with its witness, a theorem connecting two developments, a precisely stated open question or the removal of a needless distinction. Leave the reader able to tell what is established, what it assumes and what it rests on. The Lean says that. Nothing else has to.

These practices guide whoever actually contributes. They do not prescribe an investigator’s research sequence. [Working in a corpus revision](SUBJECTS.md) says where a revision lives and how settlement works.

## Who may change what?

Everyone may point out a mistake, propose a change or recommend a deletion. Give the declaration, the evidence and the consequence. The permission to **make** the change comes from the role and assignment. A request can narrow a role’s authority. It cannot expand it. Tool availability alone grants nothing.

An ordinary contribution needs no specialist. The contributor, lead or specialist, writes the declarations directly into the commission’s revision of the affected modules, under their own participant id. It is provisional until the lead settles it. Bringing a settled revision to `main` follows the existing merge authority.

| Acting as | Permitted contribution |
| --- | --- |
| Investigator | Write, revise, reorganize or delete declarations within the investigation. Decide questions deliberately in keeping with the evidence. |
| Archivist | When asked, find the home for mathematics, recognize what is already there, add a useful partial formulation, or return a precise obstruction. DIGEST consolidates existing mathematics. In C, ENACT applies exactly the settled portions of a consequential replacement. See [authority by request](../agents/cascade-archivist.md#authority). |
| Critic | Contribute an independent result, limit or counterexample. Record a review against the digests examined. Leave the declarations under review as they stand. |
| Formalizer | Develop declarations at their home in the revision. Keep scratch work in a workspace of your own. |
| Architect | When asked, contribute a theorem connecting developments, or a structural result that shows an obstacle. |
| Lexicographer | Write glosses when asked. Under CONSOLIDATE, carry out an equivalence: one construction, one name, every consumer migrated, the duplicates deleted. |
| Banker or Librarian | Work in the case bank or the Library. A Library bridge is Lean in the Library’s build. |
| Juror, witness or reader of a candidate replacement | Examine and return evidence. Leave the candidate untouched in that capacity. |

The Teacher and Migration assistant retain their separate remits. A release task may authorize specific maintenance under its runbook. No general corpus authority follows from it.

## Give the mathematics a home

**What is already there.** A nearby construction may be a copy, an equivalent under a translation, a specialization, a generalization or genuinely distinct. `search_theorems` (by name, statement, docstring or shape), `inspect_definition`, `inspect_experimental`, `compare_unfolded`, `trace_dependencies` and `find_related_mathlib_results` are there when you want them. A generated view or reading can point to declarations. It is never the thing cited.

**The home is a module.** Each declaration has one home, in a module tree organized by mathematics. A result goes where its construction lives, a limit beside the result whose scope it establishes, a connecting theorem with the treatment of that relationship. Mathematics two developments need is stated once and imported. A module path is a mathematical name, never a commission, recovery or version label. Once the corpus is organized, the corpus check on `main` refuses a registered commission ID in any module path or namespace, so a revision is renamed before or at integration. Inside your own workspace you can name files however helps.

<!-- needs: the commission-label check, in force after CE-38 (DESIGN §6) -->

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
| Interpretation | A short gloss on a primitive symbol or modelling convention (below) |

<!-- needs: Cascade.Wanted with its discovery and resolution, digest-keyed reviews and the generated change view (DESIGN §§4, 9) -->

`Wanted` is the only maintained form of open mathematics. `proof_wanted`, `sorry` and other scaffolding are free in workspaces during development, and nothing maintains or tracks them. The corpus holds neither `sorry` nor an axiom beyond the standard three, and its check refuses them.

**Not yet recordable is a result.** Some findings cannot yet be stated as mathematics. Say so in the return, with the obstruction. A useful partial formulation can go in as declarations while the rest stays in the return. Never force prose into the corpus to have something to place. Informal arguments, motivation, analogies, history and failed approaches stay in returns and workspaces ([where the work lives](../../GUIDANCE/README.md#where-a-phase-a-b-or-c-commissions-work-lives)).

**Glosses.** A docstring says only what the Lean cannot: the reference of a primitive symbol that faces the world, a modelling convention stated once at the primitive it governs, or a one-line reading where a primitive’s name misleads. It never carries an argument, a history, a justification of a definition or a claim beyond the statement. A theorem gets no authored reading: its meaning is its statement, and its reading is generated. Proof comments that help someone follow a difficult proof are ordinary Lean craft.

## Warrant

Warrant is computed from the compiled environment. A declaration is **established** when its proof has no `sorry` and uses only the standard axioms. A `Wanted` is settled only by an exact proof of its statement, or refuted by a proof of its negation. A proof under extra hypotheses is a conditional result and leaves the `Wanted` open. A proved equivalence between two open statements answers neither. A structural partial match is a lead. There are no grades to choose.

A checked proof establishes its formal statement under its hypotheses. A mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution)). A case used to build a witness or an application is never independent evidence for it.

Never claim that an unchecked proof transfers. For experimental work give the pinned source, path, foundation and compiler receipt.

<a name="relations-have-consequences"></a>

## Consequences of changing a definition

Connections between declarations are their actual dependencies, read from the compiled environment. A connection worth asserting is a theorem with distinct content: an equivalence, a useful specialization, a limit. Don't create a declaration merely to record a relationship to existing mathematics. A connection to a source, a case, a review or a Laboratory result is recorded in that store, citing the declaration by name and digest. A consequence obtainable mechanically, by instantiation or a discharged hypothesis, is generated by the views, not maintained.

Changing a statement, a definition or a gloss reaches further than the line edited. The revision computes that reach, shows the uses it breaks and checks the result. Reviews of declarations whose digests moved are shown as outrun, kept and never carried forward. A `Wanted` may become settled or unsettled, and a limit may stop defeating what it defeated. Permission to contribute a result never authorizes indirect rewriting of what it uses.

An equivalence is consolidation owed, never a bridge to keep. Whoever proves it may carry it out, or give it to the Lexicographer, who executes it directly under CONSOLIDATE.

A declaration that contributes nothing can be deleted by an authorized writer: a duplicate, a superseded statement, a distinction nothing separates and nothing uses. Git retains the text. Keep a limit or witness that does mathematical work. Leave a use that loses its ground visibly broken, and say where the missing step lies.

## When two people reach the same declaration

Let one participant apply a particular change. Anyone else can examine the same mathematics. Read what now stands in the revision before changing it. If another contribution already suffices, finish. If it changes the decision, return the difference and its consequence. Never trade rewrites. A disagreement stays visible as a review, or as a limit or counterexample beside the declaration.

Concurrent revisions of the same modules are reconciled when they are integrated, and a conflict that needs judgment goes back to the leads concerned. In A and B, leave downstream repair open when it falls outside the inquiry. A flagged dependency or an unfinished repair creates no automatic assignment.

## A consequential replacement in C

The candidate is a revision of the affected modules, and its comparison with the base is generated. Where a jury is wanted, it works as [collaboration](COLLABORATION.md#jury-service-in-c) describes. A proposed deletion, a juror’s preference and a peer message remove nothing. Once C settles what is to stand, the Archivist applies exactly the settled portions under ENACT, refuses any declaration changed since settlement and returns the conflict for fresh judgment.
