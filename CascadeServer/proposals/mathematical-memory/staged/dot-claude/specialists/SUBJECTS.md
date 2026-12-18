# Working in a corpus revision

“Does Hall’s condition still decide assignment once a law constrains whole matchings?” The mathematics that bears on that question lives in the corpus, as declarations in their modules. Read it there and leave what you find there.

## The unit

The unit of the corpus is the **declaration**, and its home is a **module**. Ask about a declaration, cite a declaration, change a declaration. A question, a piece of evidence, a proposed change and a destination are all named the same way: the full Lean name, the module when the home matters, and the revision or digest when the version matters.

Readings, development views, lists and cards are generated from the declarations. Read them to find your way. Cite the declarations they point to.

## Where the work lives

The published corpus on GitHub `main` is read, not edited. Ordinary retrieval reads it at the deployed checkout, which can lag `main`.

A commission that changes the corpus works in a **revision**: the affected modules as they stood at its base, the edits, who made them, what the lead has settled and notes of unfinished work. It lives in a Lab workspace of that commission, on the server, and outlasts a session. A session’s own checkout does not. Find it with `workspace_list(commission=…)`. The revision’s status shows what changed against the base, who contributed what, which uses broke, which reviews are outrun, which objections stand, what the lead has settled and what was left unfinished. A colleague’s work and a predecessor’s unfinished work are found the same way, so nobody has to hand them to you.

<!-- needs: recording into corpus revisions, with status over modules and declarations (DESIGN §§5, 7 step 1) -->

| What you are working on | Where it lives |
| --- | --- |
| The corpus as published | `main`, read at the deployed checkout |
| The commission’s changes to the corpus | The revision in the commission’s workspace |
| Scratch, competing constructions, unfinished proofs, `proof_wanted`, `sorry` | A workspace of your own. Not maintained or tracked, but recoverable. |
| A change to the adopted foundation | A probe. The corpus stays on the adopted release. |

## Contribute in place

An ordinary contribution needs no specialist. Write it directly where the mathematics is, under your participant id. Put the limit beside the result whose scope it establishes, the missing hypothesis in the theorem that needs it, the shorter proof in place of the longer one, the corrected statement where the wrong one stood. New Lean gets its one home in the module where it belongs. Check the changed modules and their dependents before you go. [Contributing to the corpus](RESEARCH_MEMORY.md) gives the Lean forms and what stays out.

Give your id to each command that records a contribution, and sign an edit made by hand to a Lean file. An unsigned edit shows as changed by nobody. Your return points to it: workspace, revision, module and declarations. The investigator copies nothing.

Keep to the modules you were asked about. A discovery elsewhere goes where it belongs as a declaration, or in your return when it cannot yet be stated. The lead decides whether anything else is rewritten.

An equivalence found in the corpus is consolidated there by the investigator or Lexicographer, directly in the revision: one construction and one name, every use migrated, the duplicates deleted. Everything in a revision is provisional until the lead settles it, so a contribution needs no permission beyond the assignment, and it decides nothing. A lead who wants only a reading says so.

A change to a declaration moves its digests, and reviews of the earlier digests are shown as outrun. That is honest, and it is a reason to leave a settled declaration as it stands: a late finding about one goes to the lead in your return.

If two contributors reach the same declaration, read what now stands before changing it. Leave a disagreement visible as a review or a limit. Never trade rewrites.

## Independence

A reader asked to judge a declaration starts from its statement, the definitions it unfolds through and its dependencies. Form the first reading before opening the reviews and contributions around it. Give the Critic the declarations and the intended claim. Never the defense.

While you judge a declaration, leave it as it stands. Your objection goes in the review and the return, where it stays visible without moving the digests others are reading.

A review records the declarations examined, their statement, definition-closure and gloss digests, and the return that reports it. A fidelity review also records the intended claim it compared against. When any digest changes, the review is shown as outrun. It is kept and never carried forward. An objection stays on view with the declaration until a later review answers it or a change removes the objected statement.

Whoever contributed to a declaration is a witness for it. Taking a new participant id makes nobody a fresh reader. A sealed examination stays out of the revision altogether.

A review is evidence for the lead. A checked proof establishes its formal statement under its hypotheses. A mathematical question is settled mathematically. Evidence for a particular premise comes from the situation. Model adequacy across a class requires independent draws and substantive independent review ([conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution)).

## Settled scope

| Act | Who | Reach |
| --- | --- | --- |
| Contribute | Anyone assigned, under their own id, directly | Provisional, in the revision. |
| Settle | The lead alone, after judgment | Named declarations or modules of the revision. Settling says what is to stand. It resolves no research question. |
| Enact | The Archivist, only for a consequential replacement in C | Exactly the settled portions, on the revision’s base. A declaration changed since it was settled is refused and returns to the lead with the conflict and any dissent. |

Verify actual independence from contributions and exposure. The server enforces publication authority: a commission lead or the Owner may publish under their authority, and a specialist may publish only a workspace they created under that commission to its own `lab/*` branch.

Preserve the complete workspace on a verified remote branch, including unsettled work, before closing. Concurrent revisions of the same modules are reconciled when they are integrated, and a conflict that needs judgment goes back to the leads. Bringing a revision to `main` follows the existing merge authority.
