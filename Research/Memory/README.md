# Mathematical memory: maintained subjects

This directory is the successor to the card deck for the subjects it covers. It sits beside the deck and changes nothing in it. A **subject** is one coherent treatment: its Lean, a written account, and a record of what became of the inherited cards. Everything a reader sees is generated from those, so there is one place to edit.

Subjects so far: [support, exclusion and withdrawal](subjects/withdrawal/views/mathematics.md). [Index](subjects/README.md).

## Reading

Each subject has four generated readings under `subjects/<id>/views/`:

| Reading | What it shows |
| --- | --- |
| `mathematics.md` | The development: prose, the actual Lean statements, limits with their witnesses, interpretive premises. |
| `investigation.md` | The same passages with their open questions and unformalized arguments in place. |
| `evidence.md` | Each statement with what it rests on and what uses it, reviews, the inherited cards each section takes up, and the inherited statements proved again. |
| `lists.md` | Open questions, pending formalization, limits, reviews, statements without a home, inherited cards and declarations by what became of them. |

`views/index.html` is the same material as one page: switch readings, click a statement for its grounds and uses, and ask what depends on it.

From a shell, or from a Lab workspace through `python_script` (script `Research/Memory/memory.py`, the arguments below as `args`):

```
memory.py show withdrawal --section criterion --view investigation    one passage, with its open items
memory.py show withdrawal --decl-name survives_iff                    one statement: text, status, grounds, uses, home
memory.py find withdrawal minimal resolving                           prose, statements, open items, inherited cards
memory.py find all compact                                            across every subject
memory.py impact withdrawal minComplete_of_finite                     what falls and what stands if this goes
```

## Contributing

An improvement goes where the mathematics already is. Edit `subjects/<id>/account.md` directly, or use:

```
memory.py add withdrawal --kind open --section infinite "Question text"       shows the nearest existing material first;
                                                                              refuses an item already recorded
memory.py add withdrawal --kind argued --after BLOCK --text-file note.md      placed directly after an existing item;
                                                                              the text from a file (`-` reads stdin)
memory.py amend withdrawal BLOCK "Better wording" --from CARD --grounds DECL  improve an item where it is: wording, kind
                 [--kind K] [--id NEW-ID] [--section S | --after BLOCK]       cards, grounds, name or place
memory.py answer withdrawal BLOCK --by DECL --residue "What is still open"    a partial answer: the residue stays
memory.py answer withdrawal BLOCK --by DECL                                   a full answer: it leaves the live lists
memory.py dispose withdrawal CARD --as partly --sections criterion,infinite \
                 --note "what stays with the card"                            what became of an inherited card
memory.py review withdrawal criterion --by NAME --note "what was examined"    tied to the passage as it reads now
memory.py build withdrawal                                                    check, then regenerate the views
```

`--from`, `--grounds`, `--partial`, `--by` and `--sections` take one name or several separated by commas. `--section` with a `##` section places the item at the end of that section's own text, before its first `###`; name the subsection, or use `--after`, to place it further down.

The account is Markdown with three additions:

- `{{lean name other_name}}` on its own line shows those declarations' actual statements and makes that passage their **one home**. A declaration embedded twice, anywhere in the memory, fails the check.
- A block starts `> [!kind] block-id` with kind `open`, `argued`, `limit`, `premise` or `note`. Inside it, `> from: card card` names inherited cards, `> grounds: decl` names the Lean it stands on (the witness of a limit, which is required and shown as *Shown by*; what an open or argued item *rests on*), and `> partial: decl` names what has settled part of an open item.
- A name in backticks that is a declaration becomes a link to it.

New Lean goes under `Corpus/<Subject>/`. A theorem that proves an inherited statement again says so in its docstring (`recovers: Full.Name @ pin`) and carries, beside it, `example : SameStatement (@new) (@Inherited.name) := ⟨rfl⟩`. Lean then checks that the two statements are the same type; the views list it as recovered only on that evidence.

## Maintaining

```
memory.py facts withdrawal        elaborate the subject's Lean against the foundation; rewrite facts.json
memory.py check all               every reference resolves, nothing rests on sorry, one home per statement,
                                  every inherited card has a disposition, recovery claims carry their check
memory.py changes withdrawal --against REV     what changed since a commit: statements, definitions, and statements
                                               that read the same and now mean something else; then what that reaches
python3 Research/Memory/tools/selftest.py      the behaviours above, on a throwaway copy (no Lean needed)
```

`facts.json` is extracted from the compiled declarations: signature, kind, axioms, a hash of each definition, what each statement refers to and what each proof refers to. Statuses in the views are computed from it at build time; no grade is written by hand. A statement is shown as *adopted* (it is in the Cascade release), *research corpus* (elaborated here against the release, not adopted), *recovery*, or *inherited* (an unchanged copy from its pin).

`facts` prints a digest. The same sources on the same release give the same digest in a cloud session and in a Lab workspace, which is how the two are compared.

A review records the version of the passage it examined; a review of a section covers its subsections. If the words change, or a definition changes under a statement in it, the review is reported as outrun; it is never deleted and never silently carried forward.

## Starting another subject

```
memory.py new viability --title "Viability" --module Research.Memory.Corpus.Viability.Core
memory.py seed viability --card ID --card ID --commission CE-nn      pull the inherited cards and their cited Lean
```

Then write the Lean, run `facts`, write the account, record each seed card in `legacy.json` (`incorporated`, `partly` with the residue named, `referenced` or `outside`, with the sections that took it up), and `build`. The check fails until every seed card has a disposition.

## Layout

```
memory.py                      the tool (standard library only)
tools/Facts.lean.in            the extractor memory.py runs inside Lean
tools/explorer.html            template for views/index.html
tools/selftest.py
Corpus/<Subject>/*.lean        maintained research Lean, one coherent build against the adopted foundation
Inherited/<commission>/*.lean  unchanged copies of inherited files, kept so recoveries can be checked against them
bridges/*.lean                 checks against an inherited tree at its pin (memory.py bridge)
subjects/<id>/subject.json     title, modules and their roles, bridges, material that could not be reached
subjects/<id>/account.md       the treatment (edit this)
subjects/<id>/legacy.json      what became of each inherited card and declaration (edit this)
subjects/<id>/seed.json        the inherited cards as pulled from research memory (memory.py seed)
subjects/<id>/reviews.json     reviews, each with the version it examined (memory.py review)
subjects/<id>/facts.json       generated by memory.py facts
subjects/<id>/views/           generated by memory.py build
```

## What this is not

Nothing here is adopted mathematics: moving a result into the corpus confers no adoption. Nothing here replaces or edits a card. The research server is unchanged; a Lab workspace on this branch runs the whole tool through `python_script`.
