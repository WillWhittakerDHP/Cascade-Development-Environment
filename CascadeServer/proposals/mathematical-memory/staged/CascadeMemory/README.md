# Mathematical memory: maintained subjects

## Destination (proposed)

This section summarizes the proposed destination in [DESIGN](../CascadeServer/proposals/mathematical-memory/DESIGN.md) (§§3, 6, 9, 12). It is not yet implemented and changes nothing below. The rest of this manual documents the current tool as it runs today.

**What changes.** Lean becomes the sole maintained source of mathematical content. Subjects’ `account.md`, `legacy.json` and `seed.json` cease to be maintained sources. The account’s mathematical content goes into declarations, and the rest goes to the frozen history. Nothing migrates into Lean comments. The inputs and generated facts are as follows.

- **Corpus Lean**, one home per declaration in a module tree organized by mathematics. Open statements are constants of type `Cascade.Wanted`, the only maintained form of open mathematics (`proof_wanted` and `sorry` stay in workspaces, untracked); limits are theorems with their witnesses; models state their premises. Applications are bank entries citing the Lean by name and digest. No declaration refers to a case.
- **Glosses**, short docstrings only for misleading primitive terminology, the reference of primitive symbols and modelling conventions. Theorems carry no authored readings; theirs are generated.
- **Generated facts**, extracted deterministically: declarations, statements, digests, dependencies and roles. Object, established, assumes, role and standing are computed from them and from the evidence stores. No status is written by hand.

Every reading is generated from those, with the last coherent edition kept when a build or generator fails. Reviews key to declaration digests (statement, definition closure, glosses of the primitives mentioned) in the review store, not to passage versions. Stage 4 merges `Corpus/` and CE-36’s `Successor/` into one corpus tree, with module paths renamed to mathematical names.

**What happens to the commands.**

| Disposition | Commands and files | In the destination |
| --- | --- | --- |
| Retained | `facts`, `check`, `verify`, `changes`, `bridge`, `selftest.py` | `facts` adds gloss digests and `Wanted` constants. `check` must refuse `sorry`, non-standard axioms and a declaration with two homes, and adds the comparison of regenerated reference views. `bridge` serves the conversion while inherited trees are checked. |
| Adapted | `impact`, `show`, `find`, `build`, `examine`, `review`, `revision …` | They work on declarations and modules instead of subjects and passages. `impact` and `changes` feed the generated change view. `build` generates views from Lean and facts alone. `examine` and `review` key to digests. A revision holds modules, and the lead settles declarations or modules. |
| Retired | `add`, `amend`, `answer`, `dispose`, `seed`, `new`; the `{{lean}}` and `{{use}}` embeds and `> [!kind]` items; `recovers:` docstrings; `subjects/cards.md`, `cards.json` and the `maintained` field | Open items become `Wanted` where they are worth maintaining; each part of an argument or note receives a disposition under DESIGN §12, including useful intermediate results, constructions, counterexamples and objections. The original text stays in frozen history; a home is a module. Card dispositions and recovery evidence move to conversion records in recovery and audit storage. |

CE-36’s `finder.py`, `migrate.py`, `tree.py` and `account.py` are retained for consolidation (§12), with `index.py` and `existing.py`: the generated index of every declaration’s digest and family, and the read-only script that answers what already exists from it. The index is generated material (§6). The tools take the tree they read as a setting, so they follow the corpus when it becomes one tree.

<!-- needs: Cascade.Wanted, the facts extension, digest-keyed reviews, generated views with last coherent edition, and recording into corpus revisions (DESIGN §§4, 6, 7 step 1, 9) -->

## Current tool

This directory is the successor to the card deck for the subjects it covers. It sits beside the deck and changes nothing in it. A **subject** is one coherent treatment: its Lean, a written account, and a record of what became of the inherited cards. Everything a reader sees is generated from those, so there is one place to edit.

Subjects so far: [support, exclusion and withdrawal](subjects/withdrawal/views/mathematics.md) and [lifts of a relation to selections, and matching](subjects/matching/views/mathematics.md). [Index](subjects/README.md). The tree was at `Research/Memory/` until CE-30; it moved because `Research/` and `RESEARCH/` are one directory on a Mac.

**Coming from a card?** [subjects/cards.md](subjects/cards.md) lists every inherited card a subject has taken up: which subject, which passages, and what stays with the card. `memory.py find all CARD-ID` gives the same answer, and [subjects/cards.json](subjects/cards.json) holds it for programs: the research server reads that file at the deployed commit and adds a `maintained` field to what `research_get` and `research_on` return for a listed card. A card that is not listed has not been taken up and remains the record.

## Reading

Each subject has four generated readings under `subjects/<id>/views/`:

| Reading | What it shows |
| --- | --- |
| `mathematics.md` | The development: prose, the actual Lean statements, limits with their witnesses, interpretive premises. |
| `investigation.md` | The same passages with their open questions and unformalized arguments in place. |
| `evidence.md` | Each statement with what it rests on and what uses it, reviews, the inherited cards each section takes up, and the inherited statements proved again. |
| `lists.md` | Open questions, pending formalization, limits, reviews, statements without a home, inherited cards and declarations by what became of them. |

`views/index.html` is the same material as one page: switch readings, click a statement for its grounds and uses, and ask what depends on it. `subjects/index.html` holds every subject on one page, follows a statement from the subject that states it to the subjects that show it, and looks up a card.

Run `CascadeMemory/memory.py` in the [persistent workspace](../GUIDANCE/ENVIRONMENT.md) through `python_script`, passing the arguments after `memory.py` as `args`. Reading a checkout and checking references also work in a shell.

```
memory.py show withdrawal --section criterion --view investigation    one passage, with its open items
memory.py show withdrawal --decl-name survives_iff                    one statement: text, status, grounds, uses, home
memory.py find withdrawal minimal resolving                           prose, statements, open items, inherited cards
memory.py find all compact                                            across every subject
memory.py impact withdrawal minComplete_of_finite                     what falls and what stands if this goes,
                                                                      in this subject and in every other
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
memory.py examine withdrawal criterion                                        the passage at its version, with its statements,
                                                                              grounds, uses, inherited cards and reviews
memory.py review withdrawal criterion --by NAME --note "what was examined"    tied to the passage as it reads now
                 [--at VERSION] [--verdict accept|object|…] [--return ID]     refused if the passage is not at VERSION
memory.py build withdrawal                                                    check, then regenerate the views
```

`--from`, `--grounds`, `--partial`, `--by` and `--sections` take one name or several separated by commas. `--section` with a `##` section places the item at the end of that section's own text, before its first `###`; name the subsection, or use `--after`, to place it further down.

The account is Markdown with three additions:

- `{{lean name other_name}}` on its own line shows those declarations' actual statements and makes that passage their **one home**. A declaration embedded twice, anywhere in the memory, fails the check.
- `{{use name}}` on its own line shows a statement whose home is elsewhere, usually in another subject. The view prints the statement, says which subject maintains it and links to its home. It must have a home somewhere. Grounds and backticked names may also name another subject's statements.
- A block starts `> [!kind] block-id` with kind `open`, `argued`, `limit`, `premise` or `note`. Inside it, `> from: card card` names inherited cards, `> grounds: decl` names the Lean it stands on (the witness of a limit, which is required and shown as *Shown by*; what an open or argued item *rests on*), and `> partial: decl` names what has settled part of an open item.
- A name in backticks that is a declaration becomes a link to it.

When two subjects need the same mathematics, it is stated in one of them and used from the other: the Lean of the second imports the Lean of the first, and its account shows the statement with `{{use …}}`. A change to that statement then marks the reviews of both subjects' passages as outrun, `impact` lists the passages of both, and `verify` re-elaborates both. If the statement the second subject needs does not exist yet in the form it needs, add it to the first subject's Lean and give it a home there.

New Lean goes under `Corpus/<Subject>/`. A theorem that proves an inherited statement again says so in its docstring (`recovers: Full.Name @ pin`) and carries, beside it, `example : SameStatement (@new) (@Inherited.name) := trivial`. Lean then checks that the two statements are the same type; the views list it as recovered only on that evidence.

## Revising a subject with others

Work that is not yet settled is kept in a **revision**: the ordinary files of the subject, edited in place, beside a directory `revisions/<name>/` that holds the base the work started from, why it was opened, who did what, what the lead has settled and notes of unfinished work. Nothing in it depends on Git or on anyone's transcript. In a Lab workspace every command below except close runs through `python_script`; `workspace_publish` puts the tree, revision included, on the branch `lab/<workspace>`, and that is where a successor finds it. One revision is open in a tree at a time.

**If you are taking over, run this first.** It says whether a revision is open, what it was asked, what has changed, what is settled, what is contested and what the last lead left unfinished:

```
memory.py revision status                     the whole picture
memory.py revision status --commitments       only the question: would the replacement still answer what we answered before?
memory.py revision status --json              the same, for a program
```

`--commitments` goes through everything the base committed to: each statement with a home, limit with its witness, open question, argued item, interpretive premise, note, inherited statement proved again, inherited card's disposition, and statement another subject shows. Each is **kept**, **reworded** (what it says itself changed), **moved** (it sits in another passage), **meaning changed** (it reads the same; a definition under it, its witness, or the passage that carries a card changed) or **gone**; then what is **new**. A statement is compared through `facts.json`, so regenerate the facts after changing Lean; the status says when they are stale. For the declarations alone, `memory.py changes matching --against CascadeMemory/revisions/<name>/base/subjects/matching/facts.json` works where there is no Git.

```
memory.py revision begin lifts-middle --subjects matching --commission C001 --who lead \
                 --question "What can we infer about the two steps separately?" [--base COMMIT]
memory.py amend matching BLOCK "Better wording" --who critic-1          add, amend, answer and dispose take --who;
                                                                        the revision's log records who changed which passage
memory.py revision claim lifts-middle matching hall-assignment --who teacher-1 [--file PATH]
                                                                        sign an edit made by hand (to a passage, or a Lean file)
memory.py revision note lifts-middle "The middle lemma is half proved" --section matching:composition --who lead
memory.py revision note lifts-middle --done 1
memory.py examine matching hall-assignment                              the reviewer's packet, with what changed against the base
memory.py review matching hall-assignment --by critic-2 --at VERSION --verdict object \
                 --note "what is wrong" --return RETURN_ID
memory.py review matching hall-assignment --answer REVIEW --by lead --note "how it was answered"
memory.py revision settle lifts-middle matching hall-assignment --by lead [--at VERSION]
memory.py revision settle lifts-middle matching --card t28hjgfy --by lead        also: --all, --withdraw
memory.py revision enact lifts-middle --by archivist [--dry-run] [--accept matching:laws]
memory.py revision reopen lifts-middle --by lead
memory.py revision close lifts-middle
```

**Begin** copies every subject and every Lean file as they stand into `revisions/<name>/base/`. `--subjects` names what the revision was opened for; a change to any other subject is shown as outside it. Pass `--base COMMIT` in a workspace, where there is no Git to ask.

**Contribute** where the mathematics is: edit `account.md`, the Lean and the dispositions as always. An edit made by hand is allowed and shows in the status as changed with no recorded contributor until someone claims it.

**Examine and review.** `examine` prints a passage with its version. A review given `--at` that version is refused if the passage has changed since, so a reviewer judges what they read. `--return` ties the review to a filed return. `--verdict object` records an objection: it stays in the status, the lists and the check until someone answers it with `--answer`, and stays on the record with its answer after that. A review by someone the log shows contributed to that passage in this revision is recorded as **not independent** and shown so everywhere. The same holds when they signed a Lean file that states, or is cited in, the passage. It is recorded, not refused: the log decides and nobody has to remember a flag. The log knows only commands and claims, and compares names as written (`--who critic-1` and `--by critic-1`), so an unclaimed edit by hand is not detected.

**Settle** is the lead's record that a passage is settled as it reads now (a section with its subsections), that a passage's removal is settled, or that a card's disposition is. Settling is by passage and by card; a single item inside a passage is not settled on its own.

**Enact** makes the tree *the base plus exactly what was settled*. A settled passage reads and sits as in the revision. Every other passage returns to its base text, a passage new in the revision is left out, and a removed one is restored; the same holds for card dispositions. The Lean, `facts.json`, `subject.json`, `seed.json` and the record of inherited declarations are carried whole. Reviews go with the passage they examined. Four things stop an enactment, and then nothing is applied:

- a settled passage or disposition changed after it was settled (settle the version you mean again);
- a passage that returns to its base text contains a statement that no longer means what it meant at the base, because the Lean under it changed. This is returned for judgment: settle the passage as revised, restore the Lean from `revisions/<name>/base/lean/`, or accept the base text under the new meaning with `--accept SUBJECT:SECTION`;
- an item or a statement's home moved between a settled passage and one that is not, so that the result would hold it in neither (settle the other passage too, or `--accept`); the result holding it twice fails the check;
- the resulting tree fails `check`. The command prints each error.

An unanswered objection on a settled passage is printed first and does not stop the enactment: the decision is the lead's, and the objection goes with the passage. `--dry-run` shows all of this and writes the result to `revisions/<name>/staged/` without touching the tree. After an enactment the text that was not enacted is in `revisions/<name>/provisional/`; `reopen` brings it back.

An enactment first keeps the whole text from before it in `provisional/`, then writes the tree. If it stops part-way (a job killed, a write refused), the revision is still open with `provisional/` beside it, and the tree is a mixture. `revision status` then opens with **ENACTMENT INTERRUPTED** and what follows describes the mixture: a passage that was not settled may already read as at the base and is no longer listed. A second `enact` is refused, dry run included. `revision reopen <name> --by WHO` brings the kept text back and refuses if the account or the dispositions were edited since the stop. Then read the status and enact again.

**Close** requires an enacted revision and an independently recoverable Git copy. Publish the complete workspace, including the revision, on its research branch. Fetch that branch in a Git checkout, start an integration branch at its published commit, then run close there. Keep the research branch. Close checks that a fetched remote branch contains HEAD and that every revision file matches the committed bytes, including provisional material and late notes. It refuses missing Git metadata, local-only commits, missing files and extra or edited files. It prints the recovery commit on success. The check uses local remote-tracking refs, so fetch before closing. A Lab sandbox without Git can enact and publish through the lead but cannot close. A tree that still carries a revision is refused on a pull request to `main` (`memory.py revision status --require-none`, run by `memory.yml`); a `lab/*` branch may carry one for as long as the work takes. Views and `subjects/cards.json` are generated from the subject files only and never read a revision, and the research server reads `cards.json` only at the deployed commit, so provisional work reaches no reader of the settled memory.

## Maintaining

```
memory.py facts withdrawal        elaborate the subject's Lean against the foundation; rewrite facts.json
memory.py check all               every reference resolves, nothing rests on sorry, one home per statement,
                                  every inherited card has a disposition, recovery claims carry their check
memory.py verify all              the whole verification: elaborate every subject afresh, regenerate its facts,
                                  compare with the committed facts.json, then check. Fails on a module that does
                                  not elaborate and on stale facts
memory.py verify all --changed origin/main     the same, for the subjects whose Lean differs from that revision
memory.py changes withdrawal --against REV     what changed since a commit: statements, definitions, and statements
                                               that read the same and now mean something else; then what that reaches
python3 CascadeMemory/tools/selftest.py      the behaviours above, on a throwaway copy (no Lean needed)
```

`facts.json` is extracted from the compiled declarations: signature, kind, axioms, a hash of each definition, what each statement refers to and what each proof refers to. Statuses in the views are computed from it at build time; no grade is written by hand. A statement is shown as *adopted* (it is in the Cascade release), *research corpus* (elaborated here against the release, not adopted), *recovery*, or *inherited* (an unchanged copy from its pin).

`check` needs no Lean and catches a Lean file edited after the facts were generated. `verify` needs Lean and also catches a build that fails and facts that were not produced from these sources. On a pull request the workflow `memory.yml` runs `check` and the self-test always, and `verify --changed` for the affected subjects when Lean changed.

Run `facts` and `verify` on the workspace’s mounted ordinary build. The tool refuses a mismatched pin and records the server build ID. Compare the registry build, release, sources and facts digest across installations. The cache follows both the build and transitive local imports. Use a separate candidate check for a proposed foundation change. CI uses its verified portable installation. For deliberate independent verification only, `--portable` checks the registered source, lock and compiled build before selecting the toolchain.

**Git and Lean.** For a change-limited check, run `verify all --changed REF --plan` in the Git checkout and send the named subjects to the matching workspace for verification. Check all if the workspace differs from that checkout. For an inherited bridge:

1. In the matching Git checkout run `python3 -I -B CascadeMemory/memory.py bridge withdrawal b007 --prepare-bridge /tmp/b007.json`. The command reads the full commit in the subject and prints its pin and the export digest. It needs no Lean.
2. Transfer the exact text with `file_write` to `CascadeMemory/build/b007.json` in the workspace. Keep private evidence out of publishable paths.
3. Use `python_script` to run `bridge withdrawal b007 --bridge-input CascadeMemory/build/b007.json --bridge-sha256 HASH` with the digest from step 1. The workspace checks bytes, pin and paths before compilation. Retain the Git pin, export digest and result together.

A review records the version of the passage it examined; a review of a section covers its subsections. If the words change, or a definition changes under a statement in it, the review is reported as outrun; it is never deleted and never silently carried forward.

## Starting another subject

```
memory.py new viability --title "Viability" --module CascadeMemory.Corpus.Viability.Core
memory.py seed viability --card ID --card ID --commission CE-nn      pull the inherited cards and their cited Lean
```

`seed` records, for each card, the store it was actually read from (production research memory, or the commission's working edition) and the day; `evidence.md` says so. A card that cannot be read keeps what an earlier read gave, marked unread, and its cited Lean is kept too; a new card that cannot be read is not added. Either way the command says `NOT READ`, exits 1, and `check` warns until a later read succeeds.

Then write the Lean, run `facts`, write the account, record each seed card in `legacy.json` (`incorporated`, `partly` with the residue named, `referenced` or `outside`, with the sections that took it up), and `build`. The check fails until every seed card has a disposition.

## Layout

```
memory.py                      the tool (standard library only)
tools/Facts.lean.in            the extractor memory.py runs inside Lean
tools/explorer.html            template for views/index.html
tools/shell.html               template for subjects/index.html (every subject on one page)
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
subjects/README.md, cards.md, cards.json, index.html     generated by memory.py build all; cards.json is the card
                               index for programs (the research server reads it at the deployed commit)
revisions/<name>/              a revision in progress: revision.json (why, base, settled, notes), base/ (subjects and
                               Lean at begin), log.jsonl (who did what), provisional/ (after enact). Never on main
```

## What this is not

Nothing here is adopted mathematics: moving a result into the corpus confers no adoption. Nothing here replaces or edits a card. The way from a card to its maintained treatment is `subjects/cards.md`, and since #444 the research server shows the same thing where cards are read: `research_get` and `research_on` return a generated `maintained` field for a card that a subject has taken up, read from `subjects/cards.json` at the deployed commit. The field is computed on each read; no card is edited and nothing is stored. A Lab workspace runs the whole tool through `python_script`.
