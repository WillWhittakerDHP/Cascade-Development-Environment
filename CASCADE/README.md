# Cascade — Books I and II

Exact answers about partially known situations, and the mathematics of how situations are organized.  Book I,
*Exact Answers about Partially Known Situations*, is the mathematics of **inquiry**: descriptions, bearers and
attributions; families of admissible situations and the answer field a question takes over them; the algebra of
families — restriction, revision and widening, splitting, expansion, projection and correlation, views, hulls and the
two-search principle, readings of an open parameter — and what an answer rests on; reuse and assembly through middles
and interfaces; a general language of questions; partial presentations; the information a question needs; and
certified procedures that answer exactly or refuse with their reasons, with a report of what a reply rests on.  Book II is the mathematics of **organization**: incidence, hierarchy, perspectives, relations and their
lifts, occurrences, redescription, assembly of organizations, integrated cases, and inquiry over interpreted
organizations.  Book II is built on Book I; Book I does not depend on Book II.

## Where to start

| you want to | read | import |
|---|---|---|
| **understand the mathematics of inquiry** | `BOOK/BookI.md` | `BookI` (families and answer fields alone: `BookI.Families`) |
| **understand the mathematics of organization** | `BOOK/BookII.md` | `BookII` |
| **ask a question** | Book I §15, Book II §9; `BOOK/technical/01_answering.md` | `Cascade.Public`, then `Cascade.ask` |
| **ask, and learn what the answer rests on** | Book I §15.5, Book II §9.5 | `Cascade.Public`, then `Cascade.askScoped` with a status for each premise |
| **ask a question of a generated classification, and learn what the answer speaks of** | Book II §3.3, §9.5 | `Cascade.Public`, then `Cascade.askCellScoped` |
| **inspect or extend a procedure** | `BOOK/OPERATIONS.md` — the operator table, then nine technical chapters with every contract, cost and refusal | `Cascade.Technical` |
| **examine a countermodel or reproduce a case** | `BOOK/CASES.md` — indexed by the distinction each case establishes | `Cascade.Cases` |
| **check what comes from the literature** | `BOOK/PRIOR_ART.md` | `Cascade.PriorArt` |
| **find a module** | `BOOK/INDEX.md` — every module by layer, generated from the compiled library | — |

Each import is checked to bring in no more than its layer (`LEAN/scripts/check_imports.py`): the book entry points
reach no route, dispatcher, worked case or verification module; `Cascade.Public` reaches no worked case and no audit.
The boundary between the books is checked on the compiled import graph (`LEAN/scripts/check_books.py`): `BookI` and
Book I's answering layer — the route contract, settings as values and the seven settings of Book I, tagged
`book = "I"` in `LEAN/META/modules.toml` — reach no organization module, no setting over organizations and not the
public entry.

## Asking a question

```lean
import Cascade.Cases   -- the input below is a worked case
open Cascade

-- "below Gas or below Electric?" for a description that denotes the Gas or the Electric bearer
-- of a heater: determined yes, by the one-description route, without search.
#eval ask (.polar ⟨Cascade.Examples.Inference.Idisj, Cascade.Examples.Inference.qGE⟩)
```

The example is checked in `LEAN/tests/DocExamples.lean`.  `LEAN/clients/PublicClient.lean` asks a question of an input
it builds itself, importing only `Cascade.Public`.  Every setting is a value (`Cascade.Answer.Setting`), and
`Cascade.askIn` asks a question of any setting value, sound by `Cascade.askIn_sound`; `LEAN/tests/ParitySetting.lean`
defines a setting outside both books and asks it that way.

## Building and checking

```sh
cd LEAN
lake build                                   # Books, Cascade, Organization, Audit, cascade
lake env lean tests/CaseBank.lean            # the case bank
lake env lean tests/ParitySetting.lean       # a setting defined outside both books, asked by the generic entry
lake env lean tests/ImplicationRoute.lean    # the implication route under the relational setting's registry
lake env lean tests/ReplyScope.lean          # what a reply rests on: adverse cases of the scope report
lake env lean tests/CellScope.lean           # what an answer over a generated classification speaks of
lake env lean --run scripts/ModGraph.lean > .lake/graph.tsv
python3 -I scripts/check_imports.py .lake/graph.tsv           # layering R1–R6
python3 -I scripts/check_books.py .lake/graph.tsv             # the book boundary B1–B5
for c in NegBookI NegBookIRoute; do                           # must be rejected (B1, B4)
  ! python3 -I scripts/check_books.py .lake/graph.tsv --source controls/$c.lean
done
! python3 -I scripts/check_books.py .lake/graph.tsv --source controls/NegUntaggedRoute.lean --layer technical  # B5
for c in ConflictingIdentifier InvalidEligibility FalseCertificate FalsePossibleAnswers NeverAnswers \
         FalseScopeWarranted FalseScopeEssential FalseEmptyDetermined FalseCellListed FalseUnclassifiedListed ListingHypothesisNeeded; do
  ! lake env lean controls/$c.lean                            # must fail to elaborate
done
cd ..
python3 -I tools/check_docs.py --examples    # every cited name, path, route and generated block
python3 -I tools/check_order.py --no-lean    # the order of discussion against the compiled library
! python3 -I tools/check_order.py --no-lean --plant-book-i LEAN/controls/OrderPlantedBookI.md   # O2: must fail
! python3 -I tools/check_order.py --no-lean \
    --plant-doc Cascade.Answer.Setting=LEAN/controls/OrderPlantedDoc.lean                        # O6: must fail
```

The default build includes the audit (`LEAN/Audit.lean`): route links, route independence, the axioms of every library
constant (only `propext`, `Classical.choice`, `Quot.sound`), and compiler substitutions; a violation is a build error.
Toolchain: Lean 4.35.0 (`LEAN/lean-toolchain`); Mathlib and its dependencies at the revisions of
`LEAN/lake-manifest.json`.

Measured costs come from a separate measurement package beside the library (`BENCH/README.md`), which imports the
built library and changes nothing in it; its results are quoted in `BOOK/technical/09_limits_and_open_questions.md`.
