# CE-12 — SQL experiments as a maintained CascadeLab instrument

Engineering commission · opened 9 December 2026 · Owner: Will · engineer: Claude

## Purpose

Investigators should be able to:
- build real databases, and vary their schemas, data, queries and update procedures;
- inspect what happens, before and after changes of state;
- revisit one another's experiments through the existing Lab environment.

The experiments examine concrete correspondences between Cascade's mathematics and database operations, in both directions. Mathematics should help assess a database design. Database behaviour should be able to expose a missing distinction, an unsuitable interpretation or a better mathematical question.

The instrument must help tell apart three different failures:
- **a faulty update procedure**: the retained data could have been maintained, and the procedure didn't do it;
- **an insufficient retained representation**: no procedure could recover the required answer from what was kept and supplied;
- **an interpretation whose assumptions do not hold**: the database behaved as SQL says, and the reading of its result is what fails.

The approved direction is one instrument family, `cascadelab sql`, whose experiments vary realizations, keep raw observations and support competing interpretations. The design proposal of 9 December is background. Where it differs from this brief, this brief governs.

## The relationship under examination

For an encoding E, SQL query Q, result interpretation d and mathematical question q:

    d(Q(E(x))) = q(x)

E, Q and d are each part of what is examined, and an experiment states each of them. No representation is fixed by the tool. A row may be a fact, an occurrence, a witness, a justification or a possible situation. A whole database may be one possible situation. "Each question has its own database" is a proposal to test, not a design.

## Scope of the first version (v1)

1. **The experiment file** (`CASCADELAB-SQL-1`), in a workspace under `Research/SQL/<name>/`, published through the existing workspace mechanisms. It has these parts:
   - a finite situation over a declared universe: relations as sets or bags, and named maps (readouts);
   - realizations, each built by its own DDL and load;
   - steps;
   - observations;
   - checkpoints;
   - comparisons;
   - interpretations, each with optional assumptions;
   - an optional exploration domain.
2. **Engine.** SQLite through Python's standard library, version recorded. Every run starts from the intended initial state, built afresh.
3. **Information access, enforced where claimed.** A step's SQL runs on the realization's own database. What it receives is declared per realization:
   - `retained`: its own database only;
   - `payload`: also the step's payload, as bound parameters;
   - `source`: also the source situation, as an attached read-only schema.

   Facts the runner computes from the source and hands over, such as "this row was actually present", are a separately declared and recorded supply. A requested deletion and a report that a row was actually removed are different information.

   A SQLite authorizer refuses ATTACH, DETACH, PRAGMA and transaction control in experiment SQL. It refuses reads of the source schema unless declared, and it logs the source tables actually read.

   The result keeps three things distinct:
   - what was made **available**;
   - what the SQL was **recorded** reading;
   - **dependence**, which v1 does not test and says so.
4. **Custom code.** Python functions in the experiment's directory may serve as encodings, updaters, decoders or references. Each is identified by file digest and called only with its permitted inputs:

   | Role | Receives |
   |---|---|
   | encoding | the situation |
   | updater | its own database connection (authorizer active), plus whatever its step declares it receives |
   | decoder | the observation rows only |
   | reference | the situation |

   A decoder never receives the situation. The runner passes these inputs and records them. It does not confine Python code: in-process code could read other files. The result states this boundary rather than implying confinement.
5. **Transactions and failures.** Each step runs per realization in one transaction. Experiment SQL may not issue BEGIN, COMMIT, ROLLBACK or SAVEPOINT. If any statement fails, the step is rolled back, so later checkpoints observe the state before the step. The failing statement, its index, the error class and the message are recorded. A statement's own conflict clause (OR IGNORE, OR REPLACE…) is SQLite behaviour and is recorded as executed.

   `rowcount` is recorded per statement at its actual scope: SQLite's `sqlite3_changes()`, rows directly changed by that INSERT, UPDATE or DELETE. It is not a change log for the step.
6. **Raw observations.** Each observation is kept as returned, with nothing evaluated a second time:
   - the rows in their returned sequence;
   - each cell's storage class (integer, real, text, blob, null);
   - the column names.
7. **Comparisons with explicit choices.** Structure and cell equality are chosen separately:
   - **Structure** is `sequence`, `bag` or `set`.
   - **Cell equality** is `typed` (same storage class and value; NULL equals NULL as a stored value) or `sql-distinct` (equality as SQLite's DISTINCT and UNION use it: NULLs are equal to each other, and integer and real values compare numerically).

   A `sequence` comparison needs an ordering basis declared on the observation: the query's ORDER BY keys. The runner checks that the returned rows are sorted by those keys under SQLite's ordering, and treats rows that tie on the keys as a bag. Nothing is inferred from query plans. Without a declared basis, the returned sequence is recorded but not compared as a sequence.

   Every comparison is reported at every structure × equality combination, with witnesses. The declared combination is the verdict.
8. **Interpretations.** An interpretation is a decoder (declarative columns-as-set or as-bag, or custom) and a reference q, either a relational-algebra term over the situation or custom. It may carry assumptions, checked on the situation at the checkpoint, such as an identification that has to hold for the reading to be meaningful. If an assumption fails, the verdict is `assumption_failed` and the raw comparison is still shown. Decoded values the reference cannot represent are `not_compared` with the reason: NULL, REAL, or a column outside the decoder.
9. **The reference algebra (RA)** over finite relations, in a set version and a bag version: rel, project, select (column = constant or column = column), equi-join, extend by a map, union, difference and count. It is an independent method on a different representation: it shares neither SQLite's planner nor SQL's syntax.
10. **Exploration** (`sql explore`). It enumerates situations, then words (step sequences up to a length) over a declared alphabet. Each run starts afresh.
    - Set-valued relations enumerate all subsets of their candidate rows. Bag-valued ones need a multiplicity bound.
    - `select_initial` names the comparisons that must agree in the initial state. Situations that fail them are excluded and counted, so "agree now, separate later" is a stated search condition. Without it, the shortest separating word may be empty.
    - The result reports a shortest separating word within the declared domain. The situation is the first in a stated order: total rows, then lexicographic. No other minimality is claimed.
    - Above a ceiling the run is refused, not sampled. A labelled `--sample` mode exists.
    - Exhaustive claims are restricted to controlled experiments: no nondeterministic SQL functions recorded (random, randomblob, date and time functions), and custom code declared deterministic. Otherwise the run is refused unless `--allow-uncontrolled`, which labels the result.
11. **Replay and diff.** `sql replay RESULT.json` checks the digests of the experiment, the custom code and any prebuilt database files. It then reruns from the initial state and reports whether every observation is identical. `sql diff R1 R2` reports what differs between two results: experiment parts, engine, observations and verdicts.
12. **What a result establishes**, in the Lab's existing vocabulary:
    - `executed`: SQLite at an exact version returned these rows;
    - `agrees_with_reference`: on the runs actually made, under the stated interpretation;
    - `exhaustive`: within the declared domain and bounds.

    `kernel_checked` arrives with the Lean bridge, attached only to the reference verdict Lean proves. The SQL execution, the observed comparison and the proposed encoding keep their own statuses.
13. **Exit status.**
    - 0: every comparison and interpretation that declares an `expect` met it.
    - 1: a declared expectation failed.
    - 2: execution failed, or a comparison declaring an expectation could not be performed.
    - 4: invalid experiment.

    A SQL statement failing inside a step is data, not a runner failure. A `not_compared` verdict without an expectation is reported and never affects the exit status.

## Worked examples (v1 fixtures)

These use a one-point interface throughout unless stated. Failing versions stay failures under the observations for which they fail.

1. **Initially agreeing insertion.** Start at Γ = {(0,0)}. `whole` (Γ) and `halves` (the two projections, joined on the interface) agree on `pairs`. After inserting (1,1) they separate: the join gives all four pairs.
2. **Deletion, and what each realization can answer.** Start from the full Boolean rectangle and delete (0,0).
   - `halves-reread` recomputes the projections from the source. It agrees with `whole` on the projection observations, and disagrees on `pairs`: three pairs against four. Reconstructing the pairs after the update still needs amalgamation; correct projections are not enough.
   - `counted-requested` keeps a count for each half and decrements on the request alone. It agrees here, but exploration finds it failing: on a state without (0,0) it decrements anyway. The contrast: the diagonal D = {(0,0),(1,1)} and the crossed C = {(0,1),(1,0)} have equal counted projections, σ(D) = σ(C), but σ(U(D)) ≠ σ(U(C)) for U the deletion of (0,0). No updater Ψ from counts and request alone can satisfy σ∘U = Ψ∘σ on both.
   - `counted-delta` receives a supplied "actually removed" fact from the source, recorded as a supply. It maintains the projections exactly; exploration shows this exhaustively over the declared domain. It still does not determine the pairs: D and C show that too.
3. **Left join under an assumption.** Side sets Γ₁ and Γ₂ are stored with interface values, and a LEFT JOIN keeps the unmatched left values. The interpretation reads them as "side values not realized by the family", Γ₁ \ ins''Γ. That reading is correct under the inside identification. It is shown on one situation where the identification holds (agree) and one where it fails (`assumption_failed`, with the raw disagreement visible).
4. **Cells.** One row against two of the same value: agree as sets, separate as bags. NULL against NULL: equal under `typed` and `sql-distinct`. `1` against `1.0`: different under `typed`, equal under `sql-distinct`.

## Integration

- Capability index entries `sql` and `sql-explore`, each with a checked example and the `origin`, `trust`, `cites` and `research` fields.
- Two rows in START_HERE.
- Examples under `CascadeLab/examples/sql/`.
- Tests in `tests/run_tests.py` with full-answer fixtures and adverse controls:
  - a planted bag/set difference;
  - an undeclared source read, which must be refused;
  - a planted separating word, which must be found at its length;
  - a failing statement, which must roll the step back;
  - a decoder that must not receive the situation.
- CHANGES, VERSION 1.14.0, and the manifest.
- Server: `source_read` admits `.json` and `.sql` under `Research/SQL/`, so published experiments can be read and cited.
- Merge to main. Bringing the change to `research/book-iii` and recording a receipt there follows the usual sync, which also carries the Lab changes already waiting on main.

## Later stages (not v1)

- The Lean bridge to `relational` families. It comes with three encodings: one database per possible world, a world column, and known plus open tables. The `kernel_checked` label attaches to the reference verdict.
- Exporting a run as a `history` update system, so the existing words-vs-pairs instrument cross-checks exploration.
- A second engine, when an experiment concerns SQL semantics across engines.
- Aggregates beyond count, NULL-aware reference semantics, and REAL values, each with a stated interpretation.
