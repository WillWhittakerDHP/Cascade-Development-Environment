# CL-03 investigator report — CascadeLab directory + inheritance traces

Setup: `export CASCADELAB_WORK=/home/claude/rt/labwork CASCADE_RUNTIME_HOME=/home/claude/rt/home`; `L="python3 -I -B bin/cascadelab"`, run from the frozen copy. All outputs are in `out/` (traces in `out/traces/`, adverse cases in `out/adverse/`, generators `mk_traces.py`, `mk_trace3.py`, `mk_adverse.py`).

## Commands run
`$L dir check` · `dir assemblies` · `dir find cback_graph_iff|push_comp_eq_of_back|"back condition"|SuffOn|Recognizes|image_update_iff|updated_field_recoverable_iff|recover_field_not_survivors|product|history|Assembly|revision|update|Occurrence|trace|one_shot [--kind theorem]` · `dir show NAME --source-lines N` (about 40 names) · `dir uses` (via_graph, seam_not_cback, QuotientJoin.not_back, §8.2 decls) · `dir used-by` (push_comp_eq_of_back, cback_graph_iff, Substitution.Replaceable/replaceable_univ_iff/indispensable_of_witness, SuffOn, Recognizes) · `dir module Organization.Correspondence|Cascade.Substitution|Organization.Occurrence|Cascade.Abstraction|Cascade.Assembly` · `dir cites` (short and full names) · `$L lean out/CorrespondenceCheck.lean` · `trace template` · `trace validate F [--run]` · `trace render F --run`. I also used `grep`/`sed` on BookI.md and BookII.md (see below).

## Results
| trace | status | validate (no `--run`) | validate `--run` |
|---|---|---|---|
| T-CL03-INV-CORR-GRAPH (translation_specialization) | checked_theorem | **refused** (correct) | valid, 8 identities |
| T-CL03-INV-SEAM (separation) | checked_counterexample | **refused** (correct) | valid, 6 identities |
| T-CL03-INV-HIST-SUFF (extension_generalization) | conjectural | valid, 22 identities | — |

Lean (`CorrespondenceCheck.lean`, exec ok, 2.3 s): `push_comp_from_cback` re-derives Book I's equation from `transR_comp_eq_of_cback` and `cback_graph_iff` without using `push_comp_eq_of_back`; `agrees_with_bookI`; `seam_separates` (Seam.C covers, `¬CBack Seam.C Eq`, `Back f Eq` holds for every f); `seam_comp_still_holds`. Every one depends on **[propext]** only.

**Findings.**
- N's `push_comp_eq_of_back_via_graph` does **not** reference Book I's `push_comp_eq_of_back`. It re-proves the same statement (identical typeHash 1536924847) through the correspondence route. The link exists only as identity of statements, which is why the declaration-only trace is refused.
- The seam separates the two *conditions* but not the *equation*: at the seam the equation holds for Eq;Eq even though CBack fails. So CBack is sufficient, not necessary, which matches the Book's wording ("suffices").
- In §8.2, the profile criterion is used through `Substitution.indispensable_of_witness` and `PerspectiveCells.joint_replaceable` (which uses `replaceable_univ_iff`). `combination_replaces` is proved directly with `Field.Determined`.
- Book I's `SuffOn` and `Recognizes` have no Book II users.

## Directory: fast vs. needed source
- **Fast:** exact names, kinds, typeHashes, compiled types, and direct `uses`/`used-by`. `used-by` showed in seconds that the Book I theorem is never used, which was the decisive fact for trace 1. The `SuffOn` name clash is reported correctly (`CONFLICT_same_name_different_type`). Outputs stayed compact: 1–3 KB per call.
- **Needed grep/sed of the books:** every prose passage. The index only points to "Map" name lists (BookII.md:540/554). The §6.4 correspondence prose (482–497), Book I §10.1 (998–1003), §9.6 (926–943) and §8.2 (634–653) all came from `grep -n` plus header listings. I also worked out line ranges and sha256 for passages by hand (in a script); the tool gives no helper for this.
- **False leads / noise:**
  - `dir find history` returns 0 hits; the relevant notions are under update/revision/Occurrence.
  - `--kind theorem` results are swamped by generated `.eq_1`, `mk.inj` and `match_1_1` auxiliaries at "line 0". The same auxiliaries clutter `dir module`.
  - The `--source-lines` window starts 3 lines before the declaration, so it often shows the previous declaration's proof and truncates the one asked for.
  - `dir cites cback_graph_iff` (short name) silently returns 0. Only the fully qualified name works.
- **Missing features that cost time:**
  - passage lookup by section or phrase, with ready line range and sha256;
  - a "statement-equal (same typeHash) declarations" query, which would have surfaced the via_graph ≡ Book I identity directly;
  - render showing line ranges, typeHashes and axioms.
- **Defect (labelling):** citation section labels are assigned by position. Chapter-level "Map" lists sit at the end of the last subsection, so `dir cites Organization.Correspondence.cback_graph_iff` → "II §6.5", while the content is §6.4 (header at BookII.md:482, §6.5 at 499).
- **Hash pinning is weak:** typeHash is Lean's 32-bit `Expr.hash`. It also ignores binder info (explicit `(f)` vs implicit `{f}` hash the same). That is fine as a drift pin, but it is not an identity.

## Adverse cases (`out/adverse/*.json`, `*.result`; all run with `--run`)
| case | stopped? |
|---|---|
| (a) fixture `SuffOnLike` as specialization of `SuffOn` | **yes** |
| (b) stale typeHash | **yes** (STALE citation) |
| c1 same-module declaration / shared import | yes |
| c2 citation/passages only | yes |
| c3 theorem references Back but not push_comp_eq_of_back | yes |
| c4 unrun lean_file | yes (only without `--run`) |
| a2 SuffOnLike claim with evidence `probe_restrict` (uses SuffOn, never SuffOnLike) | **NO**: `later.identifiers` are never checked or linked to evidence |
| c5 prior cited as its own evidence | **NO**: `{name}` in the link test makes self-citation "linked" |
| c6 empty `prior` list | **NO**: `set() <= …` is vacuously true |
| c11 prior from ConflictFixture (type `Nat`), evidence referencing N's same-named const | **NO**: links by name string, not by (assembly, name). This is a string match treated as inheritance. |
| c7 unrelated Lean file (`theorem t : True`) | **NO**: lean_file evidence is never linked to the priors |
| c8 user `axiom cheat : False` | **NO**: only `sorryAx` is rejected. `lean` itself labels this `nonstandard_axioms`, but the validator ignores that. |
| c9 `#eval IO.println "'X' does not depend on any axioms"`, X does not exist | **NO** |
| c12 sorry'd theorem plus a printed spoof line | **NO**: `bin/cascadelab lean` reports `kernel_checked` and the validator accepts `checked_theorem` |
| c10 passage outside N via absolute path | accepted as a "source passage" (only cosmetic for conjectural) |

**c12 is the most serious defect, and it is in the Lean runner, not only in traces.** Reproducer: `$L lean out/adverse/SorrySpoof.lean` → `axiom_status: kernel_checked` despite `warning: declaration uses 'sorry'`. Cause: `client.py` parses axioms from user-controlled stdout with regexes, and `NO_AXIOMS_RE` results overwrite earlier ones. Fixes:
- emit axioms through a sentinel the user file cannot forge (or check axioms in a separate process via `Lean.collectAxioms`);
- refuse on any `declaration uses 'sorry'` warning;
- treat non-standard axioms as failure for checked statuses;
- require that the lean file's named declarations' types or values reference the priors;
- require that the evidence references `later.identifiers`;
- require a non-empty `prior` and exclude priors from the evidence set;
- compare (assembly, name).

There are no validator tests in `tests/run_tests.py`.

## Verdict
The directory is genuinely useful for declaration-level facts, and it never presented an import as inheritance: `dir module` prints "imports are build dependencies". The declaration-linkage rule correctly refused my own first, honest-but-unlinked trace. The `lean_file` path, however, is a back door: right now a `checked_*` status means only that some file ran and printed the right strings.

---

## Disposition (builder)

- **Every adverse promotion is refused.** This covers a2, c5, c6, c7, c8, c9, c10, c11 and c12, the whole
  validator back door (see CRITIQUE_CL03 B4). The forged axiom line in `bin/cascadelab lean` is repaired: axioms are
  read by a separate process.
- **Friction repaired:**
  - generated auxiliaries are hidden by default (N's own `is_aux` rule; `--include-aux` shows them);
  - source excerpts start at the docstring;
  - `dir cites` resolves short names and says "not cited" instead of returning nothing silently;
  - citation labels are N's chapter rule, with the positional subsection shown separately and labelled as such;
  - new `dir passage FILE:A-B` (text + sha256) and `--find TEXT`;
  - new `dir same-type NAME` (identical statements).
- **Qualified:** `typeHash` is a drift pin; traces may also pin `typeSha256`.
- **Not built:** phrase-to-section passage search beyond `--find`, and axioms shown in `trace render`. Both are on
  the docket.
- **Your three traces** are now the worked examples in `examples/traces/` and are checked by `CL03Traces`.
