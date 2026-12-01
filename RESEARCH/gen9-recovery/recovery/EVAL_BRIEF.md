# Gen 9 recovery — phase 2 brief: evaluate recovered findings against adopted Cascade Version N

Phase 1 produced source-bound recovery files in /home/claude/recovery (A_MathTest.md, B_1March.md, C_2March.md,
D_LaterBooks.md, E_Coverage.md). Gen 9 originals (read-only): /home/claude/gen9.
You evaluate ONE of those files against the exact adopted **Version N** of Cascade Books I–II and write
Research-Register records. Owner: Will. Exercise independent mathematical judgment; you may be wrong provided
limits stay visible.

## Version N (locked, never modify)
- Root: `~/.cascade/lab-work/N/NATIVE` . Prose books: `BOOK/BookI.md` (inquiry: families, answer fields, family algebra,
  views/sufficiency, hulls/bracket, readings, supports, assembly/middles/interfaces, question language, presentations,
  information needed, certified procedures) and `BOOK/BookII.md` (organization: incidence, higraphs, perspectives/cells,
  lifts of relations incl. Hall, occurrences, redescription/correspondence, assembly, integrated cases, inquiry over
  organizations). Also `BOOK/CASES.md`, `BOOK/PRIOR_ART.md`, `BOOK/technical/*.md` (09 = limits and open questions),
  `BOOK/GENERATED/*.md`, `BOOK/INDEX.md` (every module with its role). Lean: `LEAN/` (BookI.lean, BookII.lean,
  Cascade/, Organization/, Form/, Inquiry/ ...).
  READ the two books' relevant chapters (each has a "Map" of declaration names per section, plus §16 of Book I and
  "Scope and limits" of Book II) before judging; then open the actual Lean definitions/theorems.
- Source-bound lookup (run from the repo root):
  ```
  cd /home/claude/cascade-development-environment && . scripts/env.sh
  L="python3 -I -B CascadeLab/bin/cascadelab"
  $L dir find "TERM" --limit 12        # string hits = leads only
  $L dir show Full.Decl.Name --source-lines 25   # statement + source; use to VERIFY every N name you cite
  $L dir uses NAME ; $L dir used-by NAME ; $L dir cites NAME ; $L dir module Cascade.Sufficiency
  ```
- N's vocabulary differs from Gen 9's. Do NOT infer equivalence from similar words. Compare actual definitions,
  premises and conclusions. Typical correspondences to TEST (not assume): Gen 9 family `F : σ → Prop` + query φ with
  statuses Entailed/Excluded/Mixed/Inconsistent ↔ N `Cascade.Answer.Field` Determined/Underdetermined/empty family;
  Gen 9 `DeterminesOn`/summary adequacy ↔ N `Cascade.Observation.Resolves`, `Cascade.Sufficiency.SuffOn`,
  `Cascade.Agreement`; Gen 9 record qualification/restriction ↔ `Cascade.Family.restrict`, `Cascade.Supply`;
  Gen 9 correspondence of accounts/redescription ↔ `Organization.Correspondence`, `Organization.Redescription`,
  `Cascade.Relational`; Gen 9 routes/lifting/FiberConnected ↔ `Cascade.Abstraction.zoom_*`, `Cascade.Excursion`,
  `Cascade.Assembly`; partial presentations ↔ `Form.Pres`; Scott/Horn ↔ `Cascade.Language.Horn`; supports ↔
  `Cascade.Support`; matching ↔ `Organization.Lift`.
- Already formalized by the lead in this recovery (do not redo; cite if relevant), in
  `RESEARCH/gen9-recovery/lean/Gen9Recovery/`:
  `NecessaryObservations.lean` (irredundant vs minimum resolving observation sets; 000/110/101),
  `RepeatedChanges.lean` (sufficiency along command sequences; four-state cycle),
  `FiniteViews.lean` (rejoin closure operator; parity triple; eventually-false sequences),
  `KnowledgeDeterioration.lean` (item 25: breach chance vs binary entropy), `Matchings.lean` (items 16/19:
  admissible/possible/warranted pairs; pooling). The complete final Gen 9 Lean tree (2March05 candidate + 1March09 +
  2March07 + 2March08 + Orders + Distinctions r1 + CrossOrgProbe + Accounts RCD-A1) was rebuilt by the lead under the
  pinned toolchain: 58 modules OK, 1,943 theorems, axioms only propext/Classical.choice/Quot.sound. Its sources are at
  `(Gen 9 final Lean tree, see evidence/GEN9_FINAL_TREE.md)` (read-only for you).
- Lean checks: optional, at most 3 runs, ONE at a time, small files under /home/claude/scratch/<your letter>/ :
  `$L lean /home/claude/scratch/X/file.lean` (imports like `import Cascade.Observation`, `import BookI`,
  `import Organization.Lift`; Mathlib modules are available). The machine is small: never run two Lean processes at once,
  never rebuild N. If you prove something useful, keep the file and cite its path; report failures too.

## For every record in your recovery file decide one primary classification
`established-in-N` (cite exact N declarations and say what matches and what differs) |
`obtainable-from-N` (by which theorem via specialization / generalization / composition / transport — say how) |
`genuine-opportunity` | `genuine-obligation` (only if actually owed: an Owner directive, or something N or a later
book relies upon — never manufacture an obligation from an interesting idea) |
`needs-new-construction` | `conservative-extension` (new vocabulary over N that changes no N answer) |
`possible-deficiency-in-N` (say exactly which N definition/claim and why; this is a proposal for Owner adjudication,
not a repair) | `superseded` | `invalidated` | `unnecessary` | `later-book` (which, and why not I–II) |
`uncertain-placement`.
Be attentive to ideas whose significance has INCREASED now that N exists (e.g. a Gen 9 lead that N's stronger
machinery makes cheap to state or prove, or that N's own "not established"/open-questions lists name).
Do not retire something merely because Gen 9 stopped pursuing it. Preserve residual questions when partially resolved.
Keep Owner-originated intention distinct from agent interpretation and from your present assessment.

## Outputs
1. `RESEARCH/gen9-recovery/eval_<LETTER>.md`: a disposition table with one row for EVERY record of your file
   (id | classification | N evidence (verified names) | one-line reason | register record id or "none (why)").
   Then a short section "Significance increased under N" and "Possible deficiencies in N (for Owner adjudication)".
2. Register records, one file each, in `RESEARCH/gen9-recovery/records/<LETTER>/` named `G9R-<LETTER>-<nn>-<slug>.md`.
   Consolidate: merge records of your file that are the same question; give a record only to items worth a future
   investigator's attention (typically 12–30 records per file). Items that are fully established in N with nothing
   residual, process-only, or trivial get no record (table row only). Format exactly:
```
---
id: G9R-<LETTER>-<nn>
title: <short>
kind: opportunity | obligation | conjecture | open-question | counterexample | limitation | recovered-result | later-book-intention | amendment-proposal
status: open | partially-resolved | resolved-in-N | resolved-by-recovery | superseded | invalidated | deferred
classification: <one of the classifications above>
books: [I] | [II] | [III] | ... | placement-open
origin: Owner | Governor | Steward | reviewer | unclear
origin_date: 2026-11-..
gen9_sources: ["path:lines", ...]          # relative to the Gen 9 folder
recovery_records: [A01, ...]
n_evidence: [Full.N.Decl.Name, ...]        # each verified with dir show; [] if none
recovery_lean: []                           # paths under RESEARCH/gen9-recovery/lean if any
depends_on: []                              # other G9R ids or N declarations
importance: high | medium | low
---
## Historical observation (Gen 9)
<what was observed/proposed, by whom, in the source's terms; quote the Owner briefly where his words matter; give the
precise mathematics incl. concrete counterexamples. No case narratives — case IDs only.>

## Present assessment against Version N (2026-12-01)
<your assessment: what N establishes (with names), what differs in definitions/premises, what remains>

## Residual question and next discriminator
<the precise open statement, a suggested Lean target over N's definitions if you can state one, or the obstruction>
```
Final message: ≤250 words: counts by classification, the 5 most consequential findings, any possible N deficiencies,
output paths. Do not spawn agents. Do not write anywhere except /home/claude/recovery and /home/claude/scratch.
