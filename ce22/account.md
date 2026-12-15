# `Cascade.Support`: how it is built, what depends on it, and how to use it

CE-22 account. Build: `1.0.1+lean4.36.0-1657eb89fad5eb75`, file `LEAN/Cascade/Support.lean`
(sha256 `4ba11365…7ecd4`). Workspace: `ce22-f0e506`.

**Status.** Everything here is a reading of the adopted release plus Lean I checked in this
workspace. None of it has gone through case-bank draws or independent review, so by the project's
rule none of it is an accepted conclusion. Claims are labelled:

- **[release]**: read from the compiled build;
- **[index]**: from the served reference index, `complete: true`;
- **[ws-checked]**: Lean in this workspace that passed `lean_check`;
- **[memory]**: a research-memory record (experimental Lean unless the record says otherwise);
- **[argued]**: my own reasoning.

---

## 0. Reading guide and schema of `structure.json`

Who should read what:

- **Teacher:** §1, §2, §3.
- **Formalizer:** §5 and §7, then `ce22/Bridge.lean` and `ce22/VerdictField.lean`.
- **Archivist:** §6. It lists what is new against the memory, and what only re-derives a record.
- **Application builder:** §4 and §8.

`ce22/structure.json` (schema `ce22-structure-1`) is a single JSON object:

| key | content |
|---|---|
| `module`, `file`, `file_sha256`, `build`, `layer` | identity of what was read |
| `imports.declared` / `imports.used_cascade_constants` | the declared imports, and the Cascade constants the module actually refers to, each with the declarations that use it |
| `sections[]` | `{id, title, hypotheses}`; ids S1–S5 match §2 below |
| `declarations[]` | `{name, kind, section, role, statement?, hypotheses?, users?, note?}`; names are relative to `Cascade.Support`; `users: []` means the index finds no compiled user anywhere |
| `internal_spine` | chains of the form "definition → lemma → theorem", the proof skeleton |
| `external_users_compiled[]` | every declaration outside the module that the index says refers to it |
| `prose_only_links[]` | places that cite Support in docstrings with no compiled reference, and whether an experimental proof exists |
| `parallel_developments[]` | release mathematics that re-does part of Support without using it, with the bridge |
| `workspace_lean[]` | my Lean files, their `lean_check` results, and prior art in the memory |
| `missing_results[]` | `{id, name, statement, difficulty}`; M1–M8, as in §7 |

---

## 1. The idea in one paragraph (for the teacher)

Fix a background set of situations `base ⊆ M`, a catalogue of **premises** `p : P` (each a condition
`prem p : M → Prop`) and a question `q : M → A`.

- A set of premises `S` **admits** the family `fam S = {m ∈ base | every p ∈ S holds at m}`.
- `S` **excludes** a set of answers `X` when no situation it admits answers in `X`.

All three verdicts are exclusions:

- *no admissible situation* means every answer is excluded;
- *determined `a`* means every other answer is excluded, **and** the family is nonempty;
- *possible `b`* is never established by premises. It needs a witness situation.

Adding premises only shrinks the family, so exclusion is **upward closed**. An upward-closed family
of premise sets is described by its minimal members, the **supports**. From these, two notions of
"what the exclusion rests on" follow:

- a premise is **essential** when removing it alone loses the exclusion;
- a premise is **relevant** when it lies in some support.

For a finite catalogue:

- essential = in **every** support;
- relevant = in **some** support;
- the relevant premises alone still exclude.

The countermodels show why "inessential" does not mean "dispensable" (two alternative supports), why
"essential" does not mean "excludes alone" (synergy), and why finiteness matters (an infinite
catalogue can have no support at all). Finally, the module computes one support with a one-pass
deletion filter.

The **"Recorded versus added"** theorem connects this to inquiry. An exclusion holds under the
recorded premises alone iff some support lies inside them. So the exclusion "rests on added
supply" exactly when every support meets the added premises.

The theory is the order theory of an up-set in a finite powerset:

- supports = minimal elements (proved: [ws-checked] `isSupport_iff_minimal`);
- essential = intersection of the minimal elements;
- relevant = union of the minimal elements.

In database theory these are keys and prime attributes. In causality they are but-for and NESS
causes ([memory] des3y955).

## 2. How the module is constituted

### Dependencies [release] [index]

- **Declared imports:** `Cascade.Supply`, and three small Mathlib files (`Set.Finite.Basic`,
  `Finset.Card`, `Tactic.FinCases`).
- **Cascade constants actually used:**
  - `Cascade.Answer.Field` (in `field_anti`, `excludes_iff_field`);
  - `Cascade.Answer.Field.Determined` (in `determined_iff_excludes`, `determined_of_support`);
  - `Cascade.Supply.famOf`, only in the `rfl` lemma `famOf_eq_fam`.

So the `Cascade.Supply` import exists only to state one identification. The module's real
dependency is `Cascade.Answer.Field`, reached through Supply's import of `Cascade.Family`. It also
`open`s `Cascade.Family` and uses nothing from it.

### S1. Families and exclusion (no hypotheses)

| declaration | content |
|---|---|
| `fam` | the family the premise set `S` admits |
| `fam_anti` | more premises admit fewer situations |
| `field_anti` | so every answer field is antitone in the premises |
| `fam_empty_premises` | no premises admit the whole background |
| `famOf_eq_fam` | bridge to Supply's premise records, by `rfl` |
| `Excludes` | the central predicate |
| `excludes_iff_field` | `Excludes X S ↔ Disjoint (Field (fam S) q) X` |
| `Excludes.mono` | exclusion is upward closed |
| `excludes_univ_iff` | *no admissible situation* as an exclusion |
| `determined_iff_excludes` | *determined `a`* as an exclusion with a member |
| `conflict_excludes_everything` | caution: an empty family excludes every answer |
| `determined_of_support` | the repair: add a member of the full family |

### S2. Supports, essential and relevant premises

| declaration | content |
|---|---|
| `IsSupport` | `S ⊆ C`, `S` excludes, and no proper subset of `S` excludes |
| `Essential` | `p ∈ C`, `C` excludes, and `C \ {p}` does not |
| `Relevant` | `p` lies in some support |
| `isSupport_iff_single` | minimality can be checked by single deletions |
| `IsSupport.remove_member` | removing a member from the support loses the exclusion |
| `exists_support` (Finset) | every finite excluding subset contains a support |
| `Essential.mem_support` | essential ⇒ in every support (no finiteness) |
| `essential_iff_forall_support` (Finset) | essential ⇔ in every support |
| `excludes_relevant` (Finset) | the relevant premises still exclude |
| `recorded_iff_support` (Finset) | recorded premises exclude ⇔ some support lies inside them |

The proof spine is:

- `exists_support`: strong induction on the Finset, deleting one premise at a time, using
  `isSupport_iff_single`;
- every finite result: `exists_support` plus `Excludes.mono`.

### S3. Countermodels (all small and decidable)

- **`Alternatives`** (situations `Fin 3`, premises `Fin 2`): two singleton supports, no essential
  premise, and removing both loses the exclusion.
- **`Synergy`** (situations `Bool × Bool`): one support `{0,1}`, both premises essential, neither
  excludes alone.
- **`Infinite`** (`ℕ`, premise `n` says `n ≤ m`): the whole catalogue excludes, but there is no
  support. Each premise is vacuously in every support, none is essential, and the (empty) set of
  relevant premises does not exclude. This shows `exists_support`, `essential_iff_forall_support`
  and `excludes_relevant` need finiteness.

### S4. The deletion filter

- `shrink test kept rest` walks a list once. It drops `p` whenever `test (kept ++ rest)` still
  holds.
- `Mono test` is the obligation on the test: adding premises keeps it true.
- `shrink_spec` is the invariant.
- `shrink_sound`: the result passes the test and is drawn from the catalogue.
- `shrink_minimal`: no single member of the result can be dropped.
- `shrinkC` is the counted twin, with `shrinkC_fst` (same result) and `shrinkC_snd` (exactly
  `|rest|` tests).

### S5. The listed background

- `excludesB` decides exclusion when the background is a list and the premises and answer set are
  Boolean.
- `excludesB_iff` proves it equal to `Excludes`.
- `excludesB_mono` discharges `Mono`.
- `shrink_isSupport` concludes that the filter computes an `IsSupport`.

## 3. What depends on it [index]

- `trace_dependencies used_by transitive` on `fam` and `shrink` (served index, `complete: true`)
  finds exactly four users outside the module, all in `Cascade.Language.Explain`, plus one example.
  The direct users of `excludesB`, also traced, agree.
- The only module that imports `Cascade.Support` is `Cascade.Language.Explain` (a Lean environment
  probe of the importers).

| user | module | what it uses |
|---|---|---|
| `Listed.explain` | Language.Explain | `shrink` |
| `Listed.excludes` | Language.Explain | `excludesB` |
| `Listed.excludes_mono` | Language.Explain | `excludesB_mono`, `Mono` |
| `Listed.explain_sound` | Language.Explain | `shrink_sound`, `shrink_minimal` |
| `Language.Examples.Correlation.explained` | Language.Examples | through `explain` (distance 2) |

**The theory itself (S1–S3) has no compiled user anywhere in the release.**

- `essential_iff_forall_support`, `recorded_iff_support`, `excludes_relevant` and
  `determined_of_support` are used by nothing.
- Neither is `shrink_isSupport`, the one theorem saying the executable part computes a support.
- `shrinkC_snd` (the filter's cost) has no compiled user. `Explain`'s docstring cites it for its
  cost "by inspection".

Several modules cite Support **in prose only**:

1. **`Cascade.Answer.Scope`.** Its docstring explains its ablations by "alternative supports, in the
   sense of `Cascade.Support`".
2. **`Cascade.Answer.RelationalScope`.** Its docstring asserts that the kept family "is the family
   `Γ_S` of a premise set `S` in `Cascade.Support`", and that `restsOnAdded` "says that no support of
   the exclusion lies inside the premises that were not added (`Cascade.Support.recorded_iff_support`)".
   No theorem in the release states this. The experimental proof is
   `B1A06.ScopeConverse.relational_label_iff` ([memory] zyx5xx85, exp:00b8867f).
3. **`Cascade.Language.Explain`.** Its docstring says the explanation has "the form `Cascade.Support`
   proves appropriate". But `Explanation.Sound` states minimality in list and Boolean terms, and the
   release never proves that `explain` returns an `IsSupport`, although `shrink_isSupport` would give
   it almost directly.

## 4. Organization: what I criticize, and why

1. **The adopted theory and the code that uses it are not joined.**
   - The public "what does this answer rest on" facility is `Cascade.askScoped` /
     `Cascade.Answer.Scope`. It is built at the level of settings: it compares the setting's
     answers with fewer premises (`scopeOf`, `ablate`, `Ablation.needed/dispensable`).
   - It never mentions `Excludes`, `IsSupport` or `Essential`. Its meaning in Support's terms lives in
     docstrings and in experimental research.
   - So the release has two theories of "rests on", and only prose joins them. This matters for
     readers: `Ablation.needed` *is* essentiality, and `restsOnAdded` *is* "no support among the
     unadded premises". The release lets you believe that, but does not let you use it.
   - I proved the general bridge [ws-checked] (§5). With the experimental `FamCat` instances, it
     closes the gap for relational and supplied questions.
2. **The general lemma is missing, so each use re-derives it.**
   - "Removing premises keeps the whole answer field iff the complement of the full field stays
     excluded" covers all three verdicts uniformly, including *underdetermined*. The release has
     only the *determined* special case, as the docstring remark after `recorded_iff_support`.
   - Without that lemma, `RelationalScope` cannot cite Support except in prose.
   - The memory re-proved the mechanism inside a scope-specific file (`B1A06.ScopeConverse.run_eq_iff`),
     and the determination special case separately ([memory] mhj957dy).
   - It belongs in `Cascade.Support`, as `field_eq_iff_excludes_compl` (§5).
3. **The import is pointed the wrong way, and is loose.**
   - Support imports `Cascade.Supply` only to state `famOf_eq_fam` (by `rfl`). The conceptual order
     is the reverse: Supply's premise record `famOf` is `fam` at `P := M → Prop`.
   - `Cascade.Supply.withdraw_field_sup` is `field_anti` specialized to `List.erase`.
   - Better: define `famOf` as `fam` (or move `fam`/`Excludes` to `Cascade.Answer.Field` or a small
     `Cascade.Support.Basic`), and have Supply import it.
   - Cost: renames nothing, changes one definition body, and may shift `rfl` proofs in Supply.
   - Exposure: none in the public API.
4. **The verdict ↔ field fact sits in the wrong module.**
   - Comparing verdicts is comparing fields because `Verdict.ofPoss` is injective. The release proves
     this as `Cascade.Verdict.toPoss_ofPoss` in **`Cascade.Reference.Varying`**, a reference module,
     not in `Cascade.Verdict`.
   - The converse of `Cascade.Language.Question.verdict_eq_of_field_eq` is not in the release. I
     proved it [ws-checked] as `verdict_eq_iff_field_eq`.
   - Anyone connecting Support to a setting needs both, and finds neither near `Verdict`.
5. **Executable coverage is lopsided.** The module decides exclusion and computes one support. It
   has none of the following:
   - a decision procedure for `Essential`, which is trivial (I give `essentialB`, [ws-checked]);
   - a decision procedure for `Relevant`. It is polynomial over a listed background: I proved the
     characterization in this workspace ([ws-checked] `relevant_iff_maximal_witness`, §5); only the
     list-level procedure remains (M5);
   - an enumeration of supports (experimental factorial version: [memory] mm8vz2jk; an
     output-polynomial version is hypergraph dualization, open);
   - a counted cost for `excludesB`. `shrinkC` counts tests, not table checks, so `Explain`'s cost is
     "by inspection".
6. **`explain` returns supports but does not say so in Support's language.**
   - `Explanation.Sound` restates single-deletion minimality over lists.
   - `Listed.excludes_iff` re-proves the content of `excludesB_iff` over tables.
   - One lemma, `explain_isSupport` (M1), would replace the restatement with the theory's own notion,
     and give the user `essential_iff_forall_support` and the other theorems for free.
7. **The hull connection is missing.**
   - `Cascade.Family.Hull` (`hull_gc`, `twoSearch_exact_iff`) is adopted, and its instance
     "(Essential, Relevant) = hull of the support family" is proved experimentally
     ([memory] jy5y4g54).
   - With it, the release would say *why* essential/relevant lose information: the hull decides
     withdrawals exactly when the support is unique.
   - That is the most useful fact for anyone tempted to report only essential premises.
8. **Smaller points.**
   - `determined_of_support` is misnamed. Its hypotheses do not involve `IsSupport`: any `S ⊆ C` that
     excludes the other answers will do. A name such as `determined_of_excludes_sub` would say what it
     proves.
   - The S3 countermodels sit in a "theory"-layer module, although the library has a "case" layer.
     This is defensible: they are short, and the docstring's "What does not hold" paragraph depends on
     them.
   - `Essential` builds in `Excludes X C`, while `Relevant` does not. When `C` does not exclude, both
     are empty, but for different reasons. Fine, but worth a sentence in the docstring.
   - The name "Support" sits next to "Supply" in the same namespace tree, and clashes with Mathlib's
     `Function.support`/`Finsupp.support` in prose. A teacher should flag it.

9. **Mathlib already has the order theory** (architect-7, [ws-checked by the architect in scratch]).
   - `IsSupport` is `S ⊆ C ∧ Minimal (Excludes …) S`.
   - `isSupport_iff_single` follows from `Set.minimal_iff_forall_sdiff_singleton` (with `Excludes.mono`).
   - `exists_support` follows from `exists_minimal_le_of_wellFoundedLT` on `Finset P`.
   - Restating through `Minimal` costs one import (`Mathlib.Order.Minimal`) and shortens S2.
   - `field_anti` re-proves `Cascade.Answer.Field.mono`; `Supply.withdraw_field_sup` is `field_anti` after `famOf_eq_fam`.

## 5. Lean written in this workspace (with `lean_check` results)

**`ce22/Bridge.lean`.** `lean_check`: ok, no warnings, 13 declarations; axioms `propext`,
`Classical.choice`, `Quot.sound` (standard; no `sorryAx`). Namespace `CE22.SupportBridge`.

- `field_eq_iff_excludes_compl : R ⊆ C → (Field (fam R) q = Field (fam C) q ↔ Excludes (Field (fam C) q)ᶜ R)`
- `excludes_compl_field : Excludes (Field (fam C) q)ᶜ C`
- `field_eq_iff_support` (Finset): the field is kept ⇔ some support of the complement's exclusion
  lies inside the kept premises
- `field_eq_diff_iff_not_essential` (any `C`, `p ∈ C`): removing `p` keeps the field ⇔ `p` is not
  essential. **This characterizes the scope report's ablation lines**, which the memory records as
  not characterized (zyx5xx85, "Ablation lines are not characterized").
- `determined_iff_support_inside` (Finset), the determination form; it re-derives [memory] mhj957dy
- `determined_diff_iff_not_essential`, the determination form of single removal
- `isSupport_iff_minimal : IsSupport X C S ↔ Minimal (fun T => T ⊆ C ∧ Excludes X T) S`
- `essentialB`, `essentialB_iff`, `essentialsB`, `mem_essentialsB`: an executable essentiality test
  over a listed background, proved equal to `Essential`. Deciding every premise takes `|C|+1` calls
  of `excludesB` if the full-catalogue result is shared; `essentialsB` as written recomputes it, so
  it makes `2|C|` calls.

**`ce22/Relevance.lean`.** `lean_check`: ok, 1 declaration, same axioms. Namespace
`CE22.Relevance`.

- `relevant_iff_maximal_witness (C : Finset P) : Relevant X ↑C p ↔ p ∈ C ∧ ∃ m ∈ base, q m ∈ X ∧ ¬ prem p m ∧ (m's compliance set {r ∈ C | prem r m} is ⊆-maximal among witnesses)`.
  - No hypothesis that `C` excludes is needed.
  - Proof (⇒): take a witness to the failure of `S \ {p}`, and lift it to a witness of maximal
    compliance-set cardinality. It must violate `p`, otherwise it would lie in `fam S`.
  - Proof (⇐): `insert p T(m)` excludes by maximality. Any support inside it contains `p`, because
    `T(m)` itself does not exclude.
  - This is the formal core of [memory] fmp8x8y8 (argued there).
  - It **corrects the architect's expectation** that relevance is hard. Its hitting-set reading is
    right, but the general NP-hardness results are for transversals containing a given *set* or of a
    given size. Single-vertex membership in some minimal transversal is easy: once the edges are
    minimized, every vertex lying in an edge lies in some minimal transversal.

**`ce22/VerdictField.lean`.** `lean_check`: ok, 3 declarations, same axioms. Namespace
`CE22.VerdictField`.

- `ofPoss_injective`; this duplicates the release's `Cascade.Verdict.toPoss_ofPoss` (in
  `Cascade.Reference.Varying`)
- `verdict_eq_iff_field_eq (q : Question σ) : q.verdict Γ = q.verdict Γ' ↔ q.field Γ = q.field Γ'`

Putting them together, for a relational question:

- a scope comparison "same verdict with kept premises `K`" is a field equality
  (`verdict_eq_iff_field_eq`);
- that is an exclusion of the complement of the full field (`field_eq_iff_excludes_compl`), over the
  family `mem_keepConstraints_denote` describes;
- so `Ablation.needed` ⇔ essential (`field_eq_diff_iff_not_essential`).

What I did **not** write is the relational glue, M2 in §7: identifying `RelationalAsk`'s answer
field with `Cascade.Answer.Field` over `fam`. The experimental `relationalFamCat` (zyx5xx85) already
does this, so M2 is a short composition once that is adopted.

## 6. For the archivist: new, re-derived, already held

- **Probably new (as far as my searches went):**
  - the ablation characterization (`field_eq_diff_iff_not_essential`, plus `verdict_eq_iff_field_eq`),
    which answers the gap zyx5xx85 names;
  - `isSupport_iff_minimal` (Mathlib bridge);
  - `essentialB` with its correctness theorem (the architect proved one independently);
  - `relevant_iff_maximal_witness`, the formal proof of fmp8x8y8's argued claim;
  - the architectural finding that S1–S3 have no compiled user in 1.0.1, with the three prose-only
    citations of §3.
- **Re-derived (cite the earlier record, not this):**
  - `determined_iff_support_inside` = mhj957dy;
  - `field_eq_iff_support` = the mechanism of `B1A06.ScopeConverse.run_eq_iff` (zyx5xx85);
  - `ofPoss_injective` = `Cascade.Verdict.toPoss_ofPoss` (release).
- **Held in memory, relevant here and still experimental:**
  - bb9ba6qb (the module's own account);
  - drc2nte8 (countermodels), h46a43va (infinite), gkhdn63j (recorded vs added);
  - pe75kswv / yvt587dt (withdrawal survival, transversals);
  - mm8vz2jk (filter reaches every support), fmp8x8y8 (relevance polynomial, argued);
  - v9f6hrys / jy5y4g54 (hull);
  - gktm4c9c (question relevance as a pair catalogue) and objection b27te9rw: slot-instance
    "essential" in Book I §14.3 matches **relevance**, not essentiality, outside the pair-catalogue
    reading. A teacher should not repeat Book I's analogy unqualified.
  - des3y955 (but-for/NESS causes).
- I wrote nothing to the memory (study rules).

## 7. Missing results, stated for a formalizer

Each ID matches `missing_results` in `structure.json`.

- **M1 `Listed.explain_isSupport`.** For `L : Listed σ`, question `q`:
  - if `explain = .determined a S W`, then `IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true) (·.answer q) {b | b ≠ a} {i | i < L.constraints.length} {i | i ∈ S}`;
  - similarly for `.noAdmissible c` with `X = univ`;
  - and for `.underdetermined ws S` with `X = {b | no witness for b}`.

  Route: `excludes` unfolds to `excludesB`, then `shrink_isSupport`, plus the fact that
  `{i | i ∈ List.range n} = {i | i < n}`. Routine.
- **M2 Scope ablation ⇔ Essential.** For a premise-family catalogue (`B1A06.ScopeConverse.FamCat`,
  to be adopted), for an answered reply `a` and `i < size q`:
  - `ablate C p q a i = .needed b` for some `b` ⇔ `Essential (base q) (prem q) (ask q) (Field (fam (range size)) (ask q))ᶜ (range size) i`;
  - `= .dispensable` ⇔ not essential.

  Route: `field_eq_diff_iff_not_essential`, injectivity of `enc`, and `keep q (allBut i)` ↔
  `range size \ {i}`. Routine once FamCat is in the release.
- **M3 Adopt** `B1A06.ScopeConverse.label_iff` with the relational and supplied instances
  (zyx5xx85; relational has no `notAnalysed` case by s9a6dfqt).
- **M4 `withdraw_survives_iff`** (Finset `C`, any `Y`): `Excludes X (C \ Y) ↔ ∃ S, IsSupport X C S ∧ Disjoint S Y`.
  A corollary of `recorded_iff_support`; experimental in pe75kswv/yvt587dt.
- **M5 `relevantB` and `relevantB_iff`.** The mathematics is done ([ws-checked]
  `CE22.Relevance.relevant_iff_maximal_witness`). What remains is the list procedure:
  1. compute `T m = C.filter (prem · m)` for the witnesses `m ∈ bs` with `X (q m)`;
  2. keep the `m` whose `T m` is not strictly contained in another witness's;
  3. answer `decide (p ∈ C) && ∃ such m with !prem p m`.

  Prove it equal to `Relevant` by `relevant_iff_maximal_witness` plus list/Finset glue. Cost is
  `O(|bs|²·|C|)`. Routine.
- **M6 counted `excludesB`.** A twin returning the number of premise and answer evaluations
  (≤ `|bs|·(|S|+1)`), and the composed bound for `shrink (excludesB …)`: ≤ `|C|·|bs|·(|C|+1)`. This
  turns `Explain`'s "cost by inspection" into a theorem.
- **M7 support enumeration.**
  - Correct: run `shrink` over all permutations (mm8vz2jk; factorial).
  - Open: output-polynomial enumeration. The supports are the minimal transversals of the
    complements of the maximal witness sets, i.e. hypergraph dualization (Fredman–Khachiyan,
    quasi-polynomial).
- **M8 hull.** `Cascade.Family.hull (supportFam C) = (Essential …, Relevant …)` for finite `C` that
  excludes (experimental jy5y4g54 `hull_supportFam`), so that the adopted two-search theorem speaks
  about supports.

## 8. For an investigator who wants to use this

**What it gives you.** You have a finite list of candidate states and a finite list of Boolean
constraints, and you want to explain why some answers are ruled out.

**Smallest sound entry.**

1. Represent states as `bs : List M`, constraints as `prem : P → M → Bool`, the question as
   `q : M → A`, and the answers to explain as `X : A → Bool`.
2. `excludesB bs prem q X C` decides exclusion (`excludesB_iff`).
3. `shrink (excludesB bs prem q X) [] C` returns one support (`shrink_isSupport`).
4. `essentialsB` (this workspace) returns the essential premises (`mem_essentialsB`).
5. If your states are finite relational tables and your constraints are sentences of the general
   language, use `Cascade.Language.Listed.explain` instead: it also handles the three verdicts and
   gives witnesses.
6. For the library's own questions (relational, supplied, polar) with tagged premises, use
   `Cascade.askScoped`. Its reports mean support locations ([memory] zyx5xx85, experimental) and
   ablation = essentiality (§5 [ws-checked], general form).

**What you must carry (obligations and cautions).**

- **Finiteness of the catalogue.** Without it there may be no support (`Infinite.no_support`).
- **Monotone test.** If you write your own test for `shrink`, you must prove `Mono`. `excludesB`
  comes with it.
- **The exclusion set `X` is part of the question.** "Essential" is essential *to excluding `X`*.
  For a determined answer `a`, use `X = {b | b ≠ a}`. For an underdetermined field `F`, use `X = Fᶜ`.
  Using the whole field's complement makes the explanation match the verdict
  (`field_eq_iff_excludes_compl`).
- **Witnesses for determinations.**
  - A support of "not `b`" explains *determined `a`* only with a member of the full family; conflicting
    premises exclude everything (`conflict_excludes_everything`, `determined_of_support`).
  - Possible answers are never supported by premises: give a witness state.
- **Supports are not unique, and the one returned depends on list order.**
  - Do not present it as "the reason".
  - Report essential premises (in every support) and, when you can, relevant premises (in some
    support).
  - Removing two inessential premises together can still lose the exclusion (`Alternatives`), so
    "inessential" never means "safe to drop". Safe joint drops are exactly the sets that miss some
    support (M4).
- **Cost.**
  - One exclusion test costs `O(|bs|·|S|)`.
  - One support costs `|C|` tests (`shrinkC_snd`).
  - All essential premises cost `|C|+1` tests.
  - Relevance is polynomial (`O(|bs|²·|C|)`) by maximal witnesses; it is proved in this workspace,
    and the list procedure is M5.
  - Listing all supports can be exponential in output (M7).

**What you need not rebuild.** The theory (S1–S2) is fully generic (arbitrary types, `Set`-valued
premises), so you can instantiate it with your own `base`/`prem`/`q` and get, at no further cost:

- existence of supports;
- essential = in every support;
- relevant premises suffice;
- recorded versus added.

**What you cannot get from the release today.**

- a theorem that `explain`'s output is an `IsSupport` (M1);
- a theorem that `askScoped`'s labels and ablations mean support facts (M2/M3);
- executable relevance (M5; the characterization is in this workspace);
- counted cost (M6);
- support enumeration (M7).

## 9. Specialist input (architect-7, `ce22/architect/report.json`)

I dispatched `cascade-architect` (TRACE/CRITIQUE/APPLY, focused) independently. Its report is an input,
and where it differs from my reading I say so.

- **Agrees with me:**
  - `Cascade.Answer.Scope` is the one real unconnected parallel;
  - `shrink_isSupport` has no users;
  - `explain_sound` re-derives minimality in list terms, and `Listed.excludes_iff` restates
    `excludesB_iff`;
  - the smallest application entry is `excludesB`, `shrink`, `shrink_isSupport`;
  - an essentiality test is easy (it proved its own `essentialB_iff` too).
- **Adds:**
  - the Mathlib restatement (§4.9);
  - `essential_iff_witness`: `p` is essential iff some situation answering in `X` violates `p` and
    no other premise of `C`;
  - `relevant_iff_pivot`;
  - a review of the nearby notions that are **not** parallels: `Cascade.Substitution.Indispensable`,
    `Form.Joint.JInput.Essential`, the syntactic relevance closure in `Inquiry.Closure`,
    `Cascade.Reference.relevantKeys`, `Supply.Frame.Matters`, `Cascade.Sufficiency.SuffOn`;
  - hand-made single-deletion countermodels (`Organization.Indispensable.drop_*`,
    `Inquiry.Examples.drop_remote_unsound`) whose restatement through Support would be packaging only;
  - the suggestion `fam_insert : fam (insert p S) = restrict (fam S) (prem p)`, to tie Support to
    `Family.restrict` and `famOf_cons`.
- **Disagreement on relevance.** The architect expected no polynomial procedure for relevance. That
  is contradicted by `relevant_iff_maximal_witness` (§5), which I proved.
- **A refinement I accept.** The architect points out where Scope and Support part:
  - Scope compares `askWith` results, which may refuse (`notRun`), and refusal has no Support
    analogue;
  - `needed b` names a replacement answer, so the bridge needs a functional, field-encoding setting.

  This is what `FamCat` assumes (zyx5xx85). My lemmas are stated at field level and do not cover
  refusals.
- **Not checked by the architect:** `Cascade.Exact`, `Cascade.Approximation`, most of
  `Inquiry.*`/`Form.*` (name searches only). So "no other parallel" is a reading of the modules it
  opened, not an exhaustive one.

## 10. What I could not establish

- I did not prove M2 in the relational setting itself. I proved the general lemmas, and rely on the
  experimental `relationalFamCat` for the instance.
- M5: the characterization is proved; the list-level `relevantB` and its equality proof are not
  written.
- My statement that S1–S3 have no compiled user rests on the served reference index. It covers the
  release's own modules, not workspaces or experimental sources.
- I did not run case-bank draws or obtain independent review, so nothing here is an accepted
  conclusion.
