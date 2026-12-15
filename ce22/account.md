# `Cascade.Support`: how the theory is built, what depends on it, and what an application needs

Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Source: `LEAN/Cascade/Support.lean` (sha256 `4ba11365…c7ecd4`). Commission CE-22.

## 0. How to read this, and the schema of `structure.json`

This account is written for four readers: a teacher, a formalizer, an archivist and someone building an application. Sections 1–3 describe the mathematics. Section 4 covers what depends on the module. Section 5 gives the criticism, section 6 what an application needs, and section 7 the missing results, stated precisely. Section 8 lists what I could not establish.

The two kinds of evidence are kept apart throughout:

- **compiled**: dependencies taken from the release's reference index (`trace_dependencies`, which reports itself complete);
- **prose**: claims made in docstrings or in the Book that no compiled declaration supports.

`ce22/structure.json` contains these top-level keys:

- `module`: path, hash, imports, the external declarations actually used, and imports or opens that are never used.
- `declarations[]`: one object per declaration in `Cascade.Support`, with these fields:
  - `name`, `kind` (def or theorem);
  - `layer`: one of `set-theory`, `countermodel`, `executable`, `bridge`;
  - `section`: one of `families`, `exclusion`, `supports`, `deletion-filter`, `listed-exclusion`, or a countermodel namespace;
  - `summary`;
  - `uses`: in-module dependencies that matter, with short names under `Cascade.Support.` unless fully qualified;
  - `hypotheses`: finiteness or decidability assumptions;
  - `external_compiled_users`: declarations outside the module that refer to it.
- `importers[]`: the modules that import `Cascade.Support`, with what each uses and does not use.
- `prose_only_dependents[]`: modules or Book passages that cite the theory without importing or using it, and the status of each claim in the release.
- `homonyms[]`: words in this module that mean something else elsewhere in Cascade.
- `workspace_lean`: the Lean I wrote and its check result.
- `missing_results[]`: results a formalizer could add.
- `research_records_cited[]`: CascadeResearch ids referred to in this account.

## 1. What the theory is (for the teacher)

**The setting.** We have:

- situations `M` and a background family `base : Set M`;
- premises `P`, where each premise is read as a condition `prem p : M → Prop`;
- a question `q : M → A`.

A set of premises `S` admits the family `fam S = {m ∈ base | ∀ p ∈ S, prem p m}`. More premises admit fewer situations (`fam_anti`), so the answer field `Field (fam S) q = q '' fam S` can only shrink as premises are added (`field_anti`).

**Exclusion is the central notion.** `Excludes X S` holds when no situation admitted by `S` answers in `X`. Equivalently, the field is disjoint from `X` (`excludes_iff_field`). The three verdicts of Cascade can all be read as exclusions:

- *No admissible situation* means excluding every answer (`excludes_univ_iff`).
- *Determined `a`* means excluding every answer other than `a`, together with having at least one member (`determined_iff_excludes`).
- *Possible `b`* is not an exclusion at all. It needs a witness.

Exclusion is **upward closed** in the premises (`Excludes.mono`). The premise sets that exclude `X` therefore form an up-set in `Set P`, and that up-set is described by its minimal elements.

**Three notions, relative to a catalogue `C`:**

| notion | definition | reading |
|---|---|---|
| `IsSupport C S` | `S ⊆ C`, `S` excludes, and no proper subset of `S` excludes | a minimal reason |
| `Essential C p` | `C` excludes and `C \ {p}` does not | "but-for": removing this premise alone breaks the exclusion |
| `Relevant C p` | `p` lies in some support | it takes part in some minimal reason |

**What holds for a finite catalogue:**

- Minimality can be checked one deletion at a time (`isSupport_iff_single`; this needs no finiteness).
- Every excluding subset contains a support (`exists_support`).
- Essential = in every support (`essential_iff_forall_support`).
- The relevant premises together still exclude (`excludes_relevant`).
- **Recorded versus added:** a sub-catalogue `R` excludes iff some support lies inside `R` (`recorded_iff_support`). So an exclusion "rests on added supply" exactly when every support meets the added premises.

**Three things that fail, each with a proved countermodel.** These are the best teaching material in the module.

1. **Alternatives** (`Alternatives.alternatives`). Two premises each say "not 2". Each one alone is a support, neither is essential, and removing both loses the exclusion. *Lesson:* "not essential" does not mean "dispensable".
2. **Synergy** (`Synergy.synergy`). Two premises that exclude only together. Both are essential, and neither excludes alone.
3. **Infinite catalogue** (`Infinite.*`). Premise `n` says `m ≥ n`. The whole catalogue excludes everything, but there is no support. So no premise is essential, even though every premise is vacuously in every support, and the relevant premises (there are none) do not exclude. *Lesson:* all the finite theorems really need finiteness.

**The emptiness trap** (`conflict_excludes_everything`, `determined_of_support`). Conflicting premises exclude every answer, so they would "support" any determination. A support explains `determined a` only together with a member of the full family.

**The executable part.** `shrink test [] C` is the deletion filter. It walks the list once and drops a premise whenever the test still passes without it.

- For a monotone test, the output passes the test and no element can be dropped (`shrink_sound`, `shrink_minimal`).
- It costs exactly one test per candidate (`shrinkC_snd`).
- `excludesB` decides `Excludes` over a listed background with Boolean premises (`excludesB_iff`). Combined with `shrink`, it computes a support (`shrink_isSupport`).

This is the textbook deletion-based extraction of one minimal subset of a monotone predicate, the same algorithm used for minimal unsatisfiable subsets in SAT. The conflict case is literally a minimal unsatisfiable subset. That connection is my own reading, not checked against the library.

## 2. How the module is built (dependency architecture)

There are four layers. Within each one, the arrows run downward.

```
Field, Field.Determined (Cascade.Answer.Field)     Supply.famOf (Cascade.Supply)
            │                                            │ (only through famOf_eq_fam, proved by rfl)
            ▼                                            ▼
 [families]  fam ── fam_anti ── field_anti, fam_empty_premises, famOf_eq_fam
            ▼
 [exclusion] Excludes ── excludes_iff_field, Excludes.mono, excludes_univ_iff,
             determined_iff_excludes, conflict_excludes_everything, determined_of_support
            ▼
 [supports]  IsSupport, Essential, Relevant ── isSupport_iff_single ── exists_support (Finset)
             ├─ essential_iff_forall_support, excludes_relevant, recorded_iff_support
             └─ countermodels: Alternatives, Synergy, Infinite
 [executable] shrink, Mono, shrink_spec ─ shrink_sound, shrink_minimal; shrinkC ─ shrinkC_fst/snd
 [bridge]    excludesB ─ excludesB_iff (to Excludes) ─ excludesB_mono ─ shrink_isSupport (to IsSupport)
```

- **Inputs from the rest of Cascade.** Only `Cascade.Answer.Field`, `Field.Determined` and `Cascade.Supply.famOf` are used. `famOf` appears only in `famOf_eq_fam`, which is proved by `rfl` and has no users. The module imports `Cascade.Supply`, which brings in `Cascade.Family` and the whole act and trace theory, and it opens `Cascade.Family` without using any of it.
- **Finiteness hypotheses.** Every finiteness theorem takes the catalogue as a `Finset P` with `[DecidableEq P]`, while the definitions are stated over `Set P`.
- **Axioms.** These are the standard ones only. My bridge file, which builds on the module, audits to `propext`, `Classical.choice` and `Quot.sound`.

## 3. Where it sits in the research memory (for the archivist)

The adopted content of the module is recorded as:

- `bb9ba6qb`: supports, essential and relevant premises;
- `drc2nte8`: alternatives, synergy and emptiness;
- `h46a43va`: the infinite countermodel;
- `gkhdn63j`: `recorded_iff_support`;
- `k86mkqf9`: a note that §12.4's `explain` is this theory made executable.

Extensions that exist only on experimental commits and are **not in release 1.0.1**:

- withdrawal (`pe75kswv`, `yvt587dt`): a withdrawal keeps the exclusion iff some support avoids it; killing sets are the transversals of the supports;
- the family hull (`v9f6hrys` argued, `jy5y4g54` formal): Essential is the intersection of the supports and Relevant is their union;
- `shrink` reaches every support under some ordering (`mm8vz2jk`);
- relevance is polynomial over listed backgrounds (`fmp8x8y8`, argued);
- scope labels are support locations (`y7emnf8y`, `zyx5xx85`);
- a causal reading (`des3y955`).

There is also an open objection, `b27te9rw`, to Book I's analogy between essential slot instances and essential premises.

I wrote nothing to the memory. Archivist: the compiled-dependency facts in §4 are, as far as `research_on` showed me, not recorded anywhere, and they would be worth a card.

## 4. What depends on it

The compiled evidence comes from `trace_dependencies used_by`, transitive, which reports itself complete over 23,580 declarations.

- **`Cascade.Language.Explain` is the only compiled consumer outside the module.** It uses only the executable layer:
  - `shrink`, `shrink_sound`, `shrink_minimal`;
  - `excludesB` (wrapped as `Listed.excludes`);
  - `excludesB_mono` and `Mono`.

  Transitively this reaches `Listed.explain`, `Listed.explain_sound` and `Cascade.Language.Examples.Correlation.explained`.
- **`BookI.Families`** imports the module as an aggregator and uses no declaration from it.
- **The set-theoretic theory has no compiled user outside its own file.** This covers `IsSupport`, `Essential`, `Relevant`, `exists_support`, `essential_iff_forall_support`, `excludes_relevant`, `recorded_iff_support`, `determined_of_support` and `shrink_isSupport`.
  - `explain_sound` states minimality in its own list and Boolean vocabulary and never concludes `IsSupport`.
  - `explain`'s docstring cites `determined_of_support` and `Alternatives.alternatives` in prose only.
- **Prose-only dependents.** None of these modules imports `Cascade.Support`:
  - `Cascade.Answer.Scope` justifies "`restsOnAdded` with every ablation `dispensable` is consistent" by alternative supports.
  - `Cascade.Answer.RelationalScope` asserts that the kept question is `fam S` and that `restsOnAdded` means no support lies in the unadded premises, citing `recorded_iff_support`.
  - `Cascade.Answer.PolarScope` asserts that the kept question is "the family Γ_S of `Cascade.Support`".
  - None of these identifications is a theorem in 1.0.1. The scope modules prove their own `scope_*` and `ablation_*` contracts directly from `Setting.askWith_sound`, without exclusions.
  - Book I §9.3–9.5 and Chapter 15 present the theory and the scope report as one story.

## 5. Criticism of the organization

1. **The theory that gives the module its name is a leaf with no consumers.** The only part the rest of Cascade compiles against is a generic list algorithm (`shrink`) and a Boolean exclusion check. The concepts the Book teaches (support, essential, relevant, recorded/added) carry no weight in any compiled proof outside the file. The connection to the scope report, which is the place the Book says this theory matters, exists only in docstrings. This is the main architectural fact: **the relationship between `Cascade.Support` and the rest of Cascade is asserted, not proved.** Experimental branches have proved parts of it (`y7emnf8y`, `zyx5xx85`), but they were not adopted.
2. **`shrink_isSupport` is the bridge, but its only consumer goes around it.** `explain_sound` re-derives minimality from `shrink_sound` and `shrink_minimal`, so the guarantee a user would want ("the returned support is an `IsSupport`") is not stated. I proved it for the `determined` clause (§7). It follows from `explain_sound` with no change to the procedure, which shows the gap is one of statement, not of mathematics.
3. **The import points the wrong way.** `Support` imports `Supply`, including its traces, frames, withdrawal and missing-meaning material, for one unused `rfl` lemma. The natural dependency runs the other way. `Supply`'s §3 says "withdrawal needs provenance", and the withdrawal theorems (`pe75kswv`) are support theory. `Support` needs only `Cascade.Answer.Field`. The `open Cascade.Family` is never used.
4. **Set-valued definitions with Finset-valued theorems.**
   - `IsSupport`, `Essential` and `Relevant` are stated over `Set P`; every positive theorem takes `C : Finset P`.
   - `Relevant` quantifies over `Set`-supports, while `exists_support` produces `Finset`-supports.
   - `IsSupport` depends on `C` only through `S ⊆ C`. Its minimality condition does not mention `C`, whereas `Essential` depends on `C` itself.

   None of this is wrong. But a user must coerce between the two forms constantly, and the definitions hide the fact that a support is just a minimal element of an up-set lying inside `C`. Mathlib already has the vocabulary for that: `Minimal`, and upper sets. I proved `isSupport_iff_minimal` to make the connection.
5. **Names that collide.**
   - `recorded_iff_support` uses "recorded" for *all unadded premises*, while `Cascade.Answer.Status.recorded` tags only some of them. Book I §9.5 has to explain this.
   - `Essential` is also `Form.JointPotential.Essential`, a different notion: single-flip sensitivity at one member. Objection `b27te9rw` shows that the Book's analogy between the two fits *Relevant*, not *Essential*.
   - `Support` is also `Cascade.Language.Canonical.Support`, a structure on tables, and the `*Support` definitions in `Language.Locality`.
   - `Mono` is a bare generic name in a theory namespace.

   I would rename them to `unadded_excludes_iff_support`, keep `Essential` but qualify the Form version (for example `EssentialInstance`), and use `Support.MonoTest`.
6. **Lists, not sets, in the executable layer.** `Mono` is monotonicity under list membership. The test receives lists with duplicates and an arbitrary order. That is sound, but the output depends on the order (it is one support among possibly several). Only `mm8vz2jk`, which is experimental, says that every support can be reached under some order. `shrinkC_snd` counts tests, not the cost of each test, and `Explain` admits it has no counted twin.
7. **No enumeration and no decision procedure for `Essential`/`Relevant`, even though those are the notions the Book teaches.** `Essential` over a listed background is decidable directly, by `|C|` calls to `excludesB`. No release lemma says so. `Relevant` is polynomial only by an argued claim (`fmp8x8y8`).

What is good: the countermodels are exactly the right ones and are proved, the finiteness hypothesis is shown to be necessary, and the treatment of the emptiness trap is careful and reused correctly in `Explain` through its witness.

## 6. What an application needs (for the investigator)

To use this mathematics you must supply:

1. **A background family and a premise catalogue.**
   - Situations `M` with `base : Set M` (or a `List M` for the executable path).
   - Premises indexed by a type `P` with `DecidableEq P`, each a condition `prem : P → M → Prop` (or `→ Bool` for execution).
   - The catalogue as a `Finset P` or `List P`. **It must be finite.** `Infinite.*` shows that the theory breaks otherwise.
2. **A question `q : M → A` and the answer set `X` to be excluded.** For a determination, `X = {b | b ≠ a}`. For "no admissible situation", `X = univ`.
3. **A witness for any positive claim.** Exclusion never certifies that something is possible or determined. Carry a member of the full family alongside the support (`determined_of_support`), as `Listed.explain` does.
4. **For computation:** a listed background (`bs : List M`), Boolean premises, and a Boolean `X`. Then:
   - `excludesB` decides exclusion (`excludesB_iff`);
   - `shrink (excludesB …) [] C` returns one support (`shrink_isSupport`), using exactly `|C|` exclusion tests, each costing `|bs|·|S|` premise evaluations.
   - To test whether `p` is essential, check `excludesB … (C.erase p)`. The correctness of that check is `essential_iff_forall_support` together with `excludesB_iff`. It is not packaged as one lemma.
5. **For "does this rest on added supply?":** split the catalogue into `R` (unadded) and the rest, and use `recorded_iff_support`. Do not read a per-premise ablation as the answer: alternative supports make every single ablation "dispensable" while the joint removal still matters.
6. **Do not rely on the scope-report bridge in 1.0.1.** If your application wants "`askScoped` says `restsOnAdded` ⇒ no support lies in the unadded premises", that result is not in the release (see §7).
7. **If your data is a relational listed family**, `Cascade.Language.Listed.explain` already does all of this. My lemma `CE22.explain_determined_isSupport` lets you read its `determined` output as an `IsSupport`.

## 7. Lean written, and results still missing (for the formalizer)

**Written:** `ce22/SupportBridge.lean` in workspace `ce22-c531cb`.

**`lean_check` result: ok.** The file elaborates freshly against `1.0.1+lean4.36.0-1657eb89fad5eb75`, with no errors and no warnings. The admission audit passed for 4 declarations, with axioms `propext`, `Classical.choice` and `Quot.sound`, and no `sorryAx`.

- `CE22.listed_excludes_iff`: `Listed.excludes` is `Support.Excludes` over the listed tables.
- `CE22.listed_shrink_isSupport`: the filter exactly as `explain` runs it returns an `IsSupport` within `range n`.
- `CE22.explain_determined_isSupport`: if `L.explain q = .determined a S W`, then `{i | i ∈ S}` is an `IsSupport` of the exclusion of `{b | b ≠ a}` within the constraint indices. The proof uses only `explain_sound`.
- `CE22.isSupport_iff_minimal`: `IsSupport C S ↔ S ⊆ C ∧ Minimal (Excludes …) S`.

**Still missing.** These are stated precisely so they can be proved directly.

1. `explain_noAdmissible_isSupport`: if `L.explain q = .noAdmissible c`, then `{i | i ∈ c}` is an `IsSupport` of the exclusion of `Set.univ` within `range n`.
2. `explain_underdetermined_isSupport`: if the result is `.underdetermined ws S`, then `S` is an `IsSupport` of the exclusion of `{b | ¬∃ W, (b, W) ∈ ws}`. Both should follow from `explain_sound` as in my proof.
3. **Relational scope bridge.**
   - Let `C` be the constraint indices of a relational question, let `R` be the unadded indices, and let the background be the constraint-free model.
   - Suppose `askScoped … = ⟨.answered a _, .restsOnAdded b, _⟩` with `b ≠ a`.
   - Then no `IsSupport C S` of the exclusion of `{x | x ≠ a}` satisfies `S ⊆ R`.
   - The converse also holds, given the setting's soundness (compare `zyx5xx85`). The same statement should be proved for `PolarScope`.
   - This requires first proving the identification "the kept question's family = `Support.fam` of the kept premises" as a theorem.
4. `excludes_diff_iff`: for finite `C ⊇ Y`, `Excludes (C \ Y) ↔ ∃ S, IsSupport C S ∧ Disjoint S Y` (compare `pe75kswv`).
5. `essential_iff_mem_sInter` and `relevant_iff_mem_sUnion`: `Essential` and `Relevant` as the two components of `Cascade.Family.hull` applied to the support family (compare `jy5y4g54`).
6. `essentialB` with `essentialB_iff`: a decision procedure for `Essential` over a listed background, by `excludesB` on `C.erase p`.
7. Housekeeping:
   - move `famOf_eq_fam` into `Supply`, or drop it;
   - make `Support` import `Cascade.Answer.Field` only;
   - remove the unused `open Cascade.Family`.

## 8. What I could not establish

- Whether item 3 of §7 holds as stated for `PolarScope`. Its refusals and report policies may break the clean converse; `s9a6dfqt` covers only the relational case.
- Whether any client outside the release (applications, `Form`, workspaces) uses the set-level theory. The reference index covers adopted modules only.
- Clauses 1 and 2 of §7 for `explain`: I stated them but did not prove them.
- The prior-art identifications (deletion-based MUS extraction; Essential and Relevant as but-for causes and NESS causes, `des3y955`). I did not check these against the library.
- No case-bank draws and no independent review were done, so every judgment here is provisional by the project's own rule.
