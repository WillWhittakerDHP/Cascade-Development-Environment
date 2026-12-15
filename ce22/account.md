# `Cascade.Support`: how it is built, what rests on it, and what an application must carry

Commission CE-22 · release 1.0.1 · build `1.0.1+lean4.36.0-1657eb89fad5eb75` · 2026-12-15 · modes TRACE, COMPARE, CRITIQUE, APPLY · depth: full.

Evidence words follow the return contract. **Proved** means elaborated by `lean_check` with standard axioms only. **Computed** means an instrument's output on stated inputs. **Argued** means prose. **Supplied** means someone else's assumption.

---

## 0. How to read this, and the schema of `structure.json`

Each of the four readers has a part written for them:

| Reader | Read first |
|---|---|
| Teacher | §2 (the theory in one page), §9.T (route, spine, pictures, traps) |
| Formalizer | §6 (criticisms), §9.F (exact statements), Appendix A (the Lean already done) |
| Archivist | §5 (numbered interpretations), §9.A (directions) |
| Investigator / application | §7 (APPLY: entry points, obligations, costs), §9.I |

`ce22/structure.json` is one JSON object with these keys:

* `provenance`: build, hashes, index time, the file hashes read.
* `layers`: the module's six layers, L0–L5 (§3).
* `declarations`: `{name, kind, lines | module, role}`. Lines marked *exact* come from `inspect_definition`. The others were hand-counted against those exact anchors.
* `edges.extracted`: `{id, from, to, kind ∈ statement|proof|body|import, call}`. These are instrument facts.
* `edges.absent_edges_computed`: edges that the used-by lists show **not** to exist. These are computed negative facts within the index's coverage.
* `edges.interpreted`: `{id, from, to, relation, evidence, argument, rests_on}`. These are my mathematical judgements. `argument` points to a paragraph Pn (§5) or Cn (§6) of this file.
* `external_consumers_computed`, `computed_runs`, `lean`, `proposals_for_formalizer`.

Never draw an interpreted edge as if it were an extracted one. The JSON keeps them in separate lists.

---

## 1. Provenance

* Release 1.0.1. Build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Source archive sha256 `aef6620e…68bf2`. Native manifest sha256 `385de380…188e6`.
* Reference index `CASCADE-REF-INDEX-1`, generated 2026-12-07T20:33:22Z, covering 23 580 own constants. Every used-by reply said `complete: true, truncated: false`.
* `LEAN/Cascade/Support.lean` sha256 `4ba11365…7ecd4` (497 lines). `LEAN/Cascade/Language/Explain.lean` sha256 `13825f00…aa30fa`.
* Memory head: not recorded. I read cards with `research_on`, `research_search` and `research_get` on 2026-12-15. The revisions cited are k86mkqf9@2a74263b73a49371 and tsz3v5qw@9e65a2ee4635597b. I wrote nothing to the memory.
* My Lean is `ce22/SupportArchitecture.lean`, sha256 `5ff5f93c…14a56`, in workspace `ce22-b9dfdd`. It is unpublished, per the study rules.

---

## 2. The theory in one page (for anyone)

**Data.** The module works with:

* situations `M` and a background `base : Set M`;
* premises `P`, each read as a condition `prem p : M → Prop`;
* a question `q : M → A`;
* a set `X : Set A` of answers to rule out.

A premise set `S` admits `fam base prem S = {m ∈ base | ∀ p ∈ S, prem p m}`. `S` **excludes** `X` when no admitted situation answers in `X` (`Excludes`).

**One shape for all three verdicts.**

* *No admissible situation* is the exclusion of every answer (`excludes_univ_iff`).
* *Determined `a`* is the exclusion of every other answer **plus a member** (`determined_iff_excludes`).
* *Possible* answers are witnessed by members, never by premises.

**The one property everything uses.** Adding premises keeps an exclusion (`Excludes.mono`). The excluding premise sets therefore form an **up-set** in the lattice of premise sets. Everything in layer L2 is about the minimal elements of that up-set:

* a **support** is a minimal excluding subset of the catalogue `C` (`IsSupport`);
* minimality can be checked one deletion at a time (`isSupport_iff_single`);
* in a finite catalogue, every excluding set contains a support (`exists_support`);
* **essential** (removing that premise alone from `C` loses the exclusion) is the same as lying in **every** support (`essential_iff_forall_support`);
* **relevant** means lying in **some** support, and the relevant premises together still exclude (`excludes_relevant`);
* recorded premises alone exclude iff some support lies inside them (`recorded_iff_support`).

**What fails.** Each failure has its own countermodel in L3:

* Supports need not be unique (`Alternatives`).
* An inessential premise need not be dispensable (`Alternatives`).
* Two premises can be essential together while neither excludes alone (`Synergy`).
* Conflicting premises exclude everything, so a support can "prove" a determination through emptiness (`conflict_excludes_everything`). The repair is a member of the full family (`determined_of_support`).
* In the infinite countermodel there are no supports at all (`Infinite`).

**Executable.** The **deletion filter** `shrink` walks a list once and drops each premise whose removal keeps a monotone Boolean test true. Its output passes the test, and no member can be dropped (`shrink_sound`, `shrink_minimal`). It runs one test per candidate (`shrinkC_snd`). Over a listed background, `excludesB` decides `Excludes` exactly (`excludesB_iff`), so `shrink` computes a support (`shrink_isSupport`). `Cascade.Language.Listed.explain` runs `shrink` to explain a listed verdict.

---

## 3. Constitution (TRACE, downward)

Full table with lines: `structure.json › declarations`.

| Layer | Content | Rests on |
|---|---|---|
| **L0 imports** | `import Cascade.Supply` plus Mathlib Set/Finset/FinCases (E14). | The external notions actually used are `Cascade.Answer.Field` and `Field.Determined` (E12), and `Cascade.Supply.famOf` (E13), which appears only in `famOf_eq_fam`. That lemma has **0 users** (computed). |
| **L1 semantic core** | `fam`, `Excludes`, monotonicity (`fam_anti`, `field_anti`, `Excludes.mono`), and the three verdicts as exclusions. | Set algebra only. |
| **L2 support theory** | `IsSupport`, `Essential`, `Relevant` and six theorems. | **Every proof reaches the data only through `Excludes.mono`** (E6, E18; read in every proof). The chokepoints are `isSupport_iff_single` (used by `exists_support`, `remove_member`, `shrink_isSupport` and the countermodels) and `exists_support`, which is the only finiteness step and is used by `essential_iff_forall_support`, `excludes_relevant` and `recorded_iff_support` (E8–E10). |
| **L3 countermodels** | `Alternatives` (Fin 3), `Synergy` (Bool×Bool), `Infinite` (ℕ). | L1–L2 definitions. |
| **L4 generic filter** | `shrink`, `Mono`, `shrink_spec` (the invariant, ~40 lines), `shrink_sound`, `shrink_minimal`, `shrinkC`, `shrinkC_fst`, `shrinkC_snd`. | **Nothing semantic**: lists and a Boolean test. `Mono` is a list-level restatement of up-closure. |
| **L5 listed instance** | `excludesB`, `excludesB_iff`, `excludesB_mono`, `shrink_isSupport`. | This is where computation (L4) and warrant (L2) meet. `shrink_isSupport` uses `shrink_sound`, `shrink_minimal`, `excludesB_iff`, `excludesB_mono` and `isSupport_iff_single` (E19–E22). |

**Hypotheses and where they are used** (read in the proofs):

* `DecidableEq P`:
  * in `exists_support` and its three corollaries, it is used only to form `Finset.erase` inside the proof;
  * in `shrink_spec`, `shrink_sound`, `shrink_minimal` and `shrink_isSupport`, it is used to state `filter (· ≠ x)`.
* Finiteness (`Finset`):
  * `exists_support` needs `T` finite and leaves `C` an arbitrary set;
  * `essential_iff_forall_support`, `excludes_relevant` and `recorded_iff_support` take `C : Finset`.
* `Mono test` is used once per filter theorem, in the `x = p` branch of `shrink_spec`. That branch is where the dropped candidate is shown to be needed.
* `hne : (fam C).Nonempty` in `determined_of_support` is the emptiness repair.

---

## 4. Upward (TRACE): what depends on it

All counts below are computed with `trace_dependencies(…, direction="used_by")`. `transitive=true` is used where noted.

* `fam` has 39 transitive users. 37 are inside `Cascade.Support`. The 2 outside are `Cascade.Language.Listed.excludes_mono` (distance 3) and `Listed.explain_sound` (distance 4).
* `shrink` has 8 transitive users. The ones outside the module are `Listed.explain`, `Listed.explain_sound` and `Language.Examples.Correlation.explained`.
* `Mono` has 6 users, one of them outside (`Listed.excludes_mono`).
* `excludesB` has 4 users, one of them outside (`Listed.excludes`).
* `shrinkC` has 2 users, both inside.
* **External consumers, complete within the index:** `Listed.excludes`, `Listed.excludes_mono`, `Listed.explain`, `Listed.explain_sound`, `Examples.Correlation.explained`. All are in `Cascade.Language.Explain` or `Cascade.Language.Examples`.
* `Listed.explain` has 2 users (`explain_sound`, `Correlation.explained`). `Listed.explain_sound` has **0 users**.
* **No** declaration outside the module uses `IsSupport`, `Essential`, `Relevant`, `exists_support`, `essential_iff_forall_support`, `excludes_relevant`, `recorded_iff_support`, `determined_of_support`, `shrink_isSupport` or `shrinkC_snd`.

So `Cascade.Support` is a leaf of the compiled architecture. Its semantic theory (L1–L2) warrants nothing outside itself. Its only exported service is the generic filter (L4) and the Boolean exclusion test (L5). `Language.Explain` consumes these and proves its own list-level soundness. Nothing public (`Cascade.ask`, `Cascade.askScoped`, `Cascade.Answer.Scope`) reaches the module.

---

## 5. Interpretation (numbered, for interpreted edges)

**P1. The support theory needs exactly up-closure (proved).**
* `CE22.isMin_iff_single` and `CE22.exists_min` re-prove the L2 theorems for an arbitrary upward-closed `Φ : Set P → Prop`, with no situations, question or answers.
* `CE22.isSupport_iff_isMin` (`Iff.rfl`) shows `IsSupport` is that notion at `Φ = Excludes base prem q X`.
* Conversely, `CE22.represent` shows that **every** up-closed `Φ` *is* an `Excludes`. Take situations to be the premise sets failing `Φ`, let premise `p` hold at `T` when `p ∈ T`, use a constant question, and `X = univ`.

So the L2 layer is the order theory of minimal elements of an up-set, and its generality is exact. `CE22.upClosed_iff_monoQ` shows the up-closure notion is literally `Cascade.Family.MonoQ` (I2).

**P2. Where `q`, `X`, `base` matter (argued).**
* They matter only in L1 and in `determined_of_support`. That is where an exclusion is read as a verdict.
* The emptiness hazard is specific to that reading. An exclusion of `{b ≠ a}` is not a determination of `a` without a member.
* An abstraction of L2 must keep the L1 reading beside it, not replace it.

**P3. Finiteness of the catalogue is not what is needed. Compactness is (sufficiency proved; necessity argued).**
* Define `CompactIn Φ C`: every subset of `C` satisfying `Φ` contains a finite subset satisfying `Φ`.
* `CE22.essential_iff_forall_min_of_compact` and `CE22.relevant_suffice_of_compact` prove the two catalogue-finite theorems under compactness alone.
* Compactness holds in two cases:
  * for finite `C` (`CE22.compactIn_of_finite`);
  * for **any** catalogue, if the set of forbidden situations `{m ∈ base | q m ∈ X}` is finite (`CE22.compactIn_of_finite_bad`).
* Hence `CE22.essential_iff_forall_support_of_finite_bad` and `CE22.excludes_relevant_of_finite_bad` hold for infinite catalogues (I3, I4).
* The release's `Infinite` countermodel has infinitely many forbidden situations, and its exclusion is not compact. The module docstring's moral, "**Finiteness is needed**", is right only if read as "some finiteness". What fails there is compactness.
* `Essential.mem_support` needs no hypothesis at all.
* That compactness is *necessary* for the conclusions is only argued (I5). The conclusion can hold without it in particular instances. See OPENINGS.

**P4. Computation and warrant of `Listed.explain` (proved, with one bridge added).**
* Computation (I6). `explain` filters the admitted tables, picks witnesses, and calls `shrink (L.excludes q X) [] (List.range n)`. `L.excludes` is `excludesB L.tables L.premise …` (E25, E28).
* Warrant in the release (I7). `explain_sound` proves the list-level clauses of `Explanation.Sound`: exclusion by the returned indices and failure after each single deletion. It does this through `shrink_sound` and `shrink_minimal` (E30, E31), with `Mono` supplied by `excludes_mono := excludesB_mono` (E27).
* It does **not** use `shrink_isSupport` or `IsSupport` (absent edges, computed). `Explanation.Sound` never mentions `IsSupport`.
* The module docstring says "`Listed.explain` computes the same", and card k86mkqf9 says the returned set "is a support". In the release that statement is a reading, not a theorem. Its formal form, `B1A04C1.explain_isSupport` (card v85qkdv8), is experimental.
* I proved the determined case under 1.0.1 as `CE22.explain_determined_isSupport` (I8). It goes from `explain_sound` through `isSupport_iff_single`.

**P5. The witness discharges the emptiness obligation (proved).**
* `CE22.explain_determined_field`: from the witness `W` in `Explanation.determined`, the family admitted by the returned support determines `a`. The proof is `determined_of_support` with `hne` discharged by `W` (I9).
* So `determined_of_support`'s hypothesis `hne` is discharged **by the procedure**, not by the caller. It is the first compiled consumer of `determined_of_support` (only in my workspace).

**P6. `DecidableEq P` is packaging (argued).**
* In `exists_support` and its corollaries the instance only lets the proof form `Finset.erase`. `classical` would supply it.
* Callers in concrete types never notice. Callers with abstract premise types must supply it or open `classical`.
* In the filter theorems it is part of the statement (`filter (· ≠ x)`).

**P7. Recorded vs. added (argued from reading the proof).**
* `recorded_iff_support` takes `C : Finset`, but its proof uses `C` only through `↑R ⊆ ↑C`. `exists_support` already allows an arbitrary set `C`.
* So the statement holds for any `C : Set P` and finite `R`, unchanged. This is packaging, not mathematics.

---

## 6. Findings (CRITIQUE and COMPARE)

**C1. Two "rests on" theories, not connected (computed absence; relation argued). Most consequential.**
* `Cascade.Answer.Scope` / `Cascade.AskScoped` is the public "what a reply rests on". It defines premise catalogues (`Catalogue.keep`), statuses (recorded / justified / convention / hypothetical / unknown), `restsOnAdded` ("with every added premise removed the answer changes") and single-premise `ablations` (`needed` / `dispensable`).
* These are the operational counterparts of:
  * `recorded_iff_support` (warranted premises alone suffice iff a support lies in them);
  * `Essential` (single-premise ablation);
  * `Alternatives`, which Scope's docstring cites in prose ("alternative supports, in the sense of `Cascade.Support`").
* No compiled reference joins them (§4). Scope's theorems are proved once from `Setting.askWith_sound`, about a setting's replies. Support's are about `Excludes`.
* **First inference that does not transfer.**
  * Support's notions are about exclusion of a set of answers.
  * Scope compares the *reply* under fewer premises: answer `a` vs. `b`, or refusal.
  * For a setting whose reply is the field verdict, "kept premises give the same answer `a`" is *determined `a`*. That is exclusion of `{b ≠ a}` *plus a member*.
  * So Scope's `warranted` corresponds to "a support of `{b ≠ a}` inside the warranted premises **and** a member of their family". The member is the missing conjunct.
  * Scope's `restsOnAdded b` asserts a determined *different* answer, which is stronger than "no support inside the unadded premises".
  * Refusals (`notAnalysed`) have no counterpart in Support.
* **Alternative.** Prove one bridge for settings whose reply is the exact verdict of a family given by kept premises (F5). Then Scope's status reports inherit Support's countermodels and its "essential ⇒ needed" direction (`Essential.mem_support`) as theorems rather than prose.
* **Exposure.** No release declaration changes. The bridge is additive.
* **Distinction to keep.** Scope's ablations are judged relative to supplied statuses and a possibly refusing procedure. Support's are semantic. A bridge must carry the hypothesis "the reply is the field verdict", or a `notRun` ablation would be misread as `dispensable`.

**C2. `explain_sound` re-derives what `shrink_isSupport` already proves (argued, I10).**
* In each of its three cases, `explain_sound` does the same steps from `shrink_minimal`: `rw [← Bool.not_eq_true, excludes_iff]`, then `by_contra`, then the single-deletion witness.
* `shrink_isSupport` already proves that this list-level minimality is `IsSupport`.
* Because `L.excludes` *is* `excludesB L.tables L.premise (·.answer q) X`, `shrink_isSupport` applies verbatim.
* **Alternative.** State `Explanation.Sound` with `IsSupport` (over the index catalogue), and prove the support clause with one call to `shrink_isSupport` per case (F1). The list-level clauses then follow from `isSupport_iff_single` and `excludesB_iff`.
* **What becomes simpler.** One minimality argument instead of four. Support's L2 theory (`Essential.mem_support`, alternatives) becomes applicable to explanations.
* **Exposure.** `explain_sound` has 0 users (computed), so a restatement breaks nothing compiled. Cards citing it (qtm9nb7f, k86mkqf9, v85qkdv8) would need re-pointing.
* **Distinction to keep.** The witness clauses (possibility rests on witnesses) are not exclusions and must stay separate.

**C3. Three names for up-closure (proved, I11).**
* There are three: `Excludes.mono` (sets), `Mono` (Boolean list tests) and `Cascade.Family.MonoQ` (sets, in `Cascade.Family.Hull`).
* `excludesB_mono` already derives `Mono` from `Excludes.mono` through `excludesB_iff`.
* No theorem names `Excludes` as a `MonoQ`. `CE22.monoQ_excludes` does.
* **Alternative.** Prove L2 once over `MonoQ` (F3), and keep `Mono` as the decidable list-level face. A generic `shrink_isMin` (F4) would cover any decidable up-closed predicate, not only `excludesB`. This matters to applications (minimal unsatisfiable cores, minimal failing configurations), which today must go through `excludesB`'s situation/answer encoding or re-prove the step.
* **Must not be done:** collapsing `Mono` into `MonoQ`. The list form is what makes `shrink` executable, and with duplicate entries `filter (· ≠ x)` removes every copy, which `Set.diff` cannot express.

**C4. Essential and Relevant are the hull of the support family (proved, I12).**
* `CE22.relevant_iff_mem_hull`: Relevant ⇔ `p` is in the union component of `Cascade.Family.hull {S | IsSupport …}`.
* `CE22.essential_iff_mem_hull` (finite `C`): Essential ⇔ `p ∈ C` and `p` is in the intersection component.
* Card v9f6hrys says this, graded *argued*. It is now proved, in the workspace only.
* **Gain.** Hull's two-search theorems (`hull_sound_yes`/`no`, `twoSearch_exact_iff`) apply to the support family.
* **Must not be done:** conflating this family with the family of *situations*. They are different hulls: the support family is a family of premise sets.

**C5. Import coupling (argued, I14).**
* `Cascade.Support` imports `Cascade.Supply`, the trace / act / record theory of families. The only declaration that needs Supply specifically is `famOf_eq_fam`, which is an `rfl` lemma with 0 users.
* Everything else needs only `Cascade.Answer.Field` (`Field`, `Field.Determined`) and Mathlib.
* **Alternative.** Move `famOf_eq_fam` to `Cascade.Supply` (or a bridge file) and import `Cascade.Answer.Field` directly. This would also reverse the direction of the sole Supply edge: Supply's record would point to Support's `fam`.
* **Consequence.** A smaller import closure for `Cascade.Language.Explain` and any application. I did **not** compute the two closures. The economy is argued, not measured.

**C6. The finiteness hypotheses are misplaced (proved, P3/P7).**
* `essential_iff_forall_support` and `excludes_relevant` hold under compactness, and in particular for infinite catalogues over finitely many forbidden situations.
* `recorded_iff_support` needs only `R` finite.
* The module docstring's "Finiteness is needed" and card h46a43va's moral should say *compactness*. The countermodel is right; the moral it is asked to carry is too broad.

**C7. Countermodels are well placed (no change).**
* Each countermodel is attached to the exact inference it blocks:
  * `Alternatives` blocks "inessential ⇒ dispensable" and "support member ⇒ catalogue-essential";
  * `Synergy` blocks "each essential premise excludes alone";
  * `Infinite` blocks the three finite theorems;
  * `conflict_excludes_everything` blocks "support ⇒ explains determination".
* This is the right organization. They are small, decidable-sized, and named by what they refute.

**C8. Counting (argued).**
* `shrinkC_snd` counts **tests** (`= rest.length`), not their cost.
* For `excludesB`, a test on a list `S` costs up to `|bs| · |S|` premise evaluations. The filter therefore does at most `n · |bs| · n` evaluations for `n` candidates, plus the caller's initial check. This is argued from the bodies of `shrink` and `excludesB` and was not counted in Lean.
* Observed performance is **unmeasured** beyond one toy run (computed: `shrinkC (3∈l ∧ 5∈l) [] [1..6] = ([3,5], 6)`).

**COMPARE side result.** `Form.Joint.JInput.Essential` (two readings differing only at `p` give different contributions) is **not** Support's `Essential`. It is single-flip sensitivity, which corresponds to *relevance* in a pair-catalogue reading, not to every-support essentiality. Objection card b27te9rw argues exactly this, and I found nothing against it. The first inference that does not transfer: catalogue ablation removes a premise from the whole catalogue, while a flip changes one slot with the others fixed.

---

## 7. APPLY: what an application needs

Interpretations of "use this mathematics":

* (i) explain *why* a finite model rules out answers;
* (ii) compute one minimal premise set for any monotone test;
* (iii) classify premises as essential or relevant;
* (iv) separate conclusions that rest on added assumptions from those that don't.

| Entry point (found by tracing all external uses; not proved minimal) | Gives | Obligations, and who discharges them |
|---|---|---|
| **L4 only:** `shrink`, `Mono`, `shrink_sound`, `shrink_minimal`, `shrinkC_snd` | (ii) for any Boolean test on `List P` | The caller proves `Mono test`. The caller checks `test C = true` (one evaluation). `DecidableEq P`. Output order-dependent (computed: Alternatives with order [0,1] gives `[1]`, with [1,0] gives `[0]`). |
| **L5:** `excludesB` + `shrink_isSupport` | (i)/(ii) over a listed background `bs : List M` with Boolean premises and `X : A → Bool` | `Mono` is discharged automatically by `excludesB_mono`. Exactness is discharged by `excludesB_iff`. The caller must check `excludesB … C = true`. **Supplied:** `bs` really is the intended background. For a *determination*, the caller must also supply a member of the full family (`determined_of_support`), or conflicts "explain" everything. |
| **L2 semantic:** `IsSupport`, `Essential`, `Relevant`, `essential_iff_forall_support`, `recorded_iff_support` | (iii)/(iv) as theorems | `C : Finset` (or, with the CE22 lemmas, a finite set of forbidden situations, or `CompactIn`). `DecidableEq P`. No executable for Essential or Relevant exists in the release. Each is decidable over a listed background by `n` calls of `excludesB` on `C \ {p}` (Essential) or via card fmp8x8y8's maximally-compliant-witness test (Relevant; argued there). |
| **`Cascade.Language.Listed.explain`** | (i) for questions of the general language over listed tables | It carries `Cascade.Language.Table` and the verdict machinery. Its warrant is list-level (`explain_sound`). An application wanting `IsSupport` needs `CE22.explain_determined_isSupport` (workspace only; determined case) or the experimental v85qkdv8. |

**What the application can avoid rebuilding:** the deletion filter and its correctness proof, the minimality-by-single-deletion lemma, the existence of supports, and the four countermodels to warn its users.

**What it cannot get from the release:**
* all supports, or support enumeration;
* order-independence (the essential = in-every-output result over all orderings is experimental, card mm8vz2jk);
* a connection to `askScoped` reports (C1).

**The four economies, kept apart:**
* Import closure: not computed. The L0 coupling (C5) makes it larger than needed (argued).
* Assumptions: listed above.
* Work: §6 C8, argued.
* Performance: unmeasured.

---

## 8. Coverage

* The reference index covers adopted builds only. My workspace theorems and the experimental cards' Lean (`B1A04C1.*`, `B005.*`, `VersionMRecovery.*`) are in no index. I know of them only by citation (`research_search`), not by compiled edge.
* I did not open the experimental Lean (`inspect_experimental` not used). Relations to those cards are argued from their statements as quoted in the cards.
* Mathlib internals were not traced.
* Module import closures were not computed.
* Line numbers other than the three exact anchors were hand-counted.
* I did not read `Cascade.Answer.Scope` beyond lines 1–120 (header, `Status`, `Catalogue`). C1's comparison rests on its docstring and definitions, not its proofs.

---

## 9. Directions

### 9.F Formalizer
Each item gives the statement, why it should hold, what it replaces, and what counts as done.

* **F1 (bridge, all verdicts).**
  * Statement: for `L.explain q = .determined a S W`, `.noAdmissible c` and `.underdetermined ws S`, the returned index set is `IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true) (·.answer q) X {i | i < L.constraints.length} {i | i ∈ ·}`, with `X` respectively `{b | b ≠ a}`, `Set.univ`, `{b | ¬∃ W, (b, W) ∈ ws}`.
  * Evidence: the determined case is proved (`CE22.explain_determined_isSupport`). The other two follow the same pattern from `explain_sound`.
  * Done: three theorems, plus ideally `explain_sound` re-proved through `shrink_isSupport` (C2).
* **F2 (compactness form, in Support's own names).**
  * Statement: `theorem essential_iff_forall_support' [DecidableEq P] {C : Set P} (hc : ∀ S ⊆ C, Excludes base prem q X S → ∃ T : Finset P, ↑T ⊆ S ∧ Excludes base prem q X ↑T) (hx : Excludes base prem q X C) {p} (hp : p ∈ C) : Essential base prem q X C p ↔ ∀ S, IsSupport base prem q X C S → p ∈ S`, and likewise `excludes_relevant'`, together with `recorded_iff_support` for `C : Set P`.
  * Evidence: proved in the workspace via `CompactIn`.
  * Replaces: the `Finset` hypotheses.
* **F3 (abstract layer).** State L2 over `Cascade.Family.MonoQ Φ`, with `IsSupport` as the instance, and keep `represent` as the theorem saying no generality is lost. Done when Support's theorems are one-line instances.
* **F4 (generic filter warrant).**
  * Statement: `theorem shrink_isMin [DecidableEq P] {Φ : Set P → Prop} (hΦ : MonoQ Φ) (test : List P → Bool) (htest : ∀ S, test S = true ↔ Φ {p | p ∈ S}) {C} (h : test C = true) : IsMin Φ {p | p ∈ C} {p | p ∈ shrink test [] C}`.
  * Replaces: `shrink_isSupport`, which becomes the instance `Φ = Excludes`, `test = excludesB`.
* **F5 (Scope ↔ Support).**
  * Statement: for a setting and catalogue whose reply on `keep q K` is `.answer a` iff `Field.Determined (fam base prem {i | K i}) answer a`, `scope_warranted` ⇔ (∃ support of `{b ≠ a}` inside the warranted indices) ∧ (the warranted family is nonempty).
  * Evidence: argued (C1).
  * Done: the theorem plus the counterexample showing the nonemptiness conjunct is needed (reuse `conflict_excludes_everything`).

### 9.A Archivist
1. **Relate** v85qkdv8 (experimental `explain_isSupport`) to a release-checked proof of its determined case: `CE22.explain_determined_isSupport`, workspace `ce22-b9dfdd` (unpublished, so the evidence must be re-checked or published before citing). Keep the distinction: the release itself still proves only list-level soundness.
2. **Refine** bb9ba6qb and h46a43va: the finite-catalogue hypothesis of `essential_iff_forall_support` and `excludes_relevant` can be weakened to compactness, and finitely many forbidden situations suffice for infinite catalogues (P3).
   * Relate tsz3v5qw: its cover `R` specializes to "all forbidden situations" when they are finite.
   * Keep: `Essential.mem_support` is unconditional; necessity of compactness is open.
   * Dependents: none compiled.
3. **Upgrade the evidence for** v9f6hrys's Essential/Relevant-as-hull claim from argued to formal-in-workspace (`CE22.relevant_iff_mem_hull`, `essential_iff_mem_hull`).
4. **Do not combine** Support's `Essential` with `Form.Joint.JInput.Essential`. Objection b27te9rw stands on my reading (§6).
5. **Note the chokepoints:** `Excludes.mono` (the only property L2 uses), `isSupport_iff_single`, `exists_support` (the only finiteness step), `shrink_spec`.
6. **Note on** k86mkqf9 §1: its formal citation is experimental. The release's `explain_sound` does not mention `IsSupport`.
7. **Open a question** (C1): Scope's status report and Support's theory describe the same dependence without a theorem between them. The missing conjunct is nonemptiness.

### 9.L Lexicographer
* "**support**" has three uses: `IsSupport` (minimal excluding set); `Explain`'s "support" (which, for underdetermined verdicts, supports the exclusion of *unwitnessed* answers); and Scope's prose "alternative supports, in the sense of `Cascade.Support`", applied to replies. Does Scope's use license Support's theorems? Not without F5.
* "**rests on**": Support's "exclusion *rests on added supply* when every support meets the added premises" vs. Scope's `restsOnAdded` ("removing added premises changes the answer"). These differ by the member/nonemptiness conjunct and by refusals.
* "**essential**": Support (catalogue ablation) vs. `Form.Joint.JInput.Essential` (single flip).

### 9.C Critic (claims to attack, stated without my reasoning)
1. Every theorem of `Cascade.Support` §Sets whose name contains *support*, *essential* or *relevant* holds verbatim for an arbitrary upward-closed predicate on premise sets.
2. `Cascade.Support.essential_iff_forall_support` holds for an infinite catalogue whenever `{m | m ∈ base ∧ q m ∈ X}` is finite.
3. For settings whose reply is the field verdict, `Cascade.Answer.Scope`'s `warranted` scope is equivalent to "some support of `{b ≠ a}` lies in the warranted premises and their family is nonempty".
4. `Cascade.Support`'s import of `Cascade.Supply` is unnecessary for every declaration except `famOf_eq_fam`.

### 9.I Investigator
* Start at the table in §7.
* For a generic minimal-subset computation, take L4 and prove `Mono` for your test.
* For explanations over a finite model, encode the model as `bs` and premises as Boolean predicates, use `excludesB`, run `shrink`, and cite `shrink_isSupport`.
* For determinations, carry a witness yourself.
* Expect one support per run and order dependence. Essential premises are those in every support, which you can test by single deletion from the catalogue (n `excludesB` calls). Relevant ones need the search card fmp8x8y8 describes.

### 9.T Teacher
* **Where to begin:** `fam`, then `Excludes`, then the three verdicts as exclusions (L1).
* **The spine to draw first:** the Boolean lattice of premise subsets, with the excluding sets shaded as an **up-set** (`Excludes.mono`). Supports are its minimal elements. Essential is their intersection; relevant is their union (the hull, C4). The L2 theorems are statements about this picture alone (P1).
* **Examples that make it visible:**
  * `Alternatives`: two minimal points; their intersection is empty and their union is everything.
  * `Synergy`: one minimal point, the whole set.
  * `Infinite`: a chain going up forever with no bottom, which is why finiteness (really: compactness) enters.
  * Then run `shrink` on `Alternatives` in both orders: it lands on different minimal points (computed `[1]` vs `[0]`).
* **Second spine: computation vs. warrant of `explain`.**
  * Computation: `explain → shrink → Listed.excludes → excludesB`. These are extracted body edges.
  * Warrant: `explain_sound → shrink_sound/shrink_minimal`. These are extracted proof edges.
  * The meeting point `shrink_isSupport → IsSupport` is extracted, but **not** used by `explain_sound`.
  * The edge `explain → IsSupport` is **interpreted**, proved only in the CE-22 workspace. Draw it dashed.
* **Packaging vs. idea:** the edges through `famOf_eq_fam` and the `Cascade.Supply` import are packaging. `Excludes.mono` and `isSupport_iff_single` carry the idea.
* **Where the picture misleads:**
  * Drawing `Cascade.Answer.Scope` as resting on `Cascade.Support`: there is no compiled edge.
  * Reading a support of `{b ≠ a}` as a reason for `a` without a member: `conflict_excludes_everything`.

---

## Appendix A. Lean written (`ce22/SupportArchitecture.lean`)

`lean_check(workspace="ce22-b9dfdd", files=["ce22/SupportArchitecture.lean"])` returned **ok**: 24 declarations; axioms `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`; 0 errors; 3 deprecation warnings (`push_neg`, `Set.mem_setOf_eq` ×2).

Declarations, all **proved**:
* `UpClosed`, `IsMin`, `CompactIn`, `upClosed_iff_monoQ`, `isMin_iff_single`, `exists_min`
* `essential_iff_forall_min_of_compact`, `relevant_suffice_of_compact`, `compactIn_of_finite`, `represent`
* `upClosed_excludes`, `monoQ_excludes`, `isSupport_iff_isMin`, `compactIn_of_finite_bad`
* `essential_iff_forall_support_of_finite_bad`, `excludes_relevant_of_finite_bad`, `relevant_iff_mem_hull`, `essential_iff_mem_hull`
* `explain_determined_isSupport`, `explain_determined_field`

## Appendix B. Reproduce

* `source_read(path="LEAN/Cascade/Support.lean")`, `source_read(path="LEAN/Cascade/Language/Explain.lean")`, `source_read(path="LEAN/META/modules.toml")`, `source_read(path="LEAN/Cascade/Answer/Scope.lean", 1–120)`, `source_read(path="LEAN/Cascade/Family/Hull.lean", 1–60)`.
* `trace_dependencies(name=…, direction="used_by")`:
  * transitive for `Cascade.Support.fam`, `Cascade.Support.shrink`, `Cascade.Support.shrinkC`, `Cascade.Language.Listed.explain`, `Cascade.Language.Listed.explain_sound`;
  * direct for `Cascade.Support.Excludes`, `IsSupport`, `Mono`, `excludesB`, `famOf_eq_fam`.
* `inspect_definition`: `determined_iff_excludes`, `exists_support`, `shrink_isSupport`, `Cascade.Supply.famOf`, `Cascade.Answer.Field.Determined`, `Form.Joint.JInput.Essential`, `Cascade.Language.Examples.Correlation.explained`.
* `search_theorems("essential", name)`, `("minimal", docstring)`, `("minimal support", docstring)`, `(Cascade.Support.isSupport_iff_single, shape)` → 0 same-shape results.
* `evaluate_expression(imports=["Cascade.Support"])` on the three filter runs in `structure.json › computed_runs`.
* `research_on("support essential relevant premise exclusion")`, `research_search("explain_isSupport")`, `research_search("support finite background compact …")`, `research_get(k86mkqf9)`, `research_get(tsz3v5qw)`.

## NOT CHECKED
* Import closures (C5's economy).
* Scope's proofs.
* The experimental Lean behind v85qkdv8, tsz3v5qw, mm8vz2jk and fmp8x8y8.
* The noAdmissible and underdetermined bridge cases (F1).
* Running time beyond a toy evaluation.
* Necessity of compactness.

## OPENINGS
* Is compactness within `C` necessary as well as sufficient for "essential = in every support" to hold for *every* premise? The `Infinite` countermodel shows only that its failure can break it.
* F5 (Scope ↔ Support) as a theorem, with the nonemptiness conjunct shown necessary.
* An executable Essential/Relevant classifier over listed backgrounds, with a counted bound, would give `askScoped`-style ablations a semantic warrant.
