# Extraction and reconstruction (card q5h377qr) against release 1.0.1: what is already there, in what form, and what is not

Depth: full. Modes: TRACE (the card's declarations), COMPARE (against release 1.0.1), CRITIQUE, APPLY.

**Short answer.** Part of this mathematics is already in release 1.0.1, but under other names and in narrower forms. No release declaration states the card's general setting: one carrier, any family of descriptions, and the pair E/R. The pieces that are present are:

- **The connection.** It is a special case of `Organization.Incidence.img_gc`, the image adjunction of a relation, applied to the *graph incidence* of the descriptions. **Proved** here: `CE22.gc_of_img_gc`.
- **Recovery for two projections.** It is `Cascade.Assembly.irect_iff`, and on the free carrier `rect_iff_product`. Proved: `CE22.recovery_iff_irect`, `recovery_univ_iff_rect`. The card's `amalg_iff_closed` follows from the release (proved: `CE22.amalg_iff_closed'`).
- **One-description answer preservation.** Its condition is the release's `Cascade.Sufficiency.Recognizes` (proved: `CE22.Single.single_preserves_all_iff_recognizes`).
- **The two-bit examples.** They appear as listed verdict theorems: `Decomposition.corr_cross_query`/`corr_unary_query`, `Abstraction.marginals_not_sufficient`, and `Agreement.Separating.marginals_not_joint`.

The following are **not** in the release:

- the realization and reconstruction lemmas `realize_iff` and `recon_eq_iff`;
- B002's exact-cut theorem (`idents_iff_E_eq`, `image_eq_join_iff`);
- answer preservation for many descriptions, with its joint-profile and separate-field forms;
- the `Diag` window example, the local hull, and gluing.

At the seed commit the memory links the card to **none** of these release results directly.

## 0. How to read this file and `structure.json`

`ce22/structure.json` holds the structure in schema `ce22.structure/1`:

- `provenance`: what every count and edge is reproducible against.
- `declarations[]`: `{name, kind, module, lines, where ∈ {release, experimental, workspace}, role}`.
- `edges.extracted[]`: `{id, from, to, kind ∈ {statement, proof, body, import, auxiliary}, call}`. Each is an instrument fact, and `call` is the exact call that shows it. Some edges were read from source text rather than from the compiled index, and their `call` says so.
- `edges.interpreted[]`: `{id, from, to, relation, evidence ∈ {proved, computed, argued, supplied}, argument, rests_on}`. Each is my judgment. `argument` points to a numbered paragraph of §5 or §6 below, and `rests_on` names extracted edge ids or other interpreted ids.
- `card_sections_vs_release[]`: for each section of the card, whether the release has it, in what form, and the Lean link.
- `lean_files[]`, `import_closures`, `memory_at_seed`.

The two edge lists are never merged. Draw them differently.

## 1. Provenance

| item | value |
|---|---|
| seed | card `q5h377qr` at memory commit `36dbaafd9f389a35136013d103e4c54d6fef0e6e`. This is revision `68839c33fff8addc` (text commit `d1fa04b8`), the B030 DIGEST version with §4. The current revision `81f901d4` (B057) changes wording only. |
| relations at the seed | `refines h2m89gmt`; `relates` to am6vc59s, wgv9jfe5, wjq8zk5t, a49zgm4a, rp29fas9, amg233dn, bvcst567. The `je8trn4m` link and the inbound links from v6cb2wge, g5xq3kc4, my26f44x, pe33fbfv, m38ammfp, q8p99ch6 and g2kz3455 came later (`research_changes(focus='q5h377qr', since='36dbaafd')`). |
| release / build | 1.0.1, `1.0.1+lean4.36.0-1657eb89fad5eb75` |
| source archive / manifest | `aef6620e…68bf2` / `385de380…188e6` |
| reference index | CASCADE-REF-INDEX-1, generated 2026-12-07T20:33:22Z |
| experimental Lean read | `Research/B026/Recon.lean` @ exp:07ea2371 (sha256 dea319e0…), `Research/B026/AnswerPreservation.lean` @ exp:88dc060a (sha256 82ed2577…) |
| memory head when read | `3c0705edd3520986a7e7eb814bee5449e628dbbd` |
| workspace | `ce22-f9dd58` (branch `lab/ce22-f9dd58`, created at `1c73a650`; **unpublished**, as the study requires) |
| date | 2026-12-15 |

## 2. The card's mathematics in one paragraph (for a reader who has seen nothing)

**Setting.** We have a set S of admitted cases inside a space X, and descriptions r i : X → L i for any set of indices i.

- **Extraction.** E(A) records what a family A ⊆ S shows under each description: E(A)ᵢ = r i '' A.
- **Reconstruction.** R(e) is the largest admitted family whose readings all lie in a supplied report e: R(e) = {x ∈ S | ∀ i, r i x ∈ e i}.
- **The connection.** E and R form a Galois connection: E A ≤ e iff A ⊆ R e.

The connection yields three "exactness demands":

- **Realization**: E(R e) = e. Every supplied local possibility occurs in an admitted whole.
- **Recovery**: R(E A) = A. The local readings determine the family.
- **Question-relative preservation**: v '' R(E A) = v '' A for a question v. The answers to v survive reconstruction.

Two further facts complete the card:

- **Separation** means recovery of every family. It is a different property from point separation.
- **Uniform preservation.** v is preserved for every A exactly when each case has *one* description that settles v among admitted cases (`LocallySettled`). The joint profile of several questions needs one description that settles all of them at once, and the `Rect` example separates the two conditions.

## 3. Declarations (the ones that matter)

Release 1.0.1 (all compiled; lines in `LEAN/…` of the release source):

| name | module, lines | role |
|---|---|---|
| `Organization.Incidence.exImg`, `allPre`, `img_gc` | Organization.Incidence 209, 212, 214–219 | image adjunction exImg ⊣ allPre of any relation `I : M → W → Prop` |
| `Organization.Incidence.cl` | Organization.Incidence 169 | polarity closure down∘up (**not** R∘E) |
| `Cascade.Family.hull_gc` | Cascade.Family.Hull 36 | families ⇄ intervals (**a different** Galois connection) |
| `Cascade.Assembly.join`, `IRect`, `irect_iff` | Cascade.Assembly 119, 123, 127–137 | the compatible join of the projections; recombination ↔ Γ = join(π₁Γ, π₂Γ) |
| `Cascade.Assembly.Rect`, `rect_iff_product` | Cascade.Assembly 139, 142–148 | the free-carrier case |
| `Cascade.Assembly.PreSurgery`, `Amalg`, `fieldEq_iff_amalg`, `amalg_iff_exchange` | Cascade.Assembly 156, 170, 175, 211 | surgery data; amalgamation; field locality ↔ Amalg; Amalg as middle exchange |
| `Cascade.Assembly.EmptyJoin.no_admissible`, `CyclicMarginals.cyclic` | Cascade.Assembly 692, 712 | nonempty sides with an empty join; a pairwise-consistent odd cycle |
| `Cascade.Sufficiency.Recognizes`, `image_update_iff`, `recognizes_iff_factor` | Cascade.Sufficiency 63, 80, 66 | kernel inclusion on D, and what it characterizes |
| `Cascade.Decomposition.marginalProduct`, `subset_marginalProduct`, `marginal_product_sound`, `corr_cross_query`, `corr_unary_query` | Cascade.Decomposition 189–216 | listed R∘E for two projections, and its behaviour on {00,11} |
| `Cascade.Abstraction.marginals`, `marginals_not_sufficient` | Cascade.Abstraction 49, 54 | the same phenomenon, defined a second time |
| `Cascade.Agreement.Separating.coord`, `diag`, `anti`, `marginals_not_joint` | Cascade.Agreement 137–176 | equal coordinate fields, different families |

Experimental (not in any index; read with `source_read`): `Research.B026.Recon.{E, R, gc, galoisConnection_univ, E_R_le, le_R_E, R_E_R, E_R_E, realize_iff, recon_eq_iff, Assembly.R_sides, amalg_iff_closed, idents_iff_E_eq, image_eq_join_iff'}` and `Research.B026.AnswerPreservation.{E, R, LocallySettled, preserves_all_iff(_eq), profile_preserves_all_iff, each_preserves_all_iff, Rect.*, Diag.*}`. `Recon` imports `Cascade.Assembly`. `AnswerPreservation` imports only Mathlib and keeps its own copies of E and R.

Workspace (written and checked here): see §7.

## 4. Reproduce

- Card at the seed: `research_get('q5h377qr', section='revisions')` (revision `68839c33`); `research_changes(focus='q5h377qr', since='36dbaafd')`.
- Memory links at the seed: `research_between(a='q5h377qr', b=['sx9vtkb3','kgmk83rg','m8f3vezm'], at='36dbaafd', max_len=2)`. Result: no direct link, and one path q5h377qr →refines→ h2m89gmt →refines→ kgmk83rg.
- Citations of release names: `research_search(decl='Cascade.Assembly.irect_iff')` gives three exact citations (h2m89gmt, kgmk83rg, wc6w95nz), none of them q5h377qr. `research_search(decl='Cascade.Sufficiency.Recognizes')` gives 0 exact citations and 9 mentions. `research_search(decl='Cascade.Decomposition.marginalProduct')` gives 0. `inspect_definition('Organization.Incidence.img_gc')` names the research cards b986hdtm and sx9vtkb3.
- Upward edges: `trace_dependencies('Organization.Incidence.img_gc', used_by, transitive=true)` gives 1 user (`exImg_union`). `trace_dependencies('Cascade.Assembly.irect_iff', used_by)` gives 1 (`rect_iff_product`). `trace_dependencies('Cascade.Sufficiency.Recognizes', used_by)` gives 3.
- Release search: `search_theorems('GaloisConnection', match='statement')` returns exactly `Cascade.Family.hull_gc`, `Organization.Incidence.img_gc` and `polarity_gc`. A keyword sweep over the release source (realiz, recover, hull, separat, settl, saturat, reconstruct, marginal, image_eq_join) produced the candidates in §3. That sweep was a text search of the local source copy whose manifest hash is given above, and it is a **found** search, not an exhaustive one.
- Lean: `lean_check(ce22-f9dd58, ['ce22/ReleaseBridges.lean'])` and `lean_check(ce22-f9dd58, ['ce22/SingleDescription.lean'])`.
- Closures: the transitive `import` lines over release-own modules (method in `structure.json`).

## 5. Interpretation (numbered; interpreted edges point here)

**¶1 The connection is the release's image adjunction (proved).**

- Encode a report e as one set of tagged values, enc e = {⟨i, l⟩ | l ∈ e i}.
- Take the graph incidence `graphInc r x ⟨i, l⟩ :≡ r i x = l`.
- Then `exImg (graphInc r) A = enc (E r A)` (`CE22.exImg_graph`) and `R S r e = S ∩ allPre (graphInc r) (enc e)` (`CE22.R_eq_inter_allPre`).
- So `Recon.gc` is `img_gc` with the carrier intersected in (`CE22.gc_of_img_gc`), and `Recon.galoisConnection_univ` is `img_gc` with no carrier (`CE22.galoisConnection_univ'`).
- The card's "one pair of operations" is the release's exImg/allPre for one particular relation. The relation is the graph of the description family, and the carrier is cut out afterwards.

**¶2 The other §1 lemmas are general Galois-connection facts (argued).**

- R∘E∘R = R and E∘R∘E = E are the laws u∘l∘u = u and l∘u∘l = l that hold for every Galois connection.
- `realize_iff` says that the range of l is the set of fixed points of l∘u.
- `recon_eq_iff` is a rewriting of these laws.
- With a carrier S they hold relative to S. I re-proved `E_R_E` directly (`CE22.E_R_E'`). I did not check the Mathlib lemma names against this build, so this paragraph is argued.

**¶3 Recovery for two projections is the release's rectangularity (proved).**

- On the interface-matched carrier {(x, y) | ι x = κ y}, with the two projections as descriptions, R(E Γ) = join(π₁Γ, π₂Γ) under the matching condition.
- Hence `Γ = R(E Γ) ↔ IRect ι κ Γ` (`CE22.recovery_iff_irect`, one `rw` with `irect_iff`).
- On the free carrier, `Γ = R(E Γ) ↔ Rect Γ` (`CE22.recovery_univ_iff_rect`, from `rect_iff_product`).
- So the release already holds the **recovery** demand of §4, for two descriptions. It is the only adopted recovery criterion I found. The card's §4 cites recovery only through research cards (am6vc59s, q8p99ch6, wgv9jfe5).

**¶4 The card's `amalg_iff_closed` re-proves a release theorem (proved).**

- `Amalg S ↔ IRect S.ι S.κ (img S)` (`CE22.amalg_iff_irect_img`, six lines).
- With ¶3 this gives `amalg_iff_closed` (`CE22.amalg_iff_closed'`).
- `Recon.Assembly.amalg_iff_closed` and `R_sides` re-prove by hand what `irect_iff` already contains.
- The dependency can be reversed: the exact-cut instance can rest on the release.

**¶5 One-description settlement is `Recognizes` (proved).**

- `LocallySettled S (fun _ : Unit => α) e ↔ Cascade.Sufficiency.Recognizes S α e` (`CE22.locallySettled_single_iff`).
- More usefully, take the B026 proof of `preserves_all_iff`, copied verbatim and re-checked on the 1.0.1 build. With one description, R(E A) is the α-saturation of A in S, and "every field of v survives saturation of every admitted family" holds iff v is constant on α-fibres in S (`CE22.Single.single_preserves_all_iff`). For Prop answers this is exactly `Recognizes` (`…_recognizes`).
- The card's `LocallySettled` is therefore a **pointwise disjunction of kernel inclusions**: at each case, one of the descriptions' kernels refines v's there.

**¶6 Two theorems share one predicate (argued).** The release's `image_update_iff` is also characterized by `Recognizes`. That theorem says the survivors' image is a function of the retained image. It is a different statement from preservation under saturation, and neither implies the other as stated. Both necessity proofs test singletons, or the family built from per-description witnesses. The shared predicate is a lead for the archivist: `m8f3vezm` already gathers the kernel-inclusion forms. It does not make the two theorems one theorem.

**¶7 The marginal product is R∘E (proved), and its soundness is the basic inclusion (argued).**

- `p ∈ marginalProduct W ↔ p ∈ R univ proj (E proj {q | q ∈ W})` (`CE22.mem_marginalProduct_iff`).
- `subset_marginalProduct` is then `le_R_E` for this instance.
- `marginal_product_sound` (a determined verdict on the reconstruction is correct on the family) is the verdict form of v '' A ⊆ v '' R(E A) (`image_subset_image_R_E`). This identification is argued: the release states it through `eval` verdicts, not fields.

**¶8 The `Rect` phenomenon is in the release in listed form (argued).**

- On W = {00, 11}, the coordinate question survives the marginal product (`corr_unary_query`) and the cross question p.1 == p.2 does not (`corr_cross_query`).
- This is the card's `Rect` on the same family. Bool × Bool corresponds to `Fin 2 → Bool`, A = {x₀ = x₁}, and R(E A) is the full square. The difference is that the card states the loss of the joint *profile*, while the release states the loss of one cross question.
- The release proves both halves for this one family. It has no general theorem behind them.

**¶9 Separation (proved).**

- The card calls "E injective on subsets of S iff R∘E = id there" elementary, and its grade for this was argued. It is now proved (`CE22.injective_iff_recovers`).
- The release's `Agreement.Separating.marginals_not_joint` is a failure of separation: diag ≠ anti, yet E(diag) = E(anti) under `coord` (`CE22.E_coord_diag_anti`). This is the two-bit witness that the card attributes to y6zh5chg.

**¶10 Realization failures (argued).**

- `Assembly.EmptyJoin.no_admissible`: the supplied sides {true} and {false} on the carrier x = y have R e = ∅, so E(R e) ≠ e. This is a realization failure on the interface carrier. I did not formalize it; it is cheap to do.
- `CyclicMarginals.cyclic` has the shape of the pairwise-compatible-but-not-gluable triangle of wjq8zk5t. Its statement is only a Bool fact, so the identification is weak.

**¶11 What must not be identified (argued).**

- (a) `Cascade.Family.hull_gc` is a Galois connection between families of sets and intervals, and `Organization.Incidence`'s own docstring separates it from the incidence connections. The release's word "hull" there is not the research "local hull" (am6vc59s, RR18).
- (b) `Organization.Incidence.cl = down∘up` is the polarity closure, not the reconstruction closure allPre∘exImg = R∘E. Witness: X = Fin 3, one description `id`, U = {0,1}. Then R(E U) = U. No fibre {l} contains U, so `up U = ∅` and `cl U = univ`.
- Drawing either of these as "the" closure of the card would be wrong.

**Obligations (who discharges what).**

- Carrier S and descriptions r are supplied data.
- `LocallySettled` / `Recognizes` is a semantic property of v against r over S. The caller must prove it, and no release procedure decides it in general. Over a finite listed carrier it is decidable by enumeration (argued); the release provides no such check.
- `Amalg` must be proved for each family; the `Cascade.Assembly` docstring says this too.
- In the exact cut, the identifications of realized halves hold automatically when the side sets are the projections of the family (E∘R∘E = E). For independently supplied sides they remain obligations on the caller. The card already says so.

**Packaging and the present proof versus the mathematics.** The card's Lean uses its own `E` and `R`, defined twice (in Recon and in AnswerPreservation). Nothing in the mathematics requires that. The release's `exImg`/`allPre` would serve both, and ¶1 proves this for the connection. "Recon re-proves rectangularity" is a fact about our Lean. "Rectangularity is all that recovery of two projections needs" is a mathematical claim, and ¶3 proves it.

## 6. Findings

**COMPARE.**

- **C1.** §1 of the card is a specialization of a release theorem (`img_gc`). The first step that does not carry over is the carrier: the release relation has none, and the card intersects with S afterwards. That step is harmless and proved.
- **C2.** The recovery half of §2 is `irect_iff` (proved). The **first inference that does not transfer** is `idents_iff_E_eq`. The release has nothing about independently supplied side sets Γ₁ and Γ₂, and the identification of realized halves is exactly what B002 added (h2m89gmt).
- **C3.** The release holds the same two-bit cross-question loss twice: `Abstraction.marginals_not_sufficient` with `marginals` (with `dedup`), and `Decomposition.corr_cross_query` with `marginalProduct`. Same family, same question, two definitions of the marginal product. As sets they are equal (argued). I did not prove the lists equal.
- **C4.** The many-description, joint-profile and separate-field theorems of §3 have no release counterpart. The release has only their one-description, one-question shadow (`Recognizes`) and one listed example.

**CRITIQUE.**

- **K1 (duplicated definitions).** `Recon.E/R` and `AnswerPreservation.E/R` are separate copies. A single definition, `R S r e := S ∩ allPre (graphInc r) (enc e)` or equivalent, would let every §1–§4 result share the Galois-connection laws.
  - Consequence: nothing adopted depends on the copies, because experimental Lean is not indexed. The card's citations would be re-pointed.
  - Distinction to keep: realization (about supplied reports) and recovery (about families) stay separate theorems. A common formulation must not merge them into "R∘E closed".
- **K2 (reversed dependency).** Ground `amalg_iff_closed` on `irect_iff` and `amalg_iff_irect_img` instead of re-proving it. A derivation in the new direction exists and is proved here.
- **K3 (route of understanding versus route of discovery).** The card was found through B002, B026, the local hull and gluing. A newcomer should go the other way:
  1. Start at the release relation and its adjunction (`img_gc`).
  2. Read E and R as exImg and allPre for the graph incidence.
  3. Recovery means a family is closed under R∘E; the two-projection case is `irect_iff`.
  4. Realization means a report is in the range of E.
  5. Preservation means pointwise kernel inclusion, with the one-description case being `Recognizes`.
- **K4.** "No change" is right for §3's statements themselves. They are correctly stated over all families; one designated family is the plain inclusion, as the card's Scope says.

**APPLY (for an investigator who wants to use this).** These are the smallest entry points found by the search in §4. I did not prove them minimal.

| need | entry point | own-module closure (computed) | what you must still carry |
|---|---|---|---|
| the adjunction, any descriptions | `Organization.Incidence` (`img_gc`) | 1 module + 5 Mathlib leaves | the encoding `graphInc`/`enc` (in `ce22/ReleaseBridges.lean`, ~30 lines) |
| recovery for a two-sided cut / product | `Cascade.Assembly` (`irect_iff`, `rect_iff_product`) | 9 modules | an IRect/Amalg proof for your family |
| one-description answer preservation | `Cascade.Sufficiency` (`Recognizes`) + `ce22/SingleDescription.lean` | 7 modules | kernel inclusion for your view and evidence |
| executable two-projection reconstruction | `Cascade.Decomposition.marginalProduct` | 3 modules | nonempty family for `marginal_product_sound` |
| many descriptions: preservation, profiles | **none in release**; `Research/B026/AnswerPreservation.lean` (Mathlib-only, 164 lines) or `CE22.Single.preserves_all_iff` | Mathlib only | `LocallySettled` per case |
| exact cut with supplied sides | **none in release**; `Research.B026.Recon.Assembly` (experimental) | — | identifications of realized halves |

The four economies, kept apart:

- **Closure**: computed above.
- **Assumptions**: none beyond S and r plus the stated property.
- **Computational work**: R∘E for two listed projections costs |π₁W|·|π₂W| pairs (argued from `lprod`).
- **Observed performance**: unmeasured.

An alternative reading of "use this mathematics": if the application only needs to know whether one designated family's answer survives, the uniform criterion is stronger than needed. Check v '' R(E A) ⊆ v '' A directly.

## 7. Lean written here (lean_check results)

- `ce22/ReleaseBridges.lean` (sha256 `471396ee…9e2ff9`): **pass**, check `adf191f283c4493eaf792da59317a176`. Build `1.0.1+lean4.36.0-1657eb89fad5eb75`, axioms `propext, Classical.choice, Quot.sound`, 54 declarations audited, no warnings. Contents: `graphInc`, `enc`, `enc_subset_iff`, `exImg_graph`, `R_eq_inter_allPre`, `gc_of_img_gc`, `galoisConnection_univ'`, `E_R_E'`, `injective_iff_recovers`, `R_E_proj`, `recovery_iff_irect`, `R_E_proj_univ`, `recovery_univ_iff_rect`, `amalg_iff_irect_img`, `amalg_iff_closed'`, `mem_marginalProduct_iff`, `locallySettled_single_iff`, `E_coord_diag_anti`.
- `ce22/SingleDescription.lean` (sha256 `0aa7c8a8…c80422`): **pass**, check `03308e22605a44d38a87ddda9053ec90`. Same build and axioms, 6 declarations, one deprecation warning (`push_neg`, kept to match the B026 proof verbatim). Contents: verbatim `preserves_all_iff`, `single_preserves_all_iff`, `single_preserves_all_iff_recognizes`.
- Both files restate `E`, `R`, `LocallySettled` verbatim from the experimental sources, because those cannot be imported. They are equal by text, not by an import edge. The workspace is unpublished, so a citation to it is not durable until someone publishes or reproduces it.

## 8. Coverage

- Experimental Lean (`Research.B026.*`, `RR18.LocalHull`, `Research.B002Check`) is in no reference index. I read Recon and AnswerPreservation as source and did not compile them. The edges x10–x13 come from source text, and I computed no used_by for them.
- The release keyword sweep was a text search. A result stated in words I did not search for (for example a realization theorem for tree or star window structures under other vocabulary) could be missed. `Cascade.TreeFamily.Tree.separator` and `Cascade.Abstraction.star_consistent_iff` are candidates I did **not** read (see Openings).
- `Organization.Perspectives.allowed_unrealized` ("allowed but unrealized") concerns cells of a Harel organization. I judged it a different notion from E/R realization after reading only its statement.
- Mathlib's `GaloisConnection` lemma names (¶2) were not checked in Lean.

## 9. Directions

### Archivist (what the memory should record)

1. **Relate q5h377qr §1 to sx9vtkb3 as instance-of.** Note: "Recon.gc and galoisConnection_univ are img_gc for the graph incidence `graphInc r x ⟨i,l⟩ :≡ r i x = l`, with R = S ∩ allPre and E = exImg up to the encoding of reports as tagged sets."
   - Warrant: proved, `CE22.gc_of_img_gc`. To carry it as formal, the archivist needs this Lean published or reproduced, since the workspace is unpublished.
   - Distinction to keep: this is the *image adjunction*, not the polarity of sx9vtkb3's first bullet.
   - Dependents exposed: none (bvcst567 rests on §1, and the statement is unchanged).
2. **Relate q5h377qr §4 (recovery) and §2 directly to kgmk83rg.** Note: "recovery for two projections on the interface carrier is `Cascade.Assembly.irect_iff`; free carrier `rect_iff_product`; Amalg S ↔ IRect(img S)."
   - This adds the one *adopted* recovery criterion to §4's list, and redirects §2's ground from Recon's hand proof to the release.
   - Warrant: proved, `CE22.recovery_iff_irect`, `amalg_iff_closed'`. Today the only path goes through h2m89gmt.
3. **Relate q5h377qr §3 to m8f3vezm.** Note: "single-description LocallySettled = `Cascade.Sufficiency.Recognizes` (kernel inclusion on S); LocallySettled is its per-case disjunction over descriptions."
   - Warrant: proved, `CE22.Single.single_preserves_all_iff_recognizes`.
   - Do **not** merge §3 into m8f3vezm: the per-case choice of description is the content of §3.
4. **Record the release's listed instances on §3 and §4**, as relations or a short note:
   - `Decomposition.corr_cross_query` and `corr_unary_query` are the Rect pattern for one family (argued).
   - `Decomposition.marginalProduct` is R∘E (proved, `CE22.mem_marginalProduct_iff`).
   - `Agreement.Separating.marginals_not_joint` is the y6zh5chg witness of failed separation (proved, `CE22.E_coord_diag_anti`).
   - `Assembly.EmptyJoin.no_admissible` is a realization failure (argued).
5. **Upgrade §4's sentence "E is injective on subsets of S iff R∘E = id there"** from argued to formal, citing `CE22.injective_iff_recovers` once published.
6. **Do not** relate the card to `Cascade.Family.hull_gc` or to `Organization.Incidence.cl` as "its closure" (¶11, with witness). If any card already does, separate them.
7. Retire nothing. The card stays the hub; it gains release anchors.

### Formalizer (missing results; "done" means a lean_check pass on 1.0.1 with standard axioms)

- **F1. One home for E and R over the release.** Put `graphInc`, `enc`, `E`, `R` in one module importing `Organization.Incidence`, and derive `R_E_R`, `E_R_E`, `realize_iff` and `recon_eq_iff` from `img_gc` through Mathlib's `GaloisConnection` lemmas (carrier version via `R S = S ∩ allPre`). This replaces both copies (K1).
- **F2. The exact cut on release names**, with the statement as in Recon: `theorem idents_iff_E_eq {Γ : Set M} (S : Cascade.Assembly.PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) : (S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧ S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}) ↔ E proj (img S) = E proj (R (carrier S.ι S.κ) proj (sides Γ₁ Γ₂))`. Then derive B002's `image_eq_join_iff` from `recon_eq_iff` and `CE22.amalg_iff_closed'`. Done means it imports only `Cascade.Assembly` plus F1.
- **F3. Realization-failure instance**: `theorem emptyJoin_unrealized : E proj (R (carrier id id) proj (sides ({true} : Set Bool) {false})) ≠ sides {true} {false}`. This is a cheap formal anchor for ¶10.
- **F4. The two marginal products coincide as sets**: `∀ ws p, p ∈ Cascade.Abstraction.marginals ws ↔ p ∈ Cascade.Decomposition.marginalProduct ws` (C3).
- **F5 (the card's own Open items).** A view that is LocallySettled next to one that is not, under the same descriptions. And a Lean link from wgv9jfe5's `IntegratedRecovery.finite_closure_criterion` to recovery for finite-restriction descriptions.

### Critic (claims worth independent attack; stated without my reasoning)

- "Release 1.0.1 contains no theorem equivalent to `Research.B026.AnswerPreservation.preserves_all_iff` for more than one description."
- "`Research.B026.Recon.gc` is an instance of `Organization.Incidence.img_gc`" (see `CE22.gc_of_img_gc`).
- "`Organization.Incidence.cl` is not the reconstruction closure R∘E."

### Lexicographer

- "Hull" names three different things: `Cascade.Family.hull` (intersection–union pair), the research "local hull" (R∘E for windows, am6vc59s), and `askHull` in `Cascade.Standin`. A card citing "hull" should say which one.
- "Realized" also appears in `Organization.Perspectives` with a Harel-cell meaning.

### Investigator

Use the APPLY table in §6. The one thing to carry by hand is the per-case settling property: no release procedure decides it.

### Teacher (route, and what is extracted versus interpreted)

1. **Begin with a relation** `I : M → W → Prop` and the 6-line `img_gc`. This is an extracted release fact.
2. **Draw the graph incidence of two projections** on Bool × Bool and read E as "which values appear in each coordinate" and R as "all pairs whose coordinates both appear". The identification with exImg and allPre is interpreted, but proved.
3. **Example family {00, 11}.** R(E) is the whole square, so recovery fails (`rect_iff_product`). The coordinate question survives (`corr_unary_query`) and "are they equal?" is lost (`corr_cross_query`). These are extracted release theorems; reading them as R∘E is interpreted but proved, via `mem_marginalProduct_iff`.
4. **Same marginals as {01, 10}.** The two families extract the same, so separation fails (`marginals_not_joint`).
5. **Then the general statement**: per case, some description must settle the question (`LocallySettled`). With one description this is the release's `Recognizes`.
6. **Where the picture would mislead:**
   - Do not draw `cl` or `Family.hull` as this closure.
   - Do not present realization and recovery as one condition. {00, 11} is realized and not recovered. `EmptyJoin` is a report that is not realized.
   - The exact-cut identifications are not in the release.

## OPENINGS

- Are `Cascade.TreeFamily.Tree.separator` and `Cascade.Abstraction.star_consistent_iff` realization theorems (E(R e) = e for compatible reports) on tree- and star-shaped windows, that is, adopted cases of gluing under running intersection (wjq8zk5t)? I did not read them, so this is unverified.
- Is there a release statement of field locality (`fieldEq_iff_amalg`) as question-relative preservation for a two-description cut? It would connect `Cascade.Assembly` to §3 beyond recovery.
