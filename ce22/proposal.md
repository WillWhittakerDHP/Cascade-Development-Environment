# CE-22 organization proposal: wc6w95nz, eatw8ek2, h2m89gmt and their neighbours

**Proposal mode only. Nothing here has been written to the research memory.**

- Prepared at research-memory head `3c0705edd3520986a7e7eb814bee5449e628dbbd`.
- Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`.
- How it was produced:
  - The cascade-archivist ran in DIGEST mode, focused depth, as `archivist-2`, under the CE-22 proposal-only override.
  - Its client had no file-write tool, so it returned the proposal as text.
  - The lead (`investigator-39`) wrote these files.
- What the lead checked independently:
  - It re-read `Form.Pres.Open.Cut.fibre_product` and `Form.Pres.Open.Unsaturated.amalg_but_no_saturation` from the compiled 1.0.1 build.
  - It wrote and checked the Lean that C3/C4 call for: `ce22/CutFibreProduct.lean`, below.
  - It edited C3, C4 and C9 to match.

## Schema of `proposal.json`

**Top level:**
- `commission`, `participants`, `memory_head`, `release`, `build`;
- `lean[]`: Lean written for this proposal, with path, sha256 and `lean_check` result;
- `changes[]`;
- `rejected[]`.

**Each change:**
- Always: `id`, `action`, `targets`, `evidence[]`, `confidence` (high | medium | low).
  - `action` is one of `add_relation`, `revise`, `retag`, `maintain_index`.
  - Each item in `evidence[]` is a card and section, a Lean declaration at a build, or a tool observation.
- `add_relation`: `from`, `type` (a research_schema relation), `to`, `note`.
- `revise`: `section`, `mode` (replace | append), `text` (verbatim, or a pointer to the section of this file that holds it), `substantive` (bool), `reason`, and optionally `lean_add[]`.
- `maintain_index`: `call`.
- `retag`: `concepts_add[]`.
- Optional: `fallback`.

**Each rejected entry:** `id`, `considered`, `why`.

## The organizing finding

The three seed cards describe one abstract fact and two constructed instances of it.

- **h2m89gmt, the hub (abstract, formal at B002 experimental).** For any PreSurgery S and any side sets Γ₁, Γ₂, the image is `join Γ₁ Γ₂` over interface values iff `Amalg S` and both identifications of realized halves hold (`Research.B002.image_eq_join_iff`). The three conditions are independent. Item 4: with Γ₁, Γ₂ the family's own projections, the identifications are trivial and the statement is `irect_iff` (kgmk83rg).
- **wc6w95nz, the tree instance with content.** `Tree.cut_image` takes as side sets the side trees' own families, which are defined without the whole family. It needs the identifications, which `fits_append` supplies. `Research.B002.cut_image_of_amalg_cut` derives it through `image_eq_join_of`.
- **eatw8ek2, the presentation instance, projection case only.** `Form.Pres.Open.Cut.fibre_product` (1.0.1) states `(ins,out) '' C.fam nm = join (C.ins '' C.fam nm) (C.out '' C.fam nm) (face x = face y)`. Its side sets are the family's own projections, and its proof is a direct call of `C.amalg nm`. So it is exactly h2m89gmt item 4 and adds nothing to `Cut.amalg`. This is now formal:
  - `CE22.cut_fibre_product_iff_amalg` proves `fibre_product ↔ Amalg (C.pre nm)` for every sealed cut and naming.
  - The reverse direction uses only the Amalg hypothesis and `C.face_compat`.
  - It is proved against release 1.0.1 alone; no B002 imports are needed.

Today, wc6w95nz §7 says "No Lean relates" the two derivations, and the cards are joined only by a bare `relates`. The statement about deriving Amalg stays true: neither derivation of Amalg is obtained from the other. But the "fibre product" in the two cards means different things, an independent-sides fibre product for trees and a projection fibre product for presentations. A reader who sees the same words in both cards, and both cards under the concept "fibre product", will take them as the same theorem. The proposal makes h2m89gmt the stated point of comparison and records the gap as an open question: a presentation analogue of `cut_image` with independently defined sides.

## Lean written for this proposal

`ce22-dbfb30:ce22/CutFibreProduct.lean` (sha256 `47fe1974bab167ba6990bd1cff0f6d74eaa5a9b19838ed4a21ce14378be8a88c`), importing `Form.OpenGlue` only:

```lean
theorem CE22.cut_fibre_product_iff_amalg {R : Form.Pres} (C : Form.Pres.Open.Cut R)
    (nm : Nat → Form.Pres.Open.Side) :
    ((fun G => (C.ins G, C.out G)) '' C.fam nm =
      Cascade.Assembly.join (C.ins '' C.fam nm) (C.out '' C.fam nm)
        (fun x y => C.face x = C.face y)) ↔
    Cascade.Assembly.Amalg (C.pre nm)

theorem CE22.cut_fibre_product_of_amalg ... :=   -- = released fibre_product, via the iff and C.amalg
  (cut_fibre_product_iff_amalg C nm).2 (C.amalg nm)
```

**`lean_check` result:**
- ok, exit 0, fresh elaboration on 1.0.1+lean4.36.0-1657eb89fad5eb75;
- no errors, no sorryAx;
- axioms: propext, Classical.choice, Quot.sound (3 declarations audited);
- one warning: `Set.mem_setOf_eq` is deprecated in favour of `Set.mem_ofPred_eq`. It is cosmetic.

**Status:** formal, but only in this unpublished workspace. The study forbids `workspace_publish`. Before a card cites the theorem as durable Lean, a commission with publishing rights must publish it, or a formalizer must restate it, for example as a lemma beside `fibre_product` in `Form/OpenGlue.lean`. Until then, the card text in C3/C4 marks it "(formal at CE-22 workspace ce22-dbfb30, unpublished)".

## Changes

### C1 add_relation eatw8ek2 → kgmk83rg (`relates`)

Note:
> §3: Cut.fibre_product is irect_iff's form for the family's image (side sets are its own projections; ι = κ = C.face via Cut.pre). It is equivalent to Amalg (C.pre nm) (CE22.cut_fibre_product_iff_amalg, unpublished CE-22 workspace).

- Evidence: `Form.Pres.Open.Cut.fibre_product` @ 1.0.1+lean4.36.0 (type and proof read from the build; the proof calls `C.amalg`); `Cascade.Assembly.irect_iff`; the CE22 lean_check above.
- Confidence: high.

### C2 add_relation eatw8ek2 → h2m89gmt (`relates`)

Note:
> §3: Cut.fibre_product is image_eq_join_iff's left side for S = C.pre nm with Γ₁, Γ₂ the projections C.ins '' C.fam nm, C.out '' C.fam nm. That is item 4's case, where both identifications hold trivially (proj_conditions_trivial), so it adds nothing to Cut.amalg. The tree analogue Tree.cut_image (wc6w95nz §1) is the case with independently defined side families (cut_image_of_amalg_cut via image_eq_join_of).

- Evidence:
  - the fibre_product source (Form/OpenGlue.lean 569–579, v1.0.1);
  - the `Research.B002.image_eq_join_iff` receipt from inspect_experimental, 2026-12-15T03:14:36Z;
  - the `Research.B002.cut_image_of_amalg_cut` receipt, 2026-12-15T03:18:36Z (value refs `image_eq_join_of`, `Tree.amalg_cut`, `ins_image_cut`, `out_image_cut`).
- Type: `relates`, not `depends_on` or `refines`. eatw8ek2's release Lean does not rest on B002, and eatw8ek2 does not narrow h2m89gmt.
- Confidence: high.

### C3 revise wc6w95nz §7 and §8 (substantive)

Reason: §7's "no Lean relates" is narrowed. Both fibre products are instances of h2m89gmt's `image_eq_join_iff`, at opposite ends, and the presentation one is equivalent to `Cut.amalg`.

**§7, "Sealed cuts of presentations (parallel)"**:
- Replace the Warrant line with: "Warrant: formal (adopted 1.0.1, `Form/OpenGlue.lean`) for the cited release theorems; the equivalence with Amalg is formal at an unpublished CE-22 workspace; the comparison with §1 is argued."
- Replace the body after the Warrant line with:

> `Form.Pres.Open.Cut.amalg C nm : Cascade.Assembly.Amalg (C.pre nm)` concludes the same predicate for sealed cuts of presentations. It is proved by recombination (`C.recomb`, `recomb_completes`, `ins_recomb`, `out_recomb`).
>
> Its companion `Form.Pres.Open.Cut.fibre_product` states `(ins,out) '' C.fam nm = join (C.ins '' C.fam nm) (C.out '' C.fam nm)` over `C.face x = C.face y`.
>
> The two "fibre products" are instances of `Research.B002.image_eq_join_iff` (h2m89gmt) at opposite ends:
> - The presentation one takes as side sets the family's own projections. Both identifications then hold trivially (`Research.B002.Critic.proj_conditions_trivial`), and the statement is equivalent to `Amalg (C.pre nm)`: `CE22.cut_fibre_product_iff_amalg` (formal at CE-22 workspace ce22-dbfb30, `ce22/CutFibreProduct.lean`, sha256 47fe1974…, build 1.0.1+lean4.36.0-1657eb89fad5eb75, unpublished). It is the `irect_iff` form (kgmk83rg).
> - The tree one (§1) takes as side sets the side trees' own families, which are defined without the whole family. It needs the identifications (`Research.B002.cut_image_of_amalg_cut` through `image_eq_join_of`; §3).
>
> No Lean derives either class's Amalg from the other's. They remain parallel derivations of Amalg for two constructed classes.

**§8, "Open"**: replace the item "Whether there is any relation between tree cuts and sealed presentation cuts (§7)." with:

> A presentation analogue of `Tree.cut_image`: side families for a sealed cut defined without reference to the whole completion family (for example, admitted inside parts and admitted outside parts), for which both identifications of h2m89gmt hold. `Cut.fibre_product` as released is only the projection case (§7).

- Evidence: as for C1 and C2. No card `depends_on` wc6w95nz §7; the inbound links are ft486vyz and mbd47gtw, both `relates`, and both on §1/§3-type content.
- Confidence: medium-high. The mathematics is checked. Whether the archivist may cite unpublished workspace Lean is a policy matter; if not, drop that citation and mark the equivalence "(argued; Lean in CE-22 workspace)".

### C4 revise eatw8ek2 §3 and Open (substantive; lean_add `Form.Pres.Open.Unsaturated.amalg_but_no_saturation` @ 1.0.1+lean4.36.0)

**§3, "Sealed cuts with a naming discipline amalgamate"**: append after the sentence ending "(`Form.Pres.Open.Cut.fibre_product`)":

> Here the side sets are the family's own projections, so `fibre_product` is equivalent to `Cut.amalg`: `CE22.cut_fibre_product_iff_amalg` (formal at CE-22 workspace ce22-dbfb30, unpublished; h2m89gmt item 4; `irect_iff`, kgmk83rg). It says nothing about inside or outside families defined independently of the completions; compare `Tree.cut_image` (wc6w95nz §1, §7).
>
> Amalgamation does not give saturation here. For the sealed cut `Form.Pres.Open.Unsettled.C` with naming `Unsettled.nm`, `Form.Pres.Open.Unsaturated.amalg_but_no_saturation` proves `Amalg (C.pre nm)` together with ¬`RightSat (val …) (outRel …)` and ¬`LeftSat (insRel …) (val …)`.

**Open**: add the item:

> Independently defined sides at a sealed cut. Are there inside and outside families, defined from the presentation without the whole completion family, whose join over face values is the family's image (both identifications of h2m89gmt), as `Tree.cut_image` gives for trees? `fibre_product` gives only the projection case.

Evidence:
- `amalg_but_no_saturation`: re-read by the lead from the compiled 1.0.1 build (Form.OpenGlue lines 1052–1060). Its axioms are propext, Classical.choice and Quot.sound. inspect_definition reports that no research record cites it.
- The fibre_product evidence is as for C1.

Confidence: medium-high.

### C5 add_relation eatw8ek2 → rka6yn9p (`relates`)

Note:
> §3: Cut.field_local is Cascade.Assembly.field_of_amalg applied to (C.pre nm, C.amalg nm), i.e. rka6yn9p §2 at sealed cuts; rka6yn9p §5 lists Cut.amalg. Replaces the link to pbgrd94f, which is retired into rka6yn9p.

- Evidence: the value of `Form.Pres.Open.Cut.field_local` is `Cascade.Assembly.field_of_amalg (C.pre nm) (C.amalg nm) q i o` (archivist-2, inspect_definition at 1.0.1). pbgrd94f carries the retired flag into rka6yn9p.
- Leave the existing eatw8ek2 → pbgrd94f relation in place; it is history.
- Confidence: high.

### C6 add a note to wc6w95nz → h4xberj4 (`relates`; it currently has no note)

Note:
> §5: h4xberj4 records exact separator message passing for tree-structured listed families (Tree.separator_at, eval_local_at); §5 splits Tree.separator into a cut fact (peel_step via iface_of_ins_ident) and message exactness. Its multi-node residual is ef2dv683.

- Call: `research_relate(id="wc6w95nz", relation="relates", target="h4xberj4", note=…)`.
- Fallback: if the service refuses this as an existing relation, remove the relation with the reason "re-add with note" and add it again with the note.
- Confidence: medium. The note's content is from archivist-2's reading of h4xberj4; the lead did not re-read h4xberj4.

### C7 revise rka6yn9p §5 (wording only, not substantive)

In §5, "Constructions that amalgamate":
- Replace "(record tc39pgka); edge cuts are not derived (qwz9zeh5)" with "(wc6w95nz §1, §5); edge cuts are not derived directly (wc6w95nz §6)".
- After "`Form.Pres.Open.Cut.amalg`", append "; eatw8ek2 §3".

Reason: tc39pgka and qwz9zeh5 are retired and carried complete into wc6w95nz; the carries are in wc6w95nz's relations, into §1 and §4. This change repoints only.

Confidence: high.

### C8 add_relation eatw8ek2 → gc35qens (`relates`)

Note:
> §3: Form.Pres.Open.Unsaturated.amalg_but_no_saturation, a sealed cut that amalgamates but is neither right- nor left-saturated: a presentation instance of Amalg without saturation, beside Cascade.Assembly.Unsaturated.amalg_without_saturation. Which part of saturation fails (closure or FD) is not checked.

- Evidence: the theorem as in C4; research_partners places gc35qens among the top partners of the three seeds.
- Confidence: medium. The lead did not read gc35qens.

### C9 maintain_index (citation receipts)

Run `research_maintain` index_citations with the lean_citation receipts from inspect_experimental at 1.0.1+lean4.36.0-1657eb89fad5eb75, produced 2026-12-15 by archivist-2 in workspace ce22-dbfb30:
- h2m89gmt ← `Research.B002.amalg_iff_irect_image` (no axioms) and `Research.B002.Diag.separation` (propext, Quot.sound); CutAbstract.lean @ exp:50ea1fbdff63b481d6ee9b5b07a3672ebd89fe24, sha256 7bc6dec2…a070.
- wc6w95nz ← `Research.B002.cut_image_of_amalg_cut` (propext, Quot.sound); CutTree.lean @ exp:50ea1fbd…, sha256 471f61f6…4150.

If the receipts are not retrievable by the archivist who executes this, re-run inspect_experimental on those three declarations at that source first.

Confidence: high.

### C10 retag wc6w95nz (optional)

Add the concepts "realized halves" and "sealed cut", so that research_on reaches §3 and §7.

Confidence: low. research_on("fibre product") already returns both wc6w95nz and eatw8ek2.

## Rejected

- **R1: split wc6w95nz.** It is one piece of mathematics, the fibre product at tree cuts and what follows from it. Each section states its warrant, and the abstract formal core already stands as h2m89gmt. A difference in warrant is not by itself a reason to fragment a card.
- **R2: change versions or flags.** Versions are immutable. The flags are accurate: `search_theorems` finds no `Research.B002.*` declaration in 1.0.1 ("image_eq_join", "irect_image" return nothing), so a "checked under 1.0.1" mark would mislead.
- **R3: de-duplicate the relations to rka6yn9p from wc6w95nz and from h2m89gmt.** Their notes are distinct.
- **R4: remove eatw8ek2's `relates` p6fvt4a4.** It is redundant beside the carry but harmless.
- **R5: align the "fibre product" concept tags.** Both cards already carry the tag. C3 and C4 address the real problem, which is that the words mean two different things.
- **R6: make eatw8ek2 `depends_on` h2m89gmt.** eatw8ek2's release Lean does not rest on B002. `relates` is the honest type. Even once `cut_fibre_product_iff_amalg` is published, it is proved without B002.
- **R7: link zhy7fm8z, g5xq3kc4, svq87cz7 and qfkb5vs9.** research_partners shows overlap only through `relates` hubs, and those cards were not read. They are reading leads, not changes.
- **R8: open a new opportunity card for the presentation analogue.** For now it is the boundary of these two accounts, so it goes in their Open sections (C3, C4).

## Not established

- Whether the archivist service accepts citations to unpublished workspace Lean (C3/C4). The fallback is stated in C3.
- How `research_relate` handles adding a note to an existing relation (C6). The fallback is stated in C6.
- The precise failure in C8: whether the Unsettled family fails gc35qens's closure or its FD condition.
- The contents of h4xberj4 and gc35qens as summarized in C6/C8. They come from archivist-2's reading; the lead did not read them.
- The partner cards zhy7fm8z, g5xq3kc4, qfkb5vs9, svq87cz7, g6p5s5pf, fra7gbm3, bvcst567, q8p99ch6 and zess25gx were read by title only.
- No independent case-bank draws and no independent review were made. This is an organization proposal, not a conclusion.
