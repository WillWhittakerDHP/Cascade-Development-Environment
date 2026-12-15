# CE-22 proposal: organizing the accounts around wc6w95nz, eatw8ek2 and h2m89gmt

**Proposal mode only.** Nothing has been written to the research memory. Analysis by the archivist (DIGEST, focused). The lead checked it and added Lean (`ce22/SealedFibreProduct.lean`). Foundation: release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Memory head read: `3c0705edd3520986a7e7eb814bee5449e628dbbd`.

## Schema of `proposal.json`

A JSON array of change objects with these fields:

- `id`: P1…P16.
- `action`: one of `add_relation`, `remove_relation`, `revise`, `no_change`, `for_formalizer`.
- `source`, `target`: card keys. A relation runs from `source` to `target`. A revise names only `target`.
- `relation`: the relation type. `note`: the relation note, verbatim.
- `section`: the heading to replace or append to. `text`: the replacement text. It is given in full in this file under the same id; the JSON gives a pointer to it when the text is long.
- `substantive`: the revision kind.
- `reason`: the reason string to pass to the write tool.
- `evidence`: a list of evidence ids (E1…E13 below) or descriptions.
- `rationale`: why the change is proposed.
- `order`: the execution order.

Every write passes `commission: "CE-22"` and the executing archivist's participant id.

**Execution order:** P16 is already done (E13). Then P3a, P3b, P6, P4, P5 (relations), P1, P2, P7, P8 (revisions).

## The finding the proposal rests on

The memory now treats the tree-cut fibre product (`Tree.cut_image`, in wc6w95nz) and the sealed-cut fibre product (`Form.Pres.Open.Cut.fibre_product`, in eatw8ek2) as "parallel derivations with no Lean relating them" (wc6w95nz §7, §8). That reading is wrong at the level of the statements.

- **`Cut.fibre_product` takes the family's own projections as its side sets.** They are `C.ins '' C.fam nm` and `C.out '' C.fam nm`. It is therefore the projection case of h2m89gmt's `image_eq_join_iff` (item 4), where both identifications are trivial, and it is *equivalent* to `Cut.amalg`. This is now proved against the release (E13).
- **`Tree.cut_image` takes the side trees' own families as its side sets.** Those families are defined without the whole family. So it is strictly stronger than `Tree.amalg_cut`: it adds the two identifications, and `fits_append` supplies them (wc6w95nz §3).
- **What does not transfer** from tree cuts to sealed cuts is the identification step. Release 1.0.1 defines no family of inside or outside parts of a sealed cut independently of the completions of the whole presentation.
- **What really is parallel** is only the two *Amalg proofs*: independence given the root value (`fits_append`) for trees, and recombination (`recomb_completes`) for sealed cuts.

The organizational consequence: there is no single hub card. Two hubs are needed.

- h2m89gmt is the hub for *independently supplied side sets*. That is where trees have content and sealed cuts so far do not.
- rka6yn9p is the catalogue of *constructions that amalgamate*. That is where both `Tree.amalg_cut` and `Cut.amalg` belong, and where `Cut.fibre_product` belongs, as its §1 fibre-product form.

eatw8ek2 is currently not linked to either hub (E8).

## Evidence

- **E1.** `Form.Pres.Open.Cut.fibre_product`, release 1.0.1.
  - Statement: `(fun G => (C.ins G, C.out G)) '' C.fam nm = join (C.ins '' C.fam nm) (C.out '' C.fam nm) (fun x y => C.face x = C.face y)`.
  - Its proof uses only `C.amalg nm` and `C.face_compat`.
  - Source: `LEAN/Form/OpenGlue.lean` @ 1.0.1, lines 546–579, sha256 e280e492…, read by the lead.
  - It has no users (`trace_dependencies`, archivist).
- **E2.** Same file. `def pre`: ins := C.ins, out := C.out, ι = κ := C.face. `amalg` is proved by `recomb`, `recomb_completes`, `recomb_disc`, `ins_recomb` and `out_recomb`. `field_local` := `Cascade.Assembly.field_of_amalg (C.pre nm) (C.amalg nm)`.
- **E3.** `B1B91Lex.amalg_iff_image_eq_join` (B1B91/Lex1Probes.lean @ exp:14e3483a73508e72db705ac994ab1426335c807d, lines 123–151; cited in rka6yn9p §1).
  - It is the same equivalence for any PreSurgery, and its docstring cites `Cut.fibre_product`.
  - Read by the archivist (source only, not compiled).
- **E4.** `Research/B002/CutAbstract.lean` @ exp:50ea1fbd: `image_eq_join_iff`, `amalg_of_image_eq_join`, `image_eq_join_of` and `amalg_iff_irect_image`. Also h2m89gmt item 4 and `Research.B002.Critic.proj_conditions_trivial`.
- **E5.** `Cascade.TreeFamily.Tree.cut_image`, release 1.0.1.
  - Its side sets are `{x | ⟨vals,F⟩.Fits x}` and `{y | ⟨vals,G⟩.Fits y}`.
  - It is proved from `fits_append`, `fits_append_split`, `len_of_fits` and `splitAt_append`.
- **E6.** `LEAN/Cascade/Assembly.lean` @ 1.0.1, lines 1–200: the definitions of `PreSurgery`, `Amalg` and `join`, and `irect_iff` and `fieldEq_iff_amalg`. Read by the lead.
- **E7.** `trace_dependencies used_by Form.Pres.Open.Cut.amalg` gives `fibre_product`, `field_local` and `Unsaturated.amalg_but_no_saturation`.
- **E8.** `research_between(eatw8ek2, h2m89gmt)` at head 3c0705ed: no direct link. All 5 paths go through `relates` hubs; the specific view gives 0 paths.
- **E9.** `research_partners([wc6w95nz, eatw8ek2, h2m89gmt])` at head 3c0705ed: 29 partners in the "all" view, 0 in the specific view.
- **E10.** `research_get` on:
  - rka6yn9p §1 and §5 (§5 cites tc39pgka and qwz9zeh5, both retired into wc6w95nz);
  - q5h377qr §2, bz9d6c7m, a49zgm4a, cak2y76n and pby9dm6q;
  - pbgrd94f (retired into rka6yn9p).
- **E11.** `research_history rka6yn9p`: no card `depends_on` rka6yn9p, and the current revision has no reviews.
- **E12.** `research_grounds wc6w95nz`: continuous, not exposed. Every inbound link to wc6w95nz and to eatw8ek2 is `relates`, so no `depends_on` dependent is exposed by revising either card.
- **E13 (new Lean, lead).** `ce22-ee0ea2 : ce22/SealedFibreProduct.lean`, sha256 78b75ffc…, imports `Form.OpenGlue` only (release). **lean_check: ok**, fresh elaboration on 1.0.1+lean4.36.0-1657eb89fad5eb75, check_id b6bf9dc4dabe49a8a30a18d37e2826a0. No errors, no sorryAx; one deprecation warning (`Set.mem_setOf_eq`). Axioms: propext, Quot.sound and Classical.choice, over 4 declarations. Classical.choice was not present in B002's abstract theorems; it is presumably inherited from the Form imports, not traced. The file contains:
  - `CE22.amalg_iff_image_eq_join_proj`: for any `PreSurgery S`, `Amalg S ↔ (ins, out) '' Γ = join (ins '' Γ) (out '' Γ) (ι x = κ y)`. This is a release-only restatement of E3 and of h2m89gmt item 4.
  - `CE22.cut_amalg_of_fibre_product`: the statement of `Cut.fibre_product` implies `Amalg (C.pre nm)`. This converse is not in the release.
  - `CE22.cut_fibre_product_via_general`: `Cut.fibre_product` re-derived from `Cut.amalg` through the general lemma.
  - The workspace is unpublished. A card citing E13 should cite it as experimental at the workspace commit once it is published, or as "checked in CE-22, unpublished".

## Changes

### P1. Revise wc6w95nz §7 (substantive)

Replace the section "7. Sealed cuts of presentations (parallel)" with the following.

> ## 7. Sealed cuts of presentations: the same amalgamation, without independently defined sides
>
> Warrant: formal. The release declarations are formal at adopted 1.0.1 (`Form/OpenGlue.lean`). The equivalence of `Cut.fibre_product` and `Cut.amalg` is formal at CE-22 (`CE22.amalg_iff_image_eq_join_proj`, `CE22.cut_amalg_of_fibre_product`; experimental, release imports only). The comparison with tree cuts is argued.
>
> `Form.Pres.Open.Cut.amalg C nm : Cascade.Assembly.Amalg (C.pre nm)`. Here `C.pre nm` is the PreSurgery on the disciplined completions `C.fam nm` with ins = `C.ins`, out = `C.out` and ι = κ = `C.face`. It is proved by recombination (`C.recomb`, `recomb_completes`, `recomb_disc`, `ins_recomb`, `out_recomb`). It is the sealed counterpart of `Tree.amalg_cut`, which is proved from `fits_append` (§4).
>
> `Form.Pres.Open.Cut.fibre_product` is not the sealed counterpart of `Tree.cut_image`. Its side sets are the projections `C.ins '' C.fam nm` and `C.out '' C.fam nm` of the family itself. So it is the projection case of `Research.B002.image_eq_join_iff` (h2m89gmt item 4), where both identifications hold trivially, and it is equivalent to `Cut.amalg`:
> - its release proof uses only `C.amalg` and `C.face_compat`;
> - the converse is `CE22.cut_amalg_of_fibre_product`;
> - `B1B91Lex.amalg_iff_image_eq_join` (rka6yn9p §1) is the same equivalence for any PreSurgery.
>
> `Tree.cut_image` is strictly more. Its side sets are the side trees' own families, defined without the whole family. By §3, what it adds to `Tree.amalg_cut` is exactly the two identifications, which `fits_append` supplies.
>
> The first inference that does not transfer from tree cuts to sealed cuts is that identification step. Release 1.0.1 defines no family of inside or outside parts of a sealed cut independently of the completions of the whole presentation. So `Cut.fibre_product` has nothing to add beyond amalgamation.
>
> What the two classes share: both are `Cascade.Assembly.Amalg` for a PreSurgery. Their field-locality corollaries go through the release characterization: `Tree.fieldEq_cut` through `fieldEq_iff_amalg` (§4), and `Cut.field_local` through `field_of_amalg` (rka6yn9p). The two amalgamation proofs, independence given the root value versus recombination of sealed parts, remain separate derivations for two constructed classes. No Lean embeds tree families in sealed cuts or the reverse.

- **Reason:** "CE-22 DIGEST. Cut.fibre_product's side sets are the family's own projections (Cut.pre: ins=C.ins, out=C.out, ι=κ=C.face), so it is the projection case of image_eq_join_iff and is equivalent to Cut.amalg (CE22.cut_amalg_of_fibre_product, lean_check ok). 'Parallel' is narrowed to the two Amalg proofs, and the first non-transferring step (no independently defined sealed side families) is named. No existing formal statement or Lean citation changes; CE22 declarations are added."
- **Lean citations to add to wc6w95nz:**
  - `CE22.amalg_iff_image_eq_join_proj`
  - `CE22.cut_amalg_of_fibre_product`
  - `Form.Pres.Open.Cut.fibre_product`
  - `Form.Pres.Open.Cut.pre`
  - each with path `ce22/SealedFibreProduct.lean` and build `1.0.1+lean4.36.0-1657eb89fad5eb75`.
- **Evidence:** E1, E2, E3, E4, E5, E13. **Grade:** unchanged (argued).

### P2. Revise wc6w95nz §8 (substantive)

Replace the bullet "Whether there is any relation between tree cuts and sealed presentation cuts (§7)." with:

> - A sealed counterpart of `Tree.cut_image`: side families of a sealed cut defined without the whole presentation's completions, with the two identifications proved for them. §7 shows that the release's `Cut.fibre_product` is only the projection case; the identification step is what is missing (eatw8ek2 §Open). Whether tree families embed in sealed cuts, or the reverse, has not been studied.

- **Reason:** "CE-22 DIGEST. The §8 item is narrowed by §7's comparison."
- **Evidence:** as for P1.

### P3. Re-qualify the relation wc6w95nz → eatw8ek2

- **P3a. Remove** the relation wc6w95nz → eatw8ek2 (`relates`), note "§6: the parallel derivation of Amalg for sealed cuts". Reason: "the note cites the wrong section (sealed cuts are §7) and the superseded 'parallel' reading".
- **P3b. Add** the relation wc6w95nz → eatw8ek2 (`relates`), with note: "§7: Cut.amalg is the sealed-cut amalgamation (by recombination); Cut.fibre_product is Amalg restated over the family's own projections (projection case of h2m89gmt item 4; equivalence formal at CE-22), not a counterpart of Tree.cut_image."
- **Evidence:** the wc6w95nz relations list (`research_get`), P1.

### P4. Add the relation eatw8ek2 → h2m89gmt (`relates`)

Note: "§3: Form.Pres.Open.Cut.fibre_product is image_eq_join_iff at S = C.pre nm with the projection side sets (item 4), where both identifications are trivial; a sealed cut has no independently supplied side sets, so the identifications have no content there yet (wc6w95nz §7)."

- **Type:** `relates`, not `depends_on`. eatw8ek2's release theorems do not rest on h2m89gmt's experimental Lean. A `depends_on` link would wrongly expose a formal release card to an experimental one.
- **Evidence:** E1–E4, E8, E13.

### P5. Add the relation eatw8ek2 → rka6yn9p (`relates`)

Note: "§3: Cut.amalg is a construction that amalgamates (rka6yn9p §5); Cut.field_local is the release's field_of_amalg applied to it; Cut.fibre_product is the forward direction of the fibre-product form B1B91Lex.amalg_iff_image_eq_join (rka6yn9p §1)."

- **Evidence:** E2, E3, E10.

### P6. Remove the relation eatw8ek2 → pbgrd94f (`relates`)

Reason: "pbgrd94f is retired into rka6yn9p. P5 states this connection against the current account, and the old note carries a Book locator ('§10.3')."

- **Evidence:** E10. **Order:** after P5, so that eatw8ek2 is never without the link.

### P7. Revise eatw8ek2 §3 and §Open (substantive)

Append to §3 "Sealed cuts with a naming discipline amalgamate":

> The fibre product here is over the parts' own images (`C.ins '' C.fam nm`, `C.out '' C.fam nm`), so it is amalgamation restated:
> - it is the projection case of `Research.B002.image_eq_join_iff` (h2m89gmt item 4);
> - its proof uses only `Cut.amalg` and `face_compat`;
> - conversely, it implies `Cut.amalg` (`CE22.cut_amalg_of_fibre_product`; experimental, CE-22).
>
> Unlike `Tree.cut_image` (wc6w95nz §1, §7), it does not identify realized parts with parts feasible independently of the whole.

Add a bullet to "Open":

> - Independent side families for sealed cuts. Is there a family of inside parts (and one of outside parts) of a sealed cut defined without the completions of the whole presentation, for which the realized parts are exactly the feasible parts with a face-matched partner? One candidate is the disciplined parts admitted by the inside and outside pieces alone. With amalgamation (§3), such a family would give a fibre product over independently feasible parts, the sealed counterpart of `Tree.cut_image` (h2m89gmt; wc6w95nz §3, §7). §2's local summaries of each piece suggest a candidate. Nothing is proved.

- **Reason:** "CE-22 DIGEST. Places Cut.fibre_product against the abstract characterization (equivalence formal at CE-22), and records the open sealed counterpart of the tree fibre product. Release statements and Lean unchanged."
- **Lean citation to add:** `CE22.cut_amalg_of_fibre_product` (path `ce22/SealedFibreProduct.lean`, build `1.0.1+lean4.36.0-1657eb89fad5eb75`).
- **Warrant line to amend:** add "except `CE22.cut_amalg_of_fibre_product`, experimental at CE-22 (release imports only)" after the existing RR14C2 exception.
- **Grade:** stays formal.
- **Evidence:** E1–E5, E13.

### P8. Revise rka6yn9p §5 "Constructions that amalgamate" (substantive)

Replacement:

> ## 5. Constructions that amalgamate
> The results above are characterizations; whether a family built from constructors amalgamates is proved family by family. Proved:
> - **Cuts of tree families at a node:** `Cascade.TreeFamily.Tree.amalg_cut` and `Tree.amalg_at` (release 1.0.1).
>   - The fibre product `Tree.cut_image` is stronger than Amalg. Its side sets are the side trees' own families, so it adds the two identifications of h2m89gmt, and it also yields the separator. Account: wc6w95nz §1, §3–§5.
>   - Edge cuts are one-variable cuts only when their compatibility is difunctional (wc6w95nz §6).
> - **Sealed cuts of presentations under a naming discipline:** `Form.Pres.Open.Cut.amalg` (eatw8ek2 §3).
>   - `Form.Pres.Open.Cut.fibre_product` is §1's fibre-product form (`B1B91Lex.amalg_iff_image_eq_join`) at `C.pre nm`.
>   - It is taken over the parts' own images, so it is equivalent to Amalg and adds nothing to it (`CE22.cut_amalg_of_fibre_product`, CE-22; wc6w95nz §7).
> - **Surgeries with a gluing map** (`ISurgery.amalg`).
> Failures and limits: record d73zg246.

- **Reason:** "CE-22 DIGEST. Retired pointers (tc39pgka, qwz9zeh5, both carried complete into wc6w95nz) are replaced by the current account. Cut.fibre_product is placed as §1's fibre-product form at a sealed cut. The difference between Tree.cut_image and Amalg is noted. No formal statement changes."
- **Evidence:** E3, E5, E10, E11, E13.

### P9–P15. No change

- **P9. h2m89gmt.** It stays the abstract hub for independently supplied side sets. Item 4 already states the projection case that `Cut.fibre_product` instantiates, and P4 links eatw8ek2 to it. A revision would flag wc6w95nz, which `depends_on` h2m89gmt, for no change of content.
- **P10. q5h377qr.** Its "refines h2m89gmt" relation is right: §2 re-derives the theorem as `recon_eq_iff`. A merge would erase the extraction/reconstruction generality.
- **P11. a49zgm4a.** It is an open question whose Known section already carries h2m89gmt items 1 and 4. The sealed-cut fact does not bear on its constrained carriers.
- **P12. bz9d6c7m.** Its "Cut amalgamation is the lift" section is argued and consistent with P1. It is about two-view gluing, not constructions.
- **P13. cak2y76n and pby9dm6q.**
  - cak2y76n (`eqRep_iff_difunctional`) is already related from wc6w95nz §6.
  - pby9dm6q, the message-passing account, relates hwz85gr5, which is retired into wc6w95nz; the link resolves through it.
  - Keep both separate: different theorems, different costs.
- **P14. wc6w95nz grade and version.** Argued is right: its scope and readings are argued, and a grade is not raised in place. `exp:bb9b8843` is the vocabulary of the B1A02 declarations it cites. Do not mark it checked against 1.0.1, because most of its declarations are experimental.
- **P15. Partner leads.** zhy7fm8z, g5xq3kc4, gc35qens, qfkb5vs9, g6p5s5pf, fra7gbm3, bvcst567, svq87cz7, q8p99ch6 and zess25gx are reached only through `relates` hubs (pby9dm6q, j8f9c3fc, vhh3gh9e, ef2dv683, rka6yn9p). The specific view of `research_partners` gives 0 (E9). No relation is warranted.

### P16. For the formalizer: discharged

The archivist asked for a proof that `Cut.fibre_product` follows from `Cut.amalg` through the general equivalence. The lead proved it and the converse against the release alone (E13). What remains for a formalizer:
- (a) Publish `ce22/SealedFibreProduct.lean`, or move `amalg_iff_image_eq_join_proj` into `Cascade.Assembly` beside `irect_iff`, of which it is the PreSurgery form. A release candidate could then state `Cut.fibre_product` as `(amalg_iff_image_eq_join_proj _).1 (C.amalg nm)`.
- (b) The real open problem is P7's Open bullet: construct independent side families for sealed cuts, and prove both identifications for them.

## Considered and not proposed

- **Merging wc6w95nz and eatw8ek2 into one "fibre products at cuts" account.** Rejected. It would erase the distinction the proposal exists to keep: tree cuts have independently defined sides, and sealed cuts do not.
- **Making h2m89gmt the single hub.** Rejected for the same reason. h2m89gmt's content (the identifications) is empty at sealed cuts.

## Not established

- The archivist's statements about experimental sources (B1B91, B002, B026) were read, not compiled. E13 re-proves the needed general lemma against the release, so nothing proposed depends on them being compiled.
- Why Classical.choice appears in E13's axiom set was not traced.
- h4xberj4, ef2dv683, vhh3gh9e, kgmk83rg and j8f9c3fc were not read in full.
- No case-bank draws and no independent review were made. These are organizational proposals, not conclusions.
