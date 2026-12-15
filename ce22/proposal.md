# CE-22 proposal: organizing the memory around wc6w95nz, eatw8ek2, h2m89gmt

Proposal mode only. Nothing here has been written to the research memory.

Prepared by: an architect (COMPARE + CRITIQUE), an archivist (DIGEST, proposal mode) and the lead investigator. The lead checked the Lean and edited the final text. Build: active release 1.0.1 (`1.0.1+lean4.36.0-1657eb89fad5eb75`). Memory head when read: `3c0705edd3520986a7e7eb814bee5449e628dbbd`.

## Schema of `proposal.json`

`{meta, evidence[], changes[], rejected[], must_not[], unresolved[]}`.

`evidence[]` = `{id, what}`.

`changes[]` = `{id, order, op, card, ...}`:
- `op` is one of `revise`, `relate`, `relate_note_fix`.
- For `revise`: `revision_kind` (`wording` | `substantive`), `expect_revision` (the revision id to confirm before revising), `reason` (the revision reason text to submit), `replacements[]` = `{section, current_text, replacement_text}` (`current_text: null` means append at the end of the section), `lean_add[]` (citation objects), `evidence[]`.
- For `relate` and `relate_note_fix`: `relation_type` (checked against `research_schema`: motivates, supports, refutes, answers, objects_to, refines, supersedes, depends_on, relates, same_claim_as, carries), `target`, `note`, `reason`, `evidence[]`.

`rejected[]` = `{direction, reason, evidence[]}`, where direction ids D1–D11 refer to `ce22/architect/structure.json`.

`must_not[]` and `unresolved[]` are strings.

The architect's structural file is `ce22/architect/structure.json`, with `ce22/architect/report.md`. The Lean is in `ce22/ProjFibre.lean`.

## The mathematics in one page (for the teacher and the applying investigator)

A cut of a family Γ is a `Cascade.Assembly.PreSurgery`: halves `ins`, `out` and interface readouts ι, κ. "The family is the fibre product of its parts at the cut" has two senses, and the memory currently runs them together.

**(i) The projection sense.** The pair image equals the join of the family's own inside parts and its own outside parts, over equal interface value.
- For every PreSurgery this is equivalent to `Amalg`. Durable lemma: `B1B91Lex.amalg_iff_image_eq_join`, recompiled on 1.0.1. Re-proved in this commission: `CE22.image_eq_join_proj_iff`.
- It is h2m89gmt item 4, and `Cascade.Assembly.irect_iff` in kgmk83rg.
- **`Form.Pres.Open.Cut.fibre_product` (eatw8ek2 §3) is this sense.** Its side sets are `C.ins '' C.fam nm` and `C.out '' C.fam nm`, and it is proved from `Cut.amalg` and `face_compat` alone. `CE22.cut_fibre_product_of_amalg` and `CE22.cut_amalg_of_fibre_product` show it is *equivalent* to `Cut.amalg`. Read as a theorem, it adds nothing to amalgamation.

**(ii) The independent-sides sense.** The image equals the join of side families defined *without reference to the whole family*.
- By h2m89gmt (`Research.B002.image_eq_join_iff`), this is Amalg plus two identifications of realized halves with side-feasible halves. No one of the three conditions follows from the other two.
- **`Cascade.TreeFamily.Tree.cut_image` (wc6w95nz §1) is this sense.** Its side sets are `Fits⟨vals,F⟩` and `Fits⟨vals,G⟩`, and `Forest.fits_append` supplies the identifications.
- Its backward direction glues side-feasible halves that occur in no member. Example: `Research.B002.Example.feasible_not_realized`.

**What does and does not transfer between trees and presentations:**
- Both Amalg proofs recombine two *realized* members: `fits_append` inside `Tree.amalg_cut`, and `recomb_completes` inside `Cut.amalg`. At the level of Amalg they are parallel.
- The first step that fails to transfer is the choice of side sets. The release has no notion of a presentation part that is admissible without being part of a completion, and `recomb_completes` assumes `R.Completes G₁` and `R.Completes G₂`. So there is no presentation counterpart of `cut_image`. That is a genuine open problem; change C1(c) states it.

**Order of generality:** q5h377qr §2 (extraction/reconstruction) ⊇ h2m89gmt (arbitrary side sets) ⊇ the projection case (kgmk83rg; rka6yn9p §1; h2m89gmt item 4). The existing `refines` edges h2m89gmt→kgmk83rg and q5h377qr→h2m89gmt agree with this order.

**A factual error the memory carries.** rka6yn9p §5 says `Tree.amalg_cut`/`amalg_at` are proved "through the fibre product `Tree.cut_image`". In 1.0.1 that is false: `amalg_cut`'s proof references `fits_append`, `len_of_fits` and `splitAt_append`, not `cut_image`, and `cut_image` has zero users. The route through `cut_image` exists only experimentally (`Research.B002.amalg_cut_of_cut_image`).

## Evidence

- **E1.** `inspect_definition Form.Pres.Open.Cut.fibre_product` and `source_read LEAN/Form/OpenGlue.lean` 546–579 (release 1.0.1, sha256 e280e492…).
  - Its side sets are `C.ins '' C.fam nm` and `C.out '' C.fam nm`.
  - Its proof uses `C.amalg` and `face_compat` only.
  - `pre` sets `ins := C.ins`, `out := C.out`, `ι = κ := C.face`.
- **E2.** `inspect_definition Cascade.TreeFamily.Tree.amalg_cut`: its value_refs are `fits_append`, `len_of_fits` and `splitAt_append`, and do not include `cut_image`.
- **E3.** `trace_dependencies Cascade.TreeFamily.Tree.cut_image used_by`: count 0, complete, in 1.0.1.
- **E4.** `inspect_experimental B1B91Lex.amalg_iff_image_eq_join` @ exp:14e3483a73508e72db705ac994ab1426335c807d, B1B91/Lex1Probes.lean (lines 124–148).
  - Recompiled in ce22-3a926e on 1.0.1+lean4.36.0-1657eb89fad5eb75: sha256 e846af2f67d84849e3a3544ceb3fde217db5f9fb2cc0fc2ab4d6e97cebf0ad30, axioms propext and Quot.sound, verified 2026-12-15T03:26:40Z.
  - Statement: for every `S : PreSurgery Γ X Y I`, `Amalg S ↔ (fun m => (S.ins m, S.out m)) '' Γ = join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y)`.
- **E5.** `ce22-3a926e:ce22/ProjFibre.lean` (unpublished).
  - lean_check: ok, fresh elaboration on 1.0.1+lean4.36.0-1657eb89fad5eb75, no errors or warnings, 3 declarations, axioms Quot.sound, Classical.choice and propext. File sha256 0223b1feece803ed5d8216773f7b18ff1753c2f318975ab6bb1c2b74f740a056.
  - It proves `CE22.image_eq_join_proj_iff` (E4 with the sides swapped), `CE22.cut_fibre_product_of_amalg` and `CE22.cut_amalg_of_fibre_product`.
- **E6.** Card texts read.
  - In full: eatw8ek2 rev daefb0c0da6ac6eb, wc6w95nz rev 987f3047ee217baa, h2m89gmt rev b6bcee0b16666e22, kgmk83rg, pby9dm6q, a49zgm4a.
  - In part: rka6yn9p §1, and §5 (its text confirmed verbatim by the lead on 2026-12-15); vhh3gh9e's claim.
  - rka6yn9p has no `depends_on` inbound. It is "refined by k7jfzej7" and has no review at its current revision.
- **E7.** The architect's report and structural file (F1–F6, P1–P5, D1–D11).

## Changes (apply in this order)

### C1. Revise eatw8ek2 (one `research_revise`, substantive)

Confirm that the current revision is `daefb0c0da6ac6eb`. Submit the whole body with only the replacements (a)–(c) below.

Reason text: "CE-22: §3's fibre_product is the projection form, equivalent to Cut.amalg (B1B91Lex.amalg_iff_image_eq_join, recompiled on 1.0.1; fibre_product's proof uses only Cut.amalg and face_compat); it is distinguished from Tree.cut_image's independent-sides fibre product; §Open gains the presentation counterpart of cut_image."

**(a) The warrant paragraph.**

Current:
> except `RR14C2.Reentry.plain_locality_fails`, which is experimental Lean at the commit named in §4.

Replacement:
> except `RR14C2.Reentry.plain_locality_fails` (§4) and `B1B91Lex.amalg_iff_image_eq_join` (§3), which are experimental Lean at the commits named there.

**(b) §3, the sentence about the fibre product.**

Current:
> The family is the fibre product of its parts over face values (`Form.Pres.Open.Cut.fibre_product`), and every inside question is local at the face (`Form.Pres.Open.Cut.field_local`).

Replacement:
> The pair image of the family is the compatible join, over face values, of the family's own inside parts and its own outside parts (`Form.Pres.Open.Cut.fibre_product`). This restates amalgamation and adds nothing to it. `fibre_product` is proved from `Cut.amalg` and `face_compat` alone. Conversely, for any `Cascade.Assembly.PreSurgery`, the image equals the join of its own projections iff `Amalg` holds (`B1B91Lex.amalg_iff_image_eq_join`, B1B91/Lex1Probes.lean @ exp:14e3483a73508e72db705ac994ab1426335c807d, build 1.0.1+lean4.36.0-1657eb89fad5eb75: the projection case, h2m89gmt item 4, `Cascade.Assembly.irect_iff`). Applied at `C.pre nm`, whose halves and interfaces are `C.ins`, `C.out` and `C.face` by definition, that lemma gives `Cut.amalg` back from `fibre_product` (argued: a direct application, checked in an unpublished CE-22 workspace). It is not a fibre product over side sets defined independently of the completions, as `Cascade.TreeFamily.Tree.cut_image` is for tree families (wc6w95nz §1, §7). The release has no notion of an inside or outside part that is admissible without being part of a completion, and `recomb_completes` recombines two whole completions. Every inside question is local at the face (`Form.Pres.Open.Cut.field_local`).

**(c) §Open: append after the last bullet.**

> - Fibre product over side sets independent of the completions. `Tree.cut_image` joins side families defined without reference to the whole family, and its backward direction glues side-feasible halves that occur in no member (wc6w95nz §1, §3). The sealed-cut counterpart would define `insAdm, outAdm : Set Form.Pres.Open.Cut.Part` without reference to `C.fam nm` (for instance from the inside and outside sub-presentations) and prove that the pair image of `C.fam nm` is `join insAdm outAdm` over face equality. Since `Cut.amalg` holds, by `Research.B002.image_eq_join_iff` (h2m89gmt) this amounts to the two identifications for those sets. It needs a recombination lemma from admissible parts, not from two completions (`recomb_completes` assumes `R.Completes G₁` and `R.Completes G₂`). Whether such side sets exist, and whether the identifications hold for them, is open.

**(d) `lean_add`:** the B1B91Lex citation with its receipt (verbatim in proposal.json C1). If the service rejects a pasted receipt, rerun `inspect_experimental` with decl `B1B91Lex.amalg_iff_image_eq_join`, source `exp:14e3483a73508e72db705ac994ab1426335c807d` and path `B1B91/Lex1Probes.lean`, and use the `lean_citation` it returns.

The grade stays formal; the one argued sentence is marked, as the card's warrant line allows. Exposure: eatw8ek2 has no `depends_on` inbound.

### C2. Revise wc6w95nz (one `research_revise`, substantive)

Confirm that the current revision is `987f3047ee217baa`.

Reason text: "CE-22: §7 sharpened. The two classes are parallel at the level of Amalg, not at the fibre-product level: Cut.fibre_product is the projection form, equivalent to Cut.amalg (B1B91Lex.amalg_iff_image_eq_join), while Tree.cut_image joins independently defined sides. The §8 item points to eatw8ek2 §Open; the §1 pointer is corrected (vhh3gh9e has items, not sections)."

**(a) §1.**

Current:
> (`Research.A007.TwoNode.tree_cut_field`, vhh3gh9e §5)

Replacement:
> (`Research.A007.TwoNode.tree_cut_field`, vhh3gh9e item 5)

**(b) §7: replace the whole body under the heading "## 7. Sealed cuts of presentations (parallel)".**

Current:
> Warrant: formal (adopted 1.0.1, `Form/OpenGlue.lean`). That the two are unrelated is a statement about the absence of Lean.
>
> `Form.Pres.Open.Cut.amalg C nm : Cascade.Assembly.Amalg (C.pre nm)` concludes the same predicate for sealed cuts of presentations. It is proved by recombination (`C.recomb`, `recomb_completes`, `ins_recomb`, `out_recomb`).
>
> No Lean relates it to `Tree.cut_image` or `Tree.amalg_cut`. These are parallel derivations of Amalg for two constructed classes, and neither is known to imply the other.

Replacement:
> Warrant: formal for the declarations (adopted 1.0.1, `Form/OpenGlue.lean`; `B1B91Lex.amalg_iff_image_eq_join` experimental at exp:14e3483a73508e72db705ac994ab1426335c807d). The comparison is argued from the statements and the proofs.
>
> `Form.Pres.Open.Cut.amalg C nm : Cascade.Assembly.Amalg (C.pre nm)` concludes the same predicate for sealed cuts of presentations. It is proved by recombining two completions with equal face values (`C.recomb`, `recomb_completes`, `ins_recomb`, `out_recomb`).
>
> - At the level of Amalg the two are parallel. `Tree.amalg_cut` recombines two members by `fits_append`, and `Cut.amalg` recombines two completions by `recomb_completes`: both recombine realized members. Both feed the same field-locality step (`Tree.fieldEq_cut` through `fieldEq_iff_amalg`; `Cut.field_local` through `field_of_amalg`).
> - At the level of the fibre product they are not parallel. `Form.Pres.Open.Cut.fibre_product` joins the family's own projections `C.ins '' C.fam nm` and `C.out '' C.fam nm`. It is proved from `Cut.amalg` and is equivalent to it: this is the projection case (h2m89gmt item 4; `B1B91Lex.amalg_iff_image_eq_join`; eatw8ek2 §3). `Tree.cut_image` joins side families defined without reference to the whole family, which is the content identified in §3. The release has no presentation counterpart of `cut_image`. `recomb_completes` corresponds to `fits_append` as used in `amalg_cut`, not to `fits_append` as used in `cut_image`'s backward direction, which glues side-feasible halves that occur in no member.
> - No Lean relates the two classes, and neither is known to imply the other.

**(c) §8.**

Current:
> - Whether there is any relation between tree cuts and sealed presentation cuts (§7).

Replacement:
> - A presentation counterpart of `cut_image` (§7): side sets for sealed cuts defined without reference to the completions, with the two identifications for them. Stated in eatw8ek2 §Open.

The grade stays argued; it is never raised in place. Nothing has a `depends_on` into wc6w95nz. Optional `lean_add`: the same B1B91Lex citation as C1(d).

### C3. Revise rka6yn9p §5 "5. Constructions that amalgamate" (substantive)

Read the current revision id first. The §5 text below was confirmed verbatim on 2026-12-15.

Reason text: "CE-22: §5 said amalg_cut/amalg_at are proved 'through the fibre product Tree.cut_image'. That is false in 1.0.1: amalg_cut is proved directly from fits_append (value_refs), and cut_image has no users (trace_dependencies). The retired pointers tc39pgka and qwz9zeh5 are replaced by their current account, wc6w95nz. Cut.fibre_product is identified as §1's fibre-product form."

Current:
> The results above are characterizations; whether a family built from constructors amalgamates is proved family by family. Proved: cuts of tree families at a node (`Cascade.TreeFamily.Tree.amalg_cut`, `Tree.amalg_at`) through the fibre product `Tree.cut_image`, which also yields the separator (record tc39pgka); edge cuts are not derived (qwz9zeh5). Sealed cuts of presentations (`Form.Pres.Open.Cut.amalg`). Surgeries with a gluing map (`ISurgery.amalg`). Failures and limits: record d73zg246.

Replacement:
> The results above are characterizations; whether a family built from constructors amalgamates is proved family by family. Proved: cuts of tree families at a node (`Cascade.TreeFamily.Tree.amalg_cut`, `Tree.amalg_at`), directly from `Forest.fits_append`. `Tree.cut_image`, the fibre product over side families defined independently of the whole family, is a separate adopted theorem with no users in 1.0.1. Amalg at node cuts and the separator are re-derived from it and its identifications experimentally (wc6w95nz §1, §4, §5). Amalg at edge cuts is not stated; an edge cut is a node cut once the parent value is duplicated (wc6w95nz §6). Sealed cuts of presentations (`Form.Pres.Open.Cut.amalg`); their `Cut.fibre_product` is the fibre-product form of §1 at `C.pre nm`, equivalent to `Cut.amalg` (eatw8ek2 §3). Surgeries with a gluing map (`ISurgery.amalg`). Failures and limits: record d73zg246.

Exposure: nothing has a `depends_on` into rka6yn9p. k7jfzej7 refines it; its text should be checked for the same "through cut_image" sentence (U3).

### C4. Add the relation eatw8ek2 → rka6yn9p, `relates`

Note: "§3: Cut.fibre_product is §1's fibre-product form (B1B91Lex.amalg_iff_image_eq_join) at C.pre nm, so it restates Cut.amalg (listed in §5)."

### C5. Add the relation eatw8ek2 → h2m89gmt, `relates`

The type is `relates`, not `depends_on` or `refines`: eatw8ek2 does not rest on h2m89gmt.

Note: "§3: Cut.fibre_product is item 4 (projection side sets, identifications automatic). A fibre product over side sets independent of the completions is §Open; it would need the two identifications. recomb_completes does not supply them."

### C6. Fix three relation notes on wc6w95nz that point to stale section numbers

Use `research_relate` with the same id, relation and target, plus the new note and the reason. If the service refuses a duplicate relation, remove the relation (`remove=true`, same reason) and add it again with the new note.

- **C6a.** wc6w95nz → eatw8ek2 (`relates`).
  - Old note: "§6: the parallel derivation of Amalg for sealed cuts".
  - New note: "§7: parallel at the level of Amalg (recombination of realized members); Cut.fibre_product is the projection form, not a counterpart of Tree.cut_image".
  - Reason: "section renumbered; §7 is the parallel."
- **C6b.** wc6w95nz → pby9dm6q (`relates`).
  - Old note: "message passing and Tree.separator in their own account; §3 gives the separator's root-value derivation from cut_image".
  - New note: "message passing and Tree.separator in their own account; §5 derives the separator as a cut fact plus message exactness".
  - Reason: "section renumbered; the separator is §5."
- **C6c.** wc6w95nz → cak2y76n (`relates`).
  - Old note: "§5: eqRep_iff_difunctional separates edge cuts from node cuts".
  - New note: "§6: eqRep_iff_difunctional separates edge cuts from node cuts".
  - Reason: "section renumbered; the boundary is §6."

## Directions considered and rejected

- **Split wc6w95nz into a formal finding plus an argued account (architect D7).** Rejected.
  - A difference in kinds of warrant is not by itself a reason to split. The account already states its warrant section by section.
  - Its §3 restatement of h2m89gmt is accurate and is managed by its `depends_on h2m89gmt`.
  - A split would duplicate about 50 Lean citations.
  - The lead agrees. The one real defect the split was meant to cure, §7 blurring two senses of fibre product, is fixed directly by C2.
- **Target kgmk83rg for the projection-case link (D1).** Replaced by rka6yn9p (C4).
  - rka6yn9p §1 cites the exact PreSurgery lemma, `B1B91Lex.amalg_iff_image_eq_join`.
  - kgmk83rg's `irect_iff` is on `Set (X × Y)` and needs `amalg_iff_irect_image` to transfer.
  - rka6yn9p already relates to kgmk83rg.
- **Redirect pby9dm6q's relation to the retired hwz85gr5 (D6).** Rejected.
  - The retired id resolves through its carry into wc6w95nz §1.
  - The edge wc6w95nz → pby9dm6q already exists; C6b fixes its note.
- **Retype wc6w95nz → cak2y76n as `depends_on` (D8).** Rejected. §6 cites the release theorem `Cascade.Assembly.eqRep_iff_difunctional` directly. A `depends_on` on the card would create false exposure.
- **Add vhh3gh9e → h2m89gmt with the note "constrained_carrier_breaks is an identification failing" (D10).** Rejected for now.
  - The architect and the archivist argued opposite readings, and neither opened vhh3gh9e's Lean.
  - The question is exactly what a49zgm4a (a) asks.
  - See U4.
- **Record `CE22.image_eq_join_proj_iff` as a new finding.** Rejected: it duplicates `B1B91Lex.amalg_iff_image_eq_join` (E4).
- **Fix wc6w95nz's frontmatter entries for `B1A02.SeparatorBridge` (D11).** Deferred (U2).

## Must not be done

- Do not merge h2m89gmt into kgmk83rg or into eatw8ek2. That would lose the independence of the three conditions (`Indep.*`, `Diag.separation`, `Empty.separation`) and the distinction between projections and independent sides.
- Do not write that `recomb_completes` supplies h2m89gmt's identifications, or that `Cut.fibre_product` is an instance of `image_eq_join_iff` with independent sides.
- Do not describe `Tree.amalg_cut` as proved through `cut_image`.
- Do not cite `ce22-3a926e` declarations in any card's `lean` list. The workspace is unpublished, and CE-22's rules forbid publishing it.
- Do not raise wc6w95nz's grade, and do not settle a49zgm4a or any other question.

## Unresolved

- **U1. Formal citation for the instance step in C1(b).** `CE22.cut_fibre_product_of_amalg` and `CE22.cut_amalg_of_fibre_product` are checked but unpublished, and this study forbids `workspace_publish`. C1(b) therefore carries the step as an argued sentence that applies the durable lemma E4.
  - If a later commission re-proves these two one-line instances in a published workspace, an archivist can `lean_add` them to eatw8ek2.
  - That archivist can then replace "(argued: a direct application, checked in an unpublished CE-22 workspace)" with the citation, as a wording revision.
- **U2. D11.** wc6w95nz's frontmatter gives `bb9b8843…` (a commit) as the build for its `B1A02.SeparatorBridge` entries, with no path or source.
  - The archivist could not locate the file at that commit (`source_list` on B1A02/, Research/ and RECOVERIES/B1-A02 returned nothing).
  - `research_revise` only appends Lean citations, so even a fix leaves the malformed entries in place. Locate the file first.
- **U3. k7jfzej7.** It refines rka6yn9p and was not read. Check whether it repeats rka6yn9p §5's "through cut_image" sentence before C3. If it does, revise it the same way.
- **U4. vhh3gh9e versus h2m89gmt.** Open vhh3gh9e's Lean, `Research.A007.TwoNode` at lab/a007-twonode @ 84c73757. Decide whether `cut_field_of_glueClosed` is a fibre product over independently defined sides (the architect) and whether `constrained_carrier_breaks` is Amalg failing with the side sets equal to the projections, i.e. `Diag.separation`'s shape (the archivist).
  - Either reading belongs first in a49zgm4a's Known as an argued item, not in a relation note.
- **Not compiled here:** `Research.B002.*` and `Research.A007.TwoNode.*`. They were taken from the cards' receipts and texts.
