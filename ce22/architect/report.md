# CE-22 architect-14: COMPARE + CRITIQUE, cut fibre products (wc6w95nz, eatw8ek2, h2m89gmt)

Structure, edges and arguments: `ce22/architect/structure.json` in this workspace.

**Verdict.** `Form.Pres.Open.Cut.fibre_product` (release 1.0.1, Form/OpenGlue.lean 569-579) joins the family's **own projections** `C.ins '' C.fam nm`, `C.out '' C.fam nm`. Its proof uses only `Cut.amalg` and `face_compat`. It is therefore the projection case: `irect_iff` (kgmk83rg) = h2m89gmt item 4. It is equivalent to `Cut.amalg` and adds no content of its own (argued from the source; elaboration attempts timed out).

**Not an instance of h2m89gmt's content.** The first step that fails to transfer is the choice of side sets. `Tree.cut_image` joins `Fits⟨vals,F⟩` and `Fits⟨vals,G⟩`, which are defined independently of the whole family. Its backward direction glues side-feasible halves that occur in no member. The presentation side has no such notion, and `recomb_completes` needs `R.Completes` of both wholes.

**Where the two do parallel.** `recomb_completes` parallels `fits_append` as it is used inside `Tree.amalg_cut`: both recombine realized members. It does not parallel the step that makes `cut_image` strong.

**Organization.**
- Generality order: q5h377qr §2 ⊇ h2m89gmt ⊇ projection case. The projection case is stated three times: kgmk83rg (release), rka6yn9p §1 (experimental), h2m89gmt item 4 (experimental).
- rka6yn9p §5 wrongly says `amalg_cut` goes "through `cut_image`" (computed false: `amalg_cut`'s `value_refs` do not include it, and `cut_image` has 0 users).
- Stale pointers: rka6yn9p §5 still cites the retired tc39pgka and qwz9zeh5; pby9dm6q still relates to the retired hwz85gr5; wc6w95nz's note to eatw8ek2 says "§6" for what is now §7.
- wc6w95nz splits naturally into a formal finding (§1, §2, §4, the §5/§6 declarations) and an argued account.

Directions D1-D11 and the formalizer statement are in the JSON.
