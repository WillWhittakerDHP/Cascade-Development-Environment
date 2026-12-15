# Joins at a cut, and a mutual dependency in the memory: an assessment of three proposals

Build: Cascade release 1.0.1, `1.0.1+lean4.36.0-1657eb89fad5eb75`. Lean in this workspace: `ce22/Cut.lean`.
Machine-readable structure: `ce22/structure.json` (schema described in §0).

**Verdicts in brief**

| | Proposal | Verdict | What I would do |
|---|---|---|---|
| P1 | Treat `fits_edge_join`, `cut_image`, `fibre_product` as one theorem schema; merge their memory accounts | **Reject the merge.** All three end in the same `join`, but they make different claims. The edge result is not about interface equality at all. | Keep the accounts separate. Add typed relations that name the abstract theorem they share (h2m89gmt) and say which case of it each one is. |
| P2 | If `Amalg S` holds and the side sets contain the realized halves and have the same interface values, the image is `join Γ₁ Γ₂` | **False.** I give a counterexample and a corrected statement, both checked in Lean. | Use the corrected transfer (`CE22.image_eq_join_iff`, which is the memory's h2m89gmt re-proved on 1.0.1). `cut_image` does not follow from `amalg_cut` alone. It does follow once the two identifications are added, and those come from `fits_append`. |
| P3 | `j247awyz` ⇄ `d2rzre4v` is a circular warrant; delete one `depends_on` edge | **Reject.** Both cards are open, ungraded *obligations*. Neither carries warrant, so there is no circular warrant. The mutual edge records something true: each obligation can only be discharged together with the other. | Keep both edges. Optionally add notes on the edges saying they are co-requisites. Watch for any graded card that rests on either obligation as if it were established. |

---

## 0. How to read `structure.json`

The schema is `ce22.structure/1`, a single JSON object with these keys:

- `build`: the release and build id.
- `declarations`: a list of objects. Each has `name`, `kind`, `module`, `origin` (`release` or `workspace:ce22-a4d6c7`), `axioms`, `statement` (a plain-language paraphrase) and `role` (where it sits in the structure).
- `relations`: a list of `{from, to, type, evidence}`. The `type` is one of:
  - `instance_of`: `from` is the special case of `to`;
  - `rederived_by`: a workspace theorem reproduces the release one through a stated route;
  - `uses`: a compiled reference;
  - `not_instance_of`: shown or argued not to be a case of it;
  - `refutes`;
  - `content_of`: supplies the non-formal content of `to`.

  The `evidence` field is `lean:<decl>`, `trace_dependencies` or `argued`.
- `classification`: one row per P1 result. Each row has the side sets (projections or independently specified), the compatibility (interface equality or an arbitrary relation), whether `Amalg` is needed, the form (image equality or pointwise iff) and the proof content.
- `memory_cards`: the cards consulted, with kind, state and the relation at issue.
- `proposals`: verdict, evidence and recommended action for each proposal.
- `open`: what I could not establish.

---

## 1. Common vocabulary (for the teacher)

`Cascade.Assembly.join Γ₁ Γ₂ K` is `{(x, y) | x ∈ Γ₁ ∧ y ∈ Γ₂ ∧ K x y}`. It joins two side sets along a compatibility `K`. "Fibre product" is the case where `K` is equality of interface values, `ι x = κ y`.

A **cut** of a family `Γ : Set M` is a `PreSurgery`. It has an inside readout `ins : M → X`, an outside readout `out : M → Y`, and interface readouts `ι : X → I` and `κ : Y → I` that agree on every member of Γ.

`Amalg S` says that whenever an inside half of one member and an outside half of another meet at the same interface value, some member of Γ has exactly those two halves.

`irect_iff` is the abstract fact that a set of pairs is the interface-equality join of its own projections exactly when it is closed under recombining matching pairs.

The one piece of mathematics that answers both P1 and P2 is the following (memory card **h2m89gmt**, formal on an experimental commit; re-proved here on the release as `CE22.image_eq_join_iff`). For any cut S and *any* side sets Γ₁ ⊆ X, Γ₂ ⊆ Y:

> (ins, out) '' Γ = join Γ₁ Γ₂ (ι x = κ y)
> ⟺ Amalg S
> ∧ ins '' Γ = {x ∈ Γ₁ | ∃ y ∈ Γ₂, ι x = κ y} (inside identification)
> ∧ out '' Γ = {y ∈ Γ₂ | ∃ x ∈ Γ₁, ι x = κ y} (outside identification).

In words: a family splits as the fibre product of two given side sets exactly when (i) it amalgamates, and (ii) the halves that actually occur are exactly the side-feasible halves that the other side can match. h2m89gmt also shows that none of the three conditions follows from the other two.

When the side sets *are* the projections, (ii) holds automatically, so `Amalg` alone suffices (`CE22.image_eq_join_proj`). This is `irect_iff` in another form.

---

## 2. P1: are the three results one theorem?

### What each one says (checked with `inspect_definition`; proof dependencies with `trace_dependencies`)

**`Form.Pres.Open.Cut.fibre_product`** (`Form/OpenGlue.lean:569`).
- **Statement.** (ins, out) '' fam = join (ins '' fam) (out '' fam) (face x = face y).
- **Side sets.** The *projections* of the family.
- **Compatibility.** Interface equality.
- **Content.** The real content is `Form.Pres.Open.Cut.amalg`: amalgamation derived from the constructors through `recomb`. After that, the proof is the projection case of the abstract characterization. I confirmed this by re-deriving it in one line as `CE22.fibre_product_via := image_eq_join_proj (C.pre nm) (C.amalg nm)`.

**`Cascade.TreeFamily.Tree.cut_image`** (`Cascade/Assembly/JoinTree.lean:76`).
- **Statement.** At the root of a tree `⟨vals, F ++ G⟩`, the image of the family is join (fits of ⟨vals, F⟩) (fits of ⟨vals, G⟩) (x.1 = y.1).
- **Side sets.** *Independently specified* sets: the families of the two smaller trees, defined without reference to the whole family.
- **Compatibility.** Equality of the root value, which is a node shared by both halves.
- **What the proof uses.** Its proof does **not** use `amalg_cut`. It uses `Forest.fits_append`, `fits_append_split`, `len_of_fits` and `Labels.splitAt_append` directly.
- **Content.** The two identifications. The inside identification, for example, says that an F-fit occurs as the inside of a whole fit exactly when some G-fit has the same root value. These are not automatic. An F-fit at a root value where G has no fit is not realized. So the inside projection of the family is in general a *proper* subset of the F-family.

**`Cascade.TreeFamily.Tree.fits_edge_join`** (`JoinTree.lean:111`).
- **Statement.** It is a *pointwise iff*, not an image equality. The tree `⟨vals, cons c t rest⟩` fits `(p, cons a ka ra)` iff `((a, ka), (p, ra)) ∈ join (fits of t) (fits of ⟨vals, rest⟩) (c y.1 x.1 = true)`.
- **Halves.** The two halves share **no** node.
- **Compatibility.** The edge's arbitrary Boolean relation `c`, not an equality of interface values.
- **Amalgamation.** None is involved.
- **Proof.** The proof is `simp only [Tree.Fits, Forest.Fits, join]; tauto`, an unfolding. Its axioms are `propext` only.
- **Can `c` be replaced by an interface equality?** By `eqRep_iff_difunctional`, `c` is an equality of single-valued interface readouts exactly when it is difunctional. It need not be. `CE22.edge_compat_not_eqRep` checks that `≤` on `Bool` is not difunctional, so it is not an interface equality. The module docstring and wc6w95nz §6 say this too.

### Assessment

The only thing the three statements have in common is their right-hand side, a `join`. At that level the "schema" says nothing: every set of pairs Γ equals `join (fst '' Γ) (snd '' Γ) (fun x y => (x, y) ∈ Γ)`. Whatever mathematics each result contains lies in the three features the schema leaves out:

1. **Where the side sets come from.**
   - *Projections* (`fibre_product`): the identifications hold for free and only `Amalg` matters.
   - *Independent families* (`cut_image`, `fits_edge_join`): the identifications are the substance.
2. **Which compatibility.**
   - *Interface equality* (`fibre_product`, `cut_image`): these are fibre products.
   - *An arbitrary relation* (`fits_edge_join`): in general this is not a fibre product over any single-valued interface. It is one over shared witnesses (`setRep_always`).
   - wc6w95nz §6 argues that duplicating the parent value turns an edge cut into a node cut. That changes the family's coordinates, so it is a re-encoding, not an identity. I did not formalize it.
3. **The form of the claim.**
   - `fits_edge_join` is a membership biconditional under a reparametrization of labels. It is not an equality between the image of a cut and a join. There is no `PreSurgery` in its statement.

So `cut_image` and `fibre_product` *are* two instances of one theorem, but that theorem is the full characterization (h2m89gmt / `CE22.image_eq_join_iff`), and they sit at different ends of it:
- `fibre_product` is the projection case, carried by amalgamation.
- `cut_image` is the independent-side-set case, carried by the identifications.

`fits_edge_join` is not an instance of it at all.

**What I would do.** Do not merge the memory accounts.
- wc6w95nz (trees) already presents `cut_image` with the abstract characterization and treats edge cuts separately (§6).
- eatw8ek2 (presentations) presents `fibre_product`.
- Merging them would erase exactly the distinctions listed above.

Instead, the archivist could add relations:
- eatw8ek2 → h2m89gmt, `relates`, with the note "`fibre_product` is the projection case (item 4): `CE22.fibre_product_via`";
- wc6w95nz → h2m89gmt, already present as `depends_on`;
- a note that `fits_edge_join` is a join over a relation, not an instance of h2m89gmt.

Card h2m89gmt itself rests on an experimental commit. `CE22.image_eq_join_iff` is a fresh proof of its main biconditional against release 1.0.1. If someone records a release-checked version, it could cite this file, but only after this workspace is published by whoever is entitled to publish it. I have not published it.

---

## 3. P2: transferring the fibre product to independently specified halves

### The proposal as stated is false

I formalized P2 literally as `CE22.P2Statement`:
- Assume `Amalg S`, `ins '' Γ ⊆ Γ₁`, `out '' Γ ⊆ Γ₂` and `ι '' Γ₁ = κ '' Γ₂`.
- Conclude `(ins, out) '' Γ = join Γ₁ Γ₂ (ι = κ)`.

`CE22.p2_false : ¬ P2Statement` refutes it.

**Counterexample.**
- Take Γ = {false} ⊆ Bool, with ins = id : Bool → Bool, out = const () : Bool → Unit, and a trivial interface (I = Unit).
- With a single member the cut amalgamates.
- Take Γ₁ = Bool and Γ₂ = Unit. Both contain the realized halves, and both have interface values {()}.
- The join contains (true, ()), but no member of Γ has inside half `true`.

The failure is general. Containment lets a side set hold *unrealized* halves. Any such half that the other side matches at a shared interface value enters the join without being in the image. "Same interface values" cannot exclude it, because it constrains only which values occur, not which halves occur at a value. h2m89gmt §2 (`Empty.separation`) gives a second, degenerate counterexample on the empty family.

### The corrected transfer

The correct hypotheses are `Amalg S` plus the two identifications (`CE22.image_eq_join_iff`, both directions). The identifications cannot be weakened to containment. The forward direction shows they are *necessary* whenever the conclusion holds, and h2m89gmt item 1 shows neither follows from `Amalg` and the other identification.

### Does it give `cut_image` "directly from `amalg_cut`"?

No, not from `amalg_cut` alone. With the corrected transfer, `cut_image` follows from `amalg_cut` **and** the two tree identifications:
- `CE22.tree_ins_ident` and `CE22.tree_out_ident` prove the identifications from `Forest.fits_append`, `fits_append_split`, `len_of_fits` and `Labels.splitAt_append`, the same lemmas that `cut_image` uses;
- `CE22.cut_image_via := (image_eq_join_iff _ _ _).2 ⟨Tree.amalg_cut .., tree_ins_ident .., tree_out_ident ..⟩` assembles them, and an `example` checks that the result is literally the release's statement (`x.1 = y.1`).

This route is longer than the release's proof, not shorter. The identifications do all the work, and `amalg_cut` turns out to follow from them as well: given both identifications, a matching inside half and outside half are each realized, and the tree glues their labels with `fits_append`. Wc6w95nz states the same conclusion: for trees, the content of the fibre product is `fits_append`.

**For the investigator using this.** If you have a family built from parts and want "family = join of the part families", amalgamation is not enough. You must also show that every part-feasible half with a partner on the other side is realized. On trees, `fits_append` gives you this. For presentations, `Form.Pres.Open.Cut.amalg` gives you the projection form only. Identifying `ins '' fam` with an independently defined set of parts is a separate obligation. I did not find that obligation discharged in the release.

---

## 4. P3: the mutual `depends_on` between `j247awyz` and `d2rzre4v`

**The facts** (from `research_get` and `research_grounds`):

- **j247awyz**, "Whole-level meaning under each organization…".
  - Kind **obligation**, state open, **no grade**, version N (unchecked).
  - `depends_on`: bq5dg7c9, tpgx49y2, d2rzre4v.
- **d2rzre4v**, "Reach between a whole and its parts".
  - Kind **obligation**, state open, **no grade**, version 1.0.0 (checked against 1.0.1).
  - `depends_on`: j247awyz, tpgx49y2.
- `research_grounds` reports both as continuous and not exposed.

**Assessment.** Under `research_schema`, a grade records the kind of warrant, and obligations are not graded kinds. Neither card asserts anything that could be warranted. Each states something still to be done. Between two obligations, `depends_on` means "this cannot be discharged without that", and the two dependencies are real in both directions:

- **d2rzre4v needs j247awyz.** "When does a whole claim reach some part, every part, a designated part…" cannot be decided until the whole-level word has a supplied interpretation and its rival readings are fixed. That supply is j247awyz's obligation.
- **j247awyz needs d2rzre4v.** j247awyz's discriminator asks for cases where "some participant active" and "every specified participant active" come apart. Those are exactly the whole-to-part reach inferences that d2rzre4v owes.

So the cycle says the two obligations are co-requisites: they have to be discharged together, or by one piece of work that settles both. Deleting either edge would record something false, namely that one could be discharged first, independently of the other. The schema also requires a reason to remove a relation, and "circular warrant" is not a valid one here.

A cycle *would* be a defect if it ran through graded claims (finding, hypothesis, note, objection), because warrant would then flow in a loop. Several cards depend on one of these obligations:
- on j247awyz: rng9y58n, z68empv6, k7b2axyg;
- on d2rzre4v: j7cw4tr3 (retired into we52kffb §7).

Their warrant cannot come from an open obligation in any case. If one of them is graded, its `depends_on` should be read as "presupposes something still owed". That is worth checking card by card. I did not inspect their kinds and grades in full.

**What I would do.**
- Keep both edges.
- If the archivist wants it visible, add a note on each edge such as "co-requisite: discharged jointly with …" (adding a note is permitted; removing an edge needs a reason).
- When either obligation is settled, the settling record should address both, or should say explicitly which part of the other it presupposes.

---

## 5. Lean written (for the formalizer)

`ce22/Cut.lean` imports `Cascade.Assembly.JoinTree` and `Form.OpenGlue`.

**`lean_check` result:** ok. Fresh elaboration on foundation `1.0.1+lean4.36.0-1657eb89fad5eb75`, no errors, no warnings, no `sorryAx`. The module axiom audit lists `propext`, `Quot.sound` and `Classical.choice` over 15 declarations. `Classical.choice` is in the module's union; the release's own `fibre_product` already depends on it. I did not audit axioms per declaration.

| Declaration | Statement |
|---|---|
| `CE22.image_eq_join_iff` | image = join Γ₁ Γ₂ (ι=κ) ⟺ Amalg ∧ inside identification ∧ outside identification. A 1.0.1 re-proof of h2m89gmt's main theorem. |
| `CE22.image_eq_join_proj` | Amalg ⟹ image = join of the projections. |
| `CE22.fibre_product_via` | `Form.Pres.Open.Cut.fibre_product` re-derived from the line above and `Cut.amalg`. |
| `CE22.P2Statement`, `CE22.ceS`, `CE22.ceS_amalg`, `CE22.p2_false` | P2 stated literally, and refuted. |
| `CE22.tree_ins_ident`, `CE22.tree_out_ident` | The identifications at a root cut, from `fits_append`. |
| `CE22.cut_image_via` (+ `example`) | `Tree.cut_image` from `amalg_cut` + the identifications. |
| `CE22.edge_compat_not_eqRep` | `≤` on Bool is not an equality of single interface values. |

**Not yet formalized; suggested targets:**
1. The independence witnesses of h2m89gmt on the release.
2. The edge→node re-encoding of wc6w95nz §6, as a bijection of families that carries `fits_edge_join` to a `cut_image`-type statement when `c` is difunctional.
3. For presentations: whether `ins '' C.fam nm` equals an independently defined family of inside parts. That would give a `cut_image`-type statement for sealed cuts.

## 6. What I could not establish

- I did not settle whether any graded card rests on j247awyz or d2rzre4v as if it were established; I did not open the kinds and grades of rng9y58n, z68empv6, k7b2axyg or j7cw4tr3 in full.
- The edge→node reduction (wc6w95nz §6) remains argued, not checked.
- I did not prove a sealed-cut analogue of the tree identifications, so I cannot say whether `fibre_product` extends to independently specified sides for presentations.
- No case-bank draws and no independent review: every conclusion here is provisional under the guidance's firm rule. The Lean results are formal at the stated build; the readings of P1 and P3 are argued.
