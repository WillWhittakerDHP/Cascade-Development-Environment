# CE-22: tree cuts and sealed presentation cuts, and the fibre product they share

Release 1.0.1 (build `1.0.1+lean4.36.0-1657eb89fad5eb75`). The objects studied are:

- the release theorems `Cascade.TreeFamily.Tree.cut_image` (module `Cascade.Assembly.JoinTree`) and `Form.Pres.Open.Cut.fibre_product` (module `Form.OpenGlue`);
- the memory cards `wc6w95nz` (*The fibre product at a cut of a tree family…*, finding/argued) and `eatw8ek2` (*Gluing presentations along an interface…*, finding/formal).

Status of what follows:

- Statements labelled **formal** are checked in Lean: in the release, or in `ce22/Common.lean` (fresh `lean_check`, see §6).
- Statements labelled **argued** are reasoning in prose.
- No case-bank draws and no independent review were made. Under the project's rule, every conclusion here is provisional.

## 0. Schema of `ce22/structure.json`

The file is one JSON object with these keys:

- `meta`: release, build, workspace and Lean file, with its check result.
- `construction`: the common construction, with its definition and its Lean name in `ce22/Common.lean`.
- `nodes`: a list of `{id, kind, name, where, statement, warrant}`.
  - `kind` is one of `release_decl`, `workspace_decl`, `experimental_decl` or `memory_card`.
  - `where` is a module, a file, or `research memory`.
  - `warrant` is one of `formal-release`, `formal-workspace`, `formal-experimental`, `argued` or `card`.
- `edges`: a list of `{from, to, relation, warrant, note}`. `relation` is one of:
  - `instance_of`: a declaration is a case of the construction;
  - `proved_from`: a compiled proof dependency;
  - `implies`: proved in this workspace;
  - `equivalent`;
  - `cites`: a card cites a declaration;
  - `card_relation`: a relation recorded in memory;
  - `same_statement`: identical statement, checked by elaboration.
- `supplies`: for each of the two instances, what it supplies to the construction:
  - interface type, ι/κ, side sets, hypotheses, proof source;
  - what it leaves out.
- `missing`: one item per missing result.
  - `audience` is `formalizer` or `archivist`.
  - Lean items carry a proposed `lean_statement`.
- `open`: questions not settled here.

## 1. Short answer

**They share a common construction.** Both theorems are instances of one statement form:

> **Fibre product at a cut.** Take a `Cascade.Assembly.PreSurgery S` on a family Γ (inside readout `ins`, outside readout `out`, interface readouts `ι`, `κ`) and side sets Γ₁, Γ₂. Then
> `(ins, out) '' Γ = Cascade.Assembly.join Γ₁ Γ₂ (fun x y => ι x = κ y)`.

In words: the realized pairs (inside half, outside half) are exactly the pairs of side-admissible halves that agree on the interface value. I named this `CE22.FibreProduct S Γ₁ Γ₂` and checked that each release theorem is an instance:

- `CE22.tree_fibreProduct := Tree.cut_image`;
- `CE22.form_fibreProduct := Cut.fibre_product`.

Both elaborate against the release with no change to the statements.

**The two are not equal in strength.** The difference lies entirely in the side sets.

- **Tree cut.** Γ₁ and Γ₂ are the families of the two side trees `⟨vals, F⟩` and `⟨vals, G⟩`. These are **defined without reference to the whole family**.
- **Sealed presentation cut.** Γ₁ and Γ₂ are `C.ins '' C.fam nm` and `C.out '' C.fam nm`, the **projections of the family itself**.

For projection side sets, the fibre product is *equivalent to amalgamation*. I proved this as `CE22.fibreProduct_proj_iff`, in the abstract. It is the release's `Cascade.Assembly.irect_iff` read through `Amalg`.

So `Cut.fibre_product` carries **exactly** the content of `Cut.amalg`, no more. In both directions:

- `CE22.form_fibreProduct_of_amalg` derives it from `Cut.amalg` alone;
- `CE22.form_amalg_of_fibreProduct` gives the converse.

The release itself proves `fibre_product` from `C.amalg` and `C.face_compat`.

`Tree.cut_image` is strictly stronger in form:

- it implies amalgamation (`CE22.tree_amalg`, the exact statement of the release's `Tree.amalg_cut`);
- it implies the inside identification of realized halves (`CE22.tree_ins_ident`);
- it implies the projection form (`CE22.tree_fibreProduct_proj`).

The converse fails in general. Amalgamation does not give the identifications; see card `h2m89gmt`, which is formal at an experimental commit.

**The relationship is therefore one of strength, not of parallel discovery.**

- The sealed-cut theorem is the *projection (weakest) form* of the fibre product.
- The tree theorem is the *independent-side-set form*.
- The tree result implies the presentation-shaped statement for trees.
- No presentation analogue of the tree's stronger statement exists, in the release or in memory.

## 2. The common construction, precisely

These release objects are all in `Cascade.Assembly`:

- `PreSurgery Γ X Y I`: readouts `ins : M → X` and `out : M → Y`, interface maps `ι : X → I` and `κ : Y → I`, and `compat : ∀ m ∈ Γ, ι (ins m) = κ (out m)`.
- `join Γ₁ Γ₂ K = {p | p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ ∧ K p.1 p.2}`.
- `Amalg S`: any two members whose interface values match have a member with the first one's inside half and the second one's outside half.
- `irect_iff`: `IRect ι κ Γ ↔ Γ = join (fst '' Γ) (snd '' Γ) (ι = κ)`.

The workspace adds the following, all formal in `ce22/Common.lean`:

| name | statement |
|---|---|
| `CE22.FibreProduct S Γ₁ Γ₂` | `img S = join Γ₁ Γ₂ (ι x = κ y)` |
| `amalg_of_fibreProduct` | `FibreProduct S Γ₁ Γ₂ → Amalg S`, for **any** side sets |
| `ins_image_of_fibreProduct` | `FibreProduct S Γ₁ Γ₂ → ins '' Γ = {x ∈ Γ₁ ∣ ∃ y ∈ Γ₂, ι x = κ y}` |
| `fibreProduct_proj_iff` | `FibreProduct S (ins '' Γ) (out '' Γ) ↔ Amalg S` |
| `fibreProduct_proj_of` | any fibre product implies the projection-form fibre product |

The full abstract characterization is the experimental `Research.B002.image_eq_join_iff` (card `h2m89gmt`). It says that a fibre product over side sets Γ₁, Γ₂ holds iff `Amalg` holds and both identifications hold, and that the three conditions are independent. It is **not in the release**. My file reproves only the three directions needed here (amalgamation, inside identification, projection form). The outside identification follows by the mirror argument; I did not state it.

## 3. What each supplies, and what each leaves out

| | Tree root cut (`Tree.cut_image`) | Sealed presentation cut (`Cut.fibre_product`) |
|---|---|---|
| family Γ | `{s ∣ ⟨vals, F.append G⟩.Fits s}`: label assignments of a tree | `C.fam nm = {G ∣ R.Completes G ∧ C.Disc nm G}`: completions under a naming discipline |
| PreSurgery | `Tree.cut T F.len`: split the child-label list at `F.len` | `C.pre nm`: `ins := C.ins`, `out := C.out` (parts of a completion) |
| interface I, ι = κ | `α`, `Prod.fst`: the **root value** | `Set (ℕ × ℕ)`, `C.face`: **interface leaves with their owners** |
| side sets Γ₁, Γ₂ | `⟨vals, F⟩.Fits`, `⟨vals, G⟩.Fits`: **independent** of Γ | `C.ins '' fam`, `C.out '' fam`: **projections** of Γ |
| hypotheses | none | the cut is sealed (no licensed inside–outside or inside–exterior connection); faces at the bottom; naming discipline `nm` |
| what the proof rests on | `Forest.fits_append`: given the root value, the two child blocks are independent | `Cut.amalg`, which rests on `recomb_completes`, recombination from the admissibility constructors |
| strength | Amalg + both identifications (§2) | exactly Amalg (`fibreProduct_proj_iff`) |
| release users | none (`trace_dependencies` used_by: empty) | none (used_by: empty) |

Notes on the table:

- **Interfaces.** Both joins are over *equality* of an interface value, hence difunctional. In the vocabulary of `wc6w95nz` §6, both are therefore "one-variable cuts". For trees the variable is one node value. For presentations it is a *set-valued* face. (argued)
- **Where the sealed cut's real content sits.** It is in `recomb_completes`, the gluing theorem: recombining the inside of one completion with the outside of another, when their face values are equal, is again a completion. `fibre_product` repackages that content and adds nothing to it. (formal: `fibreProduct_proj_iff` together with the release proof of `fibre_product`)

**What the tree side leaves out** (from `wc6w95nz`, checked against the release):

- **Non-root nodes.** These are covered only experimentally: `Research.B002.Reroot.node_cut_image`, with the outside half in rerooted coordinates.
- **Arbitrary edges.** Only the root's first-child edge is covered, pointwise, by `Tree.fits_edge_join`.
- **Non-contiguous divisions of children.**
- **Two-node cuts** (question `ef2dv683`).
- `cut_image` has **no users** in the release. `Tree.amalg_cut` is proved directly from `fits_append`, not from `cut_image`.

**What the presentation side leaves out** (from `eatw8ek2` and the release):

- **Independently defined side families.** The release has no set of "inside-admissible parts" or "outside-admissible parts" given without passing through completions of R. So it has neither identification, and no route from local admissibility of a part to the existence of a completion.
- **Questions that are not inside questions.** Inside routes can leave through the face and come back. For them the face value is not a sufficient interface; the pair (face value, excursion summary) is (`Cut.field_inside_route`, `Reentry.inside_route_not_inside_question`). The fibre product over `face` therefore controls only questions read through `ins`. This is a limit on *what the interface carries*, not on the fibre product itself. (argued, following eatw8ek2 §4)
- **Unsealed cuts, straddling splits, and literal leaf identity without a naming discipline.** All are outside the class. `Straddle.no_recombination` and `Straddle.not_a_cut` show that splits are not instances.

## 4. What is missing, in Lean and in memory

### For the formalizer

1. **The construction in the release (or a library module).** Add `FibreProduct`, `amalg_of_fibreProduct`, `ins_image_of_fibreProduct` and its `out` mirror, `fibreProduct_proj_iff`, and the full `image_eq_join_iff` with its independence witnesses. All of these are proved: the first four in `ce22/Common.lean`, the last experimentally in B002. Then restate `Tree.cut_image` and `Cut.fibre_product` as `FibreProduct …`. This involves no new mathematics.

2. **The presentation analogue of the tree's stronger statement.** This is the real gap. Define side families from R and C alone, for example:
   - `C.InsAdm nm : Set Part`: parts admissible on the inside, closed under the presentation's inside constraints;
   - `C.OutAdm nm : Set Part`: the same for the outside.

   Then prove
   `FibreProduct (C.pre nm) (C.InsAdm nm) (C.OutAdm nm)`.
   Given `Cut.amalg`, this is equivalent to the two identifications, by `image_eq_join_iff`:
   - every inside-admissible part whose face value is also some outside-admissible part's face value is the inside part of a disciplined completion;
   - the mirror statement for outside parts.

   Whether such side families exist with a *local* definition is open. The obstruction to watch is the set of global checks in `eatw8ek2` §2 (consistency, realizability, resolution), which may not decompose at the face. If they do not, the honest result is a separation: a witness that no definition of side families from local data makes the identifications true.

3. **Tree-side items**, already specified in `wc6w95nz` §8:
   - a T-oriented pruned tree, for non-root cuts;
   - an edge-join theorem for an arbitrary edge;
   - a Lean statement of the join-tree reading in §6.

### For the archivist

These recommendations are not executed: the study forbids writes.

- `eatw8ek2` §3 says "The family is the fibre product of its parts over face values". It should add that this is the projection form, equivalent to `Cut.amalg` and not stronger. Without that, readers may rank it beside `Tree.cut_image`.
- `wc6w95nz` §7 says "No Lean relates it to `Tree.cut_image` …; neither is known to imply the other". This should be sharpened:
  - Both theorems are now related, as instances of one construction (`ce22/Common.lean`).
  - `cut_image` implies the presentation-shaped (projection-form) statement for trees.
  - The tree and presentation *families* are still unrelated: no embedding of tree families into presentations, or the reverse, is known.
- The current relation `wc6w95nz → eatw8ek2` ("parallel derivation of Amalg") should route through `h2m89gmt`, which is exactly the abstract fact separating the two strengths.
- A card for the construction itself is missing. The nearest cards are `kgmk83rg` (projection form, `irect_iff`) and `h2m89gmt` (arbitrary side sets, experimental). Neither names the two instances.

## 5. For the four readers

- **Teacher.** Picture a family of situations, each with an inside part and an outside part that meet at an interface value. "Fibre product" means you can rebuild the family by pairing up independent inside and outside options that agree at the interface. The trap is *which options*:
  - The options might be "inside parts that actually occur". Then the statement just says that occurring halves recombine (amalgamation).
  - The options might be "inside parts allowed by the inside's own rules". Then the statement also says that every locally allowed part that some outside can match actually occurs.

  Trees get the second version from the independence of subtrees given the parent's value. Presentations so far have only the first.
- **Formalizer.** Start from `ce22/Common.lean` and item 2 in §4. `image_eq_join_iff` reduces the target to the two identifications.
- **Archivist.** See §4.
- **Investigator applying this.** To get *local generation* (enumerate each side separately, then join), you need the tree-type statement: side sets defined independently, plus the identifications. Amalgamation alone, which is what sealed cuts give, licenses *field locality* (`Cut.field_local`) but does not let you build the side sets without first enumerating whole completions. If your domain is a sealed presentation, you have to establish the identifications yourself, or work only with realized parts.

## 6. Lean written

File: `ce22/Common.lean`, workspace `ce22-495ff7`. It imports `Cascade.Assembly.JoinTree` and `Form.OpenGlue`.

`lean_check` result: **ok**.

- Fresh elaboration against the foundation build `1.0.1+lean4.36.0-1657eb89fad5eb75`.
- 14 declarations, no `sorryAx`.
- Axioms: `propext`, `Quot.sound`, `Classical.choice`. `Classical.choice` is reported at module level and enters through the Form side: `Cut.pre`, `Cut.fam` and `Cut.fibre_product` themselves use it.
- check_id: `9553fe77521346b7b48ed760108c4d86`.

Declarations: `img`, `FibreProduct`, `mem_img`, `amalg_of_fibreProduct`, `ins_image_of_fibreProduct`, `fibreProduct_proj_iff`, `fibreProduct_proj_of`, `tree_fibreProduct`, `tree_amalg`, `tree_fibreProduct_proj`, `tree_ins_ident`, `form_fibreProduct`, `form_fibreProduct_of_amalg`, `form_amalg_of_fibreProduct`.

That `tree_fibreProduct` and `form_fibreProduct` are proved by the release terms themselves is a check that the two release statements are *definitionally* instances of `FibreProduct`.

## 7. Not established

- Whether sealed presentation cuts admit locally defined side families for which the identifications hold (§4 item 2). This is neither proved nor refuted.
- Any embedding between tree families and presentation families that would make one instance a special case of the other, beyond sharing the abstract construction.
- That `fibreProduct_proj_iff` adds anything beyond `irect_iff` combined with the B002 lemma `amalg_iff_irect_image`. It does not: it is a release-checked re-derivation, not new mathematics.
- No case-bank draws or independent review. Every conclusion is provisional.
