# Tree cuts and sealed presentation cuts: one construction, two strengths

Commission CE-22 · release 1.0.1 (build `1.0.1+lean4.36.0-1657eb89fad5eb75`) · workspace `ce22-dd5aed`

Status: **provisional**. The Lean below is checked. The readings are mine. No case-bank draws and no independent review have examined them, so nothing here is a settled conclusion.

## About `ce22/structure.json` (schema `ce22.structure/1`)

- `nodes`: declarations (release, workspace or experimental) and memory cards. Each node has `id`, `kind`, `where` (file and line, or workspace path) and `status`. Status is `release`, `workspace_formal`, or the card's grade.
- `edges`: `{from, to, rel, warrant, note}`.
  - `rel` is one of `instance_of`, `proved_from`, `equivalent_to`, `strictly_stronger_than`, `implies`, `cites`, `describes`, `misdescribes`.
  - `warrant` is one of `release_formal`, `workspace_formal`, `experimental_formal`, `argued`, `by_reading`.
- `common_construction`: the shared schema and its two forms.
- `gaps`: G1–G6, the items missing in Lean or memory. Each has a proposed statement, an owner role and a status.
- `lean_check`: the result of checking `ce22/CommonCut.lean`.

---

## 1. The answer in brief

The two accounts share one construction. Read in the vocabulary of the release's `Cascade.Assembly`, it is:

> **An interface cut of a family with a recombination on matched pairs.** A family `Γ` comes with an inside readout, an outside readout and interface values agreeing on every member (`PreSurgery`). It also has an operator that takes the inside of one member and the outside of another with the same interface value to a member with exactly those parts. That operator gives **amalgamation**. Amalgamation is equivalent to the **fibre-product statement with projected side sets**: `(ins, out) '' Γ = join (ins '' Γ) (out '' Γ) (ι = κ)`.

Each account supplies one recombination operator:
- tree cuts: concatenate the split label lists;
- sealed presentation cuts: `Cut.recomb`.

The two "fibre product" theorems **are not the same strength**, even though their docstrings say the same words:

- `Form.Pres.Open.Cut.fibre_product` is the **projected-sides** form. I proved it is *equivalent* to `Form.Pres.Open.Cut.amalg` (`CE22.pres_fibre_product_iff_amalg`). It adds nothing to amalgamation.
- `Cascade.TreeFamily.Tree.cut_image` is the **independent-sides** form: the side sets are the families of the two side trees, defined without the whole tree. I proved it is amalgamation **plus two identifications** of realized halves with independently feasible halves (`CE22.pairImg_eq_join_iff`, `CE22.tree_identifications`). In general the identifications do not follow from amalgamation (see §3.3).

So the tree account supplies strictly more than the presentation account. The difference is exactly the presentation's missing piece: **side families for a sealed cut defined from the presentation without reference to the whole family**. That is the presentation analogue of `Forest.fits_append`. Lean does not have it, and memory does not ask for it (gap G2).

## 2. The two declarations, read

| | `Tree.cut_image vals F G` | `Open.Cut.fibre_product C nm` |
|---|---|---|
| Module | `Cascade.Assembly.JoinTree` (JoinTree.lean:76) | `Form.OpenGlue` (OpenGlue.lean:569) |
| Family `Γ` | `{s \| ⟨vals, F.append G⟩.Fits s}`: assignments (root value, labels) | `C.fam nm`: completions of `R` obeying naming discipline `nm` |
| Cut (`PreSurgery`) | `Tree.cut T F.len`: root value with the first `F.len` / remaining subtree labels | `C.pre nm`: inside part / outside part (`Part`) |
| Interface `ι = κ` | `Prod.fst`, the root value (type `α`) | `C.face`, the interface leaves with owners (type `Set (ℕ × ℕ)`, unbounded) |
| Side sets in the join | `⟨vals, F⟩.Fits`, `⟨vals, G⟩.Fits` (**independent**) | `C.ins '' C.fam nm`, `C.out '' C.fam nm` (**projections**) |
| Proved from | `Forest.fits_append`, `fits_append_split`, `len_of_fits`, `splitAt_append`; **not** from `amalg_cut` | `Cut.amalg` (hence `recomb_completes`, `ins_recomb`, `out_recomb`) |
| Hypotheses | none | sealed cut (a `Cut` structure); naming discipline `nm` |
| Axioms | propext, Quot.sound | propext, Classical.choice, Quot.sound |
| Users in release | 0 | 0 |

Both statements have the form `(fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ (fun x y => ι x = κ y)`. I checked that each is literally an instance of my abstract statement at `PreSurgery` `Tree.cut …` and `C.pre nm` respectively: the instances elaborate by `exact`, with no unfolding lemmas.

## 3. The common construction, in Lean

The file is `ce22/CommonCut.lean` (namespace `CE22`). Everything below is proved there.

### 3.1 Recombination gives amalgamation

```lean
structure Recomb (S : PreSurgery Γ X Y I) where
  mix     : M → M → M
  mem     : ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → mix m m' ∈ Γ
  ins_rec : … → S.ins (mix m m') = S.ins m
  out_rec : … → S.out (mix m m') = S.out m'
```

- `Recomb.amalg : Recomb S → Amalg S`.
- `amalg_iff_recomb [Nonempty M] : Amalg S ↔ Nonempty (Recomb S)`. This uses choice. Amalgamation *is* the existence of a recombination; the content in a given account is an explicit one.
- `ofISurgery : ISurgery Γ X Y I → Recomb S.pre`. The release's `ISurgery` is the special case where recombination factors through the parts (`mix m m' = glue (ins m) (out m')`) and its readout laws hold for all `x y`, not only on matched members.

Instances:
- `treeRecomb vals F G : Recomb (Tree.cut ⟨vals, F.append G⟩ F.len)`, with `mix s s' = (s.1, (s.2.splitAt n).1 ++ (s'.2.splitAt n).2)`. It depends only on `ins s` and `out s'`.
- `presRecomb C nm : Recomb (C.pre nm)`, with `mix = C.recomb`. This does **not** factor through the parts:
  - `Comp.leaves` and `Comp.E` are `List`s that keep the order of `G₁` and `G₂`, while `Part.leaves` and `Part.E` are `Set`s.
  - Off the leaf list, `recomb`'s owner is `G₂.owner`, which `out G₂` forgets.
  - Sources: Form/Pres.lean:79, Form/OpenGlue.lean:195, 267.
  - This is why the shared construction has to be stated on members (`Recomb`), not on parts (`ISurgery`).

`tree_amalg_via_recomb` and `presRecomb.amalg` re-derive `Tree.amalg_cut` and `Cut.amalg` through this one structure.

### 3.2 Projected sides: the fibre product *is* amalgamation

`pairImg_eq_join_proj_iff S : pairImg S = join (ins '' Γ) (out '' Γ) (ι = κ) ↔ Amalg S`

This is `Cascade.Assembly.irect_iff` read at the image. B002 had it experimentally (`amalg_iff_irect_image`; h2m89gmt item 4).

Consequences:
- `pres_fibre_product_via_recomb`: the release statement of `Cut.fibre_product`, from `presRecomb` alone.
- `pres_fibre_product_iff_amalg`: `Cut.fibre_product`'s statement ↔ `Amalg (C.pre nm)`.
- An `example` checks that the release theorem and the re-derivation state the same proposition.
- `tree_fibre_product_proj`: the tree's statement *in the presentation's form*, proved from `Tree.amalg_cut`. The release does not state it.

### 3.3 Independent sides: amalgamation plus two identifications

`pairImg_eq_join_iff S Γ₁ Γ₂ : pairImg S = join Γ₁ Γ₂ (ι = κ) ↔ Amalg S ∧ ins '' Γ = {x ∈ Γ₁ | ∃ y ∈ Γ₂, ι x = κ y} ∧ out '' Γ = {y ∈ Γ₂ | ∃ x ∈ Γ₁, ι x = κ y}`

- This restates B002's `Research.B002.image_eq_join_iff` (h2m89gmt) on the release build. I proved it afresh here, not imported.
- `proj_of_indep`: the independent-sides form implies the projected-sides form.
- `tree_identifications`: `Tree.cut_image` yields `Amalg` together with both identifications for the tree.

**Why the identifications carry content.** This is experimental Lean cited from memory (h2m89gmt; wc6w95nz §1). I did not re-check it:
- `Research.B002.Empty.separation` and `Indep.ins_independent` / `Indep.out_independent`: amalgamation holds while an identification fails.
- `Research.B002.Example.feasible_not_realized`: in a concrete tree an inside-feasible half is not realized. So the identification is "realized = feasible halves that the other side admits", not "realized = feasible".

With projected sides, both identifications hold trivially. That is why the presentation's theorem collapses to amalgamation.

## 4. What each account supplies to the construction, and what it leaves out

**Tree cuts (`wc6w95nz`, `Tree.cut_image`).**
- Supplies:
  - a recombination that factors through the parts (`ISurgery`-like on the family);
  - side families defined independently of the whole (`⟨vals, F⟩.Fits`, `⟨vals, G⟩.Fits`), with `Forest.fits_append` making the identifications true;
  - a single-valued interface (the node value), so evidence routes are finite and listed.
- Leaves out:
  - open or unsettled interfaces, and set-valued interface values;
  - non-contiguous divisions of a node's kids;
  - edge cuts with non-difunctional compatibility (these become node cuts only after duplicating the parent value; wc6w95nz §6);
  - a pruned tree in T's own orientation (wc6w95nz §8).
- Tree families have no route structure, so nothing corresponds to the presentation's reentry problem.

**Sealed presentation cuts (`eatw8ek2` §3, `Cut.fibre_product`).**
- Supplies:
  - a recombination proved from the constructors of `Completes` under sealing and a naming discipline;
  - an interface that may be open and unsettled (set-valued);
  - field locality for every *inside question* (`field_local`).
- Leaves out:
  - **independent side families**: its fibre product is over projections, so it gives no description of which inside parts occur;
  - unsealed insides, interface referents with parts, literal leaf identity without discipline, and straddling splits (`Straddle.no_recombination`);
  - inside *route* questions, which need (face value, excursion summary) rather than the face value alone (eatw8ek2 §4). Here the interface value of the shared construction is too coarse for a natural class of questions. The tree side has no analogue of this.

**Neither implies the other's theorem.** The families, cut types and interface types differ. What relates them is the schema: both are `Recomb` instances, and the tree theorem is the stronger form of the schema.

## 5. What memory says, and where it should change

- `wc6w95nz` §7: "No Lean relates it to `Tree.cut_image` or `Tree.amalg_cut`. These are parallel derivations of Amalg … neither is known to imply the other."
  - This is still true of the release, and true about implication between the theorems.
  - It is too weak about the relationship. The two now have a stated common form (`CE22.Recomb`, §3), and the fibre-product theorems sit at different strengths of it.
  - Its §8 open item, "whether there is any relation between tree cuts and sealed presentation cuts", has a partial answer here. (G5)
- `eatw8ek2` §3 presents "the family is the fibre product of its parts over face values (`fibre_product`)" as a further result beside `amalg`. It is equivalent to `amalg`. A reader should not count it as additional content. (G4)
  - The card has no relation to `h2m89gmt`, whose item 4 is exactly this case.
- `rka6yn9p` §5 says tree cuts amalgamate "through the fibre product `Tree.cut_image`". In 1.0.1 that is wrong:
  - `Tree.amalg_cut` references `fits_append`, `len_of_fits` and `splitAt_append`, and not `cut_image` (trace_dependencies, probe);
  - `cut_image` has no users (index).
  - `wc6w95nz` §1 states this correctly. (G6)
- `h2m89gmt` is the abstract card both accounts should hang from. It is experimental Lean, not in the release (G1).
- `research_between(wc6w95nz, eatw8ek2)`: one direct `relates` edge and no middles. Nothing typed connects them.

## 6. What is missing, and how to state it

**In Lean**
- **G1 (proved in workspace, not in release).**
  - What: `Recomb`, `Recomb.amalg`, `amalg_iff_recomb`, `pairImg_eq_join_proj_iff`, `pairImg_eq_join_iff`, `proj_of_indep`.
  - Where they belong: `Cascade.Assembly`, beside `irect_iff` and `ISurgery`.
  - Optional refactor: `Tree.cut_image`, `Cut.fibre_product` and both `amalg` theorems could then be stated as instances.
- **G2 (open; the substantive gap).**
  - Define `InsFam C nm, OutFam C nm : Set Part` from `R` and `C` alone. Prove `(ins, out) '' C.fam nm = join InsFam OutFam (face = face)`; equivalently, by `pairImg_eq_join_iff`, the two identifications.
  - Candidate: `InsFam` = parts satisfying the clauses of `Completes` restricted to inside and interface referents, with:
    - presence of settled inside referents;
    - licensing on inside holders;
    - ownership;
    - known connections with an inside endpoint.
  - Obstacles I can see, none tested:
    - (a) known connections anchored at the interface force presence across the cut (`Unsettled.anchored_forces_face`), so "inside-feasible" must be judged with an outside partner in view. That is what the identification's `∃ y` provides, but `InsFam` must not already quantify over the outside.
    - (b) Unsettled interface holders make the set of face values unbounded, so `InsFam` is not finite. That is harmless for a set-level statement.
    - (c) The naming discipline must be built into both side families.
  - Reading the release, I expect G2 to hold for sealed cuts, because sealing forbids every cross-cut licence except at the face. It is conjecture.
- **G3 (open).** A gluing of parts.
  - Statement: `glue : Part → Part → Comp` with `glue (ins G₁) (out G₂) ∈ fam nm`, `ins (glue …) = ins G₁` and `out (glue …) = out G₂` for matched disciplined completions.
  - This would place sealed cuts in the same "factors through parts" class as tree cuts.
  - `Cut.recomb` cannot serve, for the List/Set reasons in §3.1. A glue must enumerate finite part sets, but `Part` does not record finiteness, so either the statement carries finiteness or `Part` changes.

**In memory (for the archivist; I wrote nothing)**
- G4: relate `eatw8ek2` §3 to `h2m89gmt` item 4. `fibre_product` ↔ `amalg`.
- G5: revise `wc6w95nz` §7 and §8 to cite the common form, and to record that `cut_image` is the independent-sides (stronger) form while `fibre_product` is the projected-sides form.
- G6: correct `rka6yn9p` §5's "through the fibre product".
- Possibly a new card for the shared construction ("recombination on matched pairs ⇒ Amalg ⇔ projected fibre product; independent sides add two identifications"), citing `ce22/CommonCut.lean`. That card would need the commission's review before any grade beyond argued.

## 7. Lean written, and its check

`ce22/CommonCut.lean`, sha256 `0c90043ef7376e9487c5de2561b2e73e215bb72a08f2b09dffcbd906c272ca6f`.
- `lean_check` (check `e8bfd8a310484394975b40b2a4713353`): **ok**, no diagnostics, 46 declarations.
- Admission audit axioms: `propext`, `Quot.sound`, `Classical.choice`. There is no `sorryAx`.
- `Classical.choice` enters through `amalg_iff_recomb` (`Classical.epsilon`) and through the release's `Cut.fibre_product` / `recomb` chain, which already uses it.
- Imports: `Cascade.Assembly.JoinTree`, `Form.OpenGlue`.

## 8. For each reader

- **Teacher.**
  - Start from `join` and `PreSurgery`.
  - Say "fibre product" only with its side sets named.
  - Over projections it is just amalgamation (closure under swapping halves with equal interface values). Over independently defined sides it also says which halves occur.
  - Tree cuts are the worked example of the second, sealed presentation cuts of the first.
  - The two docstrings ("…fibre product of its two halves/parts over…") read alike but state different strengths.
- **Formalizer.**
  - G1 is done in the workspace; upstreaming it is mechanical.
  - G2 is the real target; §6 gives the statement shape and the known obstacles.
  - G3 is secondary.
  - Prove G2 through `pairImg_eq_join_iff`: establish the two identifications for the sealed cut, then combine with `Cut.amalg`.
- **Archivist.** G4–G6 (§5) are the precise edits. The current link between the two cards (`relates`, "parallel derivation") is accurate but omits the strength asymmetry and the common form.
- **Investigator applying this.**
  - To get interface locality (`field_of_amalg`) for your own family, **exhibit a `Recomb`**: a way to splice the inside of one member to the outside of another at equal interface value. That is all `field_local` and `Tree.fieldEq_cut` use.
  - To *compute* which inside parts are possible without enumerating whole members, you need independent sides plus the identifications. Trees have them; sealed presentation cuts do not yet (G2).
  - Check that your questions are functions of the inside part. For presentations, route questions are not, and need the excursion summary (eatw8ek2 §4).
  - Check that your compatibility is equality of one interface value. If not, it must be difunctional, or the cut must be converted (wc6w95nz §6).

## 9. Warrant and limits

- **Formal** (workspace, checked against release 1.0.1): every `CE22.*` statement in §3.
- **Formal** (release): the cited release theorems and the dependency facts (trace_dependencies).
- **Experimental, not re-checked by me**: the separations cited from `h2m89gmt` and `wc6w95nz` (`Research.B002.*`).
- **Argued**:
  - that the shared schema is *the* common construction rather than one of several. The release's `MiddleExchange` (`amalg_iff_exchange`) is another common reading of `Amalg`, and both instances satisfy it too;
  - the G2 conjecture;
  - the G3 obstacle analysis, which is by reading.
- I did not dispatch the `cascade-architect` specialist. No other participant has reviewed this account.
