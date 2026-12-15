# One construction at two strengths: `Tree.cut_image` and `Cut.fibre_product`

CE-22 · architecture (COMPARE + TRACE + CRITIQUE + APPLY), depth full · workspace `ce22-7bc3e0` · 2026-12-15

## Answer in brief

- **They share a common construction.** Both theorems state that the image of a family under the two readouts of a `Cascade.Assembly.PreSurgery` equals a `Cascade.Assembly.join` of two side sets, taken over equality of interface values. I name this construction **`FibreProduct S Γ₁ Γ₂`** and define it in `ce22/Shared.lean`. Both release theorems elaborate as instances of it. This is **proved**.
- **They are not the same statement.** They use the construction at different strengths.
  - **`Cascade.TreeFamily.Tree.cut_image`** takes its side sets from outside the whole family: they are the families of the two side trees, defined on their own. A fibre product over such side sets is exactly amalgamation plus two *identifications*. Each identification says that the realized halves are exactly the halves that are feasible on their own side and that the other side admits.
  - **`Form.Pres.Open.Cut.fibre_product`** takes as side sets the *projections of the image itself*. In that case both identifications hold automatically, so the statement says exactly `Amalg (C.pre nm)`. It is therefore equivalent to the adjacent release theorem `Form.Pres.Open.Cut.amalg`. Both directions are **proved** in the workspace.
- **The like-for-like comparison** is the following, and the two theorems in each pair carry the same content:
  - sealed `fibre_product` ↔ the tree's *projection* form (`CE22.tree_cut_fibre_proj`, from `Tree.amalg_cut`);
  - `Cut.amalg` ↔ `Tree.amalg_cut`. These two prove amalgamation by the same kind of argument: each builds an explicit recombinant (**argued**).
- **What has no sealed counterpart.** The tree's extra strength (`cut_image` beyond `amalg_cut`) comes from `Forest.fits_append`, the independence of subtree blocks given the root value. The sealed setting has no side families defined independently of the whole family, so it has nothing that could carry that strength.

## 0. Format of `ce22/structure.json`

The file has these top-level keys:
- `provenance`: build, hashes, index time, memory head, and the `lean_check` result.
- `declarations`: name, kind, module, lines, axioms where read, and role.
- `edges.extracted`: entries `{id, from, to, kind, call}`, where `kind` ∈ statement/proof/body. `call` is the instrument output that contains the edge. Edges into workspace Lean cite the source file and check id, because no reference index covers a workspace.
- `edges.extracted_absences`: computed facts that a declaration has no users, with the call that showed it.
- `edges.interpreted`: entries `{id, from, to, relation, qualifier?, evidence, argument, rests_on}`. `argument` points to a section and paragraph of this file. `rests_on` lists extracted ids, Lean in `ce22/Shared.lean`, or cards.
- `cards`: the two cards, their existing relation, and the abstract cards nearby.
- `missing`: what is absent from Lean or from memory, with the consumer each item is for.

Never merge the extracted and interpreted lists. The extracted list is instrument fact; the interpreted list is my judgment.

## 1. Provenance

- Release 1.0.1. Build `1.0.1+lean4.36.0-1657eb89fad5eb75`.
- Source archive sha256 `aef6620e…bf2`. Native manifest sha256 `385de380…8e6`.
- Reference index `CASCADE-REF-INDEX-1`, generated 2026-12-07T20:33:22Z. It was served for every `trace_dependencies` call.
- Research memory head `3c0705edd3520986a7e7eb814bee5449e628dbbd`.
- Workspace `ce22-7bc3e0` (branch `lab/ce22-7bc3e0`), created from main `1c73a650…`. It is not published, as the study requires. **A citation of the workspace Lean therefore stays non-durable until someone authorized publishes it.**

## 2. Declarations

| Name | Kind | Module : lines | Role |
|---|---|---|---|
| `Cascade.TreeFamily.Tree.cut_image` | theorem | Cascade.Assembly.JoinTree : 76–91 | root cut of a tree: image = join of the side trees' **own** families over the root value. No hypotheses. Axioms propext, Quot.sound. |
| `Form.Pres.Open.Cut.fibre_product` | theorem | Form.OpenGlue : 569–579 | sealed cut: image = join of the **projections of the image** over the face value. Axioms add Classical.choice. |
| `Cascade.Assembly.join` | def | Cascade.Assembly : 118–120 | `{p | p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ ∧ K p.1 p.2}` |
| `Cascade.Assembly.PreSurgery` | structure | Cascade.Assembly : 155–161 | `ins`, `out`, `ι`, `κ`, `compat` |
| `Cascade.Assembly.Amalg` | def | Cascade.Assembly : 169–172 | realized halves with matching interface values occur together |
| `Cascade.Assembly.irect_iff` | theorem | Cascade.Assembly : 126–136 | a set of pairs is the join of its projections ⟺ `IRect` |
| `Cascade.Assembly.amalg_iff_exchange` | theorem | Cascade.Assembly : 207–224 | Amalg = middle exchange of the interface value |
| `Cascade.TreeFamily.Tree.cut` | def | Cascade.Assembly.JoinTree : 52–57 | PreSurgery with ι = κ = `Prod.fst` (the root value) |
| `Cascade.TreeFamily.Tree.amalg_cut` | theorem | JoinTree : 59–74 | Amalg at a root cut, via the recombinant `(a, l₁.append l₂')` |
| `Form.Pres.Open.Cut.pre` | def | Form.OpenGlue : 546–552 | PreSurgery on `C.fam nm` with ι = κ = `C.face` |
| `Form.Pres.Open.Cut.amalg` | theorem | Form.OpenGlue : 554–560 | Amalg at a sealed cut, via the recombinant `C.recomb G₁ G₂` |
| `Form.Pres.Open.Cut.fam` / `face` | def | Form.OpenGlue : 263–264 / 226–228 | the disciplined completions; the interface value = face leaves with their owners |
| `CE22.FibreProduct` and the 8 results below it | def / theorems | workspace `ce22/Shared.lean` | the common construction and its two instances (§3) |

## 3. Lean written (workspace `ce22-7bc3e0`, `ce22/Shared.lean`)

`lean_check` passed (check `cf382edde7674503aed0d298e3fa5f02`, file sha256 `9d31d6b4…1d8f`):
- 11 declarations, no errors, no `sorryAx`;
- module axioms propext, Quot.sound, Classical.choice (the last enters through `Form.*`);
- 4 warnings, all for the deprecated name `Set.mem_setOf_eq` (now `Set.mem_ofPred_eq`). These are cosmetic.

The file contains:
- `FibreProduct S Γ₁ Γ₂ := (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)`.
- `fibreProduct_iff`: `FibreProduct S Γ₁ Γ₂ ↔ Amalg S ∧ S.ins '' Γ = {x | x ∈ Γ₁ ∧ ∃ y ∈ Γ₂, S.ι x = S.κ y} ∧ S.out '' Γ = {y | y ∈ Γ₂ ∧ ∃ x ∈ Γ₁, S.ι x = S.κ y}`. This re-proves on release definitions the content of the experimental `Research.B002.image_eq_join_iff` (card h2m89gmt). I wrote it independently and did not read that source.
- `fibreProduct_proj_iff`: `FibreProduct S (S.ins '' Γ) (S.out '' Γ) ↔ Amalg S`.
- `FibreProduct.proj`: a fibre product over any side sets gives the projection form.
- `proj_not_sufficient`: the converse fails. The witness is the empty family on `Unit` with side sets `univ`.
- `sealed_fibre_iff_amalg`: the *statement* of `Cut.fibre_product` is equivalent to `Amalg (C.pre nm)`. It is proved by `fibreProduct_proj_iff (C.pre nm)` through definitional unfolding of `pre`. Two `example`s re-derive `Cut.fibre_product` from `Cut.amalg`, and `Cut.amalg` from `Cut.fibre_product`.
- `tree_cut_fibre`: the proof term is literally `Tree.cut_image vals F G`, at type `FibreProduct (Tree.cut ..) {x | ⟨vals,F⟩.Fits x} {y | ⟨vals,G⟩.Fits y}`. An `example` derives `Tree.amalg_cut` from it.
- `tree_cut_fibre_proj`: the tree's projection form, obtained from `Tree.amalg_cut`. This is the tree counterpart of the sealed `fibre_product`.
- `tree_ins_ident`: the inside identification at a root cut, obtained from `cut_image`.

## 4. Reproduce

- `inspect_definition` on each declaration in §2. The `type_refs` and `value_refs` give edges X1–X17.
- `trace_dependencies(used_by, transitive=true)` on:
  - `Tree.cut_image`: 0 users;
  - `Cut.fibre_product`: 0 users;
  - `Cut.amalg`: 5 users (`fibre_product`, `field_local`, `Unsaturated.amalg_but_no_saturation`, `isolated_product`, `Isolated.isolated_instance`);
  - `Tree.amalg_cut`: 2 users (`amalg_at`, `fieldEq_cut`).
- `trace_dependencies(Cascade.Assembly.join, used_by)`: 12 users, including both target theorems.
- `search_theorems("Form.Pres.Open.Cut.", match=name, limit=120)`: the namespace contains no side-family definition (§6 F2).
- `research_get` on `wc6w95nz`, `eatw8ek2`, `h2m89gmt`, `kgmk83rg`. `research_between(wc6w95nz, eatw8ek2, max_len=2)` at head 3c0705ed returns 1 direct `relates` arc and no typed path.
- `lean_check(ce22-7bc3e0, [ce22/Shared.lean])`.

## 5. Interpretation

**¶1. The common construction (proved).** Both statements are `FibreProduct S Γ₁ Γ₂` for a PreSurgery S. In both, the join is over equality of a single interface function applied on both sides (ι = κ).

| | Tree root cut | Sealed cut |
|---|---|---|
| S | `Tree.cut ⟨vals, F.append G⟩ F.len` | `C.pre nm` |
| family Γ | `Fits` of the whole tree | `C.fam nm`, the disciplined completions |
| ι = κ | `Prod.fst`, the root value in α | `C.face`, the face leaves with owners, in `Set (ℕ×ℕ)` |
| Γ₁, Γ₂ | `⟨vals,F⟩.Fits`, `⟨vals,G⟩.Fits`: **defined without the whole** | `C.ins '' C.fam nm`, `C.out '' C.fam nm`: **defined from the whole** |

Because ι = κ, both joins are over a difunctional relation. In the sense of wc6w95nz §6, both cuts are therefore "one-variable cuts": the face value plays the role that the root value plays for trees. This last reading is argued.

**¶2. Sealed `fibre_product` is amalgamation restated (proved).** With projections as side sets, both identifications are trivially true, so `FibreProduct` ⟺ `Amalg` (`fibreProduct_proj_iff`). Hence the statement of `Cut.fibre_product` ⟺ `Amalg (C.pre nm)` ⟺ the statement of `Cut.amalg`.

Its release proof matches this (extracted, X7 and X8): it unfolds the join and calls `C.amalg` and `C.face_compat`. It is the release's `irect_iff` pattern specialized to `C.pre nm`, written out inline. The general lemma that would make it a one-liner is missing from the release (§6 F1).

The tree has the same projection form (`tree_cut_fibre_proj`), obtained from `Tree.amalg_cut`. So the like-for-like pairs are:
- `Cut.fibre_product` ~ `CE22.tree_cut_fibre_proj`;
- `Cut.amalg` ~ `Tree.amalg_cut`.

**¶3. `cut_image` is strictly stronger (proved abstractly; tree witness cited).** By `fibreProduct_iff`, `cut_image` = `Amalg` + the inside identification + the outside identification, all relative to side families defined independently of the whole family.
- The projection form does not imply it in general (`proj_not_sufficient`, proved).
- For trees the identifications are not "realized = feasible". The B002 example `Research.B002.Example.feasible_not_realized` has an inside-feasible half that is not realized. That example is experimental; I did not recompile it, so it is **supplied** by wc6w95nz §1.
- What supplies the identifications for trees is `Forest.fits_append`/`fits_append_split`: given the root value, the subtree blocks are independent. These appear in `cut_image`'s proof (X3, X4). That they are what supplies the identifications is **argued**, from `tree_ins_ident`'s derivation and the shape of `fits_append`.
- The second strength is what makes a tree cut computational. One can compute the joint family from the two sides separately. The sealed theorem does not license that: its side sets already presuppose the joint family.

**¶4. Where the work coincides: amalgamation by an explicit recombinant (argued).** Both release amalgamation proofs have the same shape. Given members m, m' whose interface values agree, each builds a member r(m, m') with `ins r = ins m` and `out r = out m'`. This is the witness form of the middle exchange in `amalg_iff_exchange`.
- Tree (`amalg_cut`, X14): `(a, l₁.append l₂')`. It is admissible by `fits_append`, and its halves are read off by `Labels.splitAt_append`.
- Sealed (`Cut.amalg`, X13): `C.recomb G₁ G₂`. It is admissible by `recomb_completes`, using sealing and the naming discipline (as eatw8ek2 §3 states; I did not re-read the sealing fields of `Cut`), and its halves are read off by `ins_recomb`/`out_recomb`.

**The first inference that does not transfer** comes after amalgamation. On the tree side, `fits_append` also gives the converse direction used by `cut_image`: *any* independently feasible inside half x and outside half y with x.1 = y.1 concatenate to a member (`(fits_append …).2 ⟨l₁, l₂, rfl, h₁, h₂⟩`). The sealed side has no "independently feasible Part" to which it could apply `recomb_completes`. That lemma takes two *completions* `G₁, G₂ ∈ C.fam nm` (`hG₁ hG₂ h₁ h₂`, read from the proof of `Cut.amalg`). So the obligation that fails to transfer is exact: **a side predicate on `Part` that does not mention completions of R, together with a lemma that any inside Part and outside Part satisfying it with equal faces recombine into a completion.**

**¶5. Packaging, not mathematics (argued).** The release proves `Cut.fibre_product` and `Cut.amalg` as two theorems, and eatw8ek2 §3 lists them as two consequences. Mathematically they are one fact. Nothing in the release uses `Cut.fibre_product` (0 users), so the duplicate exposes no dependents.

**¶6. Necessity.** I claim no necessity. Whether sealed cuts *could* satisfy a `cut_image`-strength statement is open (§6 F2). One reason to expect difficulty, which is **argued only**: admissibility (`R.Completes`) includes the global consistency checks that eatw8ek2 §2 shows to be non-local (`ask_glue_checks`). An independent side predicate would have to make those checks local at the face. Otherwise a pair of side-feasible parts could fail to complete. This is a conjecture, not a separation.

## 6. Findings

**COMPARE**
- Shared construction: `FibreProduct` (proved).
- Relation between the two theorems: they are instances of one definition, at different side sets.
  - Sealed `fibre_product` = the projection instance ⟺ `Cut.amalg` (proved).
  - `cut_image` = the independent instance, strictly stronger in general (proved). For trees, the extra content is the two identifications supplied by `fits_append` (argued).
- First failing inference: the completeness direction (independent side-feasible halves recombine), §5 ¶4.

**CRITIQUE**
- C1. *Duplicated content.* `Cut.fibre_product` duplicates `Cut.amalg`. Suggested organization: state it as `(fibreProduct_proj_iff (C.pre nm)).2 (C.amalg nm)`, or keep it but give it a docstring saying it is amalgamation in fibre-product form. Consequence: nothing breaks (0 users). The distinction to keep is that this is *not* the tree's fibre product.
- C2. *Missing intermediate result.* The general `fibreProduct_iff`/`fibreProduct_proj_iff` is absent from the release. Its tree content exists only as experimental B002 Lean, and in this workspace. With it, `cut_image`, `Cut.fibre_product` and `irect_iff` become visibly instances of one theorem. Dependents exposed: none (both targets have 0 users).
- C3. *No reversal recommended.* `cut_image` does not use `amalg_cut`, and both rest on `fits_append`. Deriving `amalg_cut` from `cut_image` (the `example` in §3) is valid, but it gains nothing in grounds. This is the "independence of names, not of grounds" point of wc6w95nz §1.

**APPLY** (for an investigator who wants to glue two independently computed pieces)
- To *compute* a joint family from sides computed separately, you need `cut_image`-strength. That is available for tree root cuts with no hypotheses: the caller discharges nothing. For non-root nodes it exists only as experimental Lean (`Research.B002.Reroot.node_cut_image`, cited in wc6w95nz §2).
- For sealed presentation cuts you have only amalgamation. Use `Cut.amalg` → `field_local`, which gives inside answers local at the face under any inside and outside evidence.
  - Obligations: a `Form.Pres.Open.Cut R`, whose sealing is carried by the structure and discharged when the cut is built; and restriction to a naming discipline `nm`, which the caller chooses.
  - Inside *routes* need more: the (face value, excursion summary) pair of eatw8ek2 §4.
  - `fibre_product` adds nothing over `amalg` for an application.
- Smallest entry points, *found by reading the used_by and value_refs above* (I did not prove them minimal): `Cascade.Assembly` for the abstract construction; `Cascade.Assembly.JoinTree` for trees; `Form.OpenGlue` for sealed cuts. Import closures were not measured.

## 7. Coverage

- Experimental Lean (B002, B1A02) is in no reference index. I did not open it; statements are taken from the cards and are marked supplied.
- Workspace Lean is not indexed either. Its edges (X18–X20) are taken from source.
- I did not inspect the `Form.Pres.Open.Cut` structure's own fields, `recomb`, or `Disc`. The description of sealing and naming discipline comes from eatw8ek2 §3 (supplied).
- Module import closures, computational work and timings were not measured.

## 8. Directions

**Formalizer.**
- **F1.** Promote to `Cascade.Assembly`:
  ```lean
  def FibreProduct {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) : Prop :=
    (fun m => (S.ins m, S.out m)) '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)
  theorem fibreProduct_iff … -- as in ce22/Shared.lean
  theorem fibreProduct_proj_iff (S) : FibreProduct S (S.ins '' Γ) (S.out '' Γ) ↔ Amalg S
  ```
  Then restate `Tree.cut_image` as `FibreProduct (Tree.cut ⟨vals, F.append G⟩ F.len) {x | ⟨vals,F⟩.Fits x} {y | ⟨vals,G⟩.Fits y}`, and prove `Cut.fibre_product` as `(fibreProduct_proj_iff (C.pre nm)).2 (C.amalg nm)`.
  - Evidence that this works: it is done and checked in `ce22/Shared.lean`.
  - Done means: these elaborate in the release, and both targets are definitionally instances.
- **F2 (open; may be false).** Define side predicates `C.InsFeasible nm : Part → Prop` and `C.OutFeasible nm : Part → Prop` that do not quantify over completions of R. For example: the part's leaves, owners and edges satisfy the inside or outside half of R's declarations, and the discipline `nm`. Then prove `FibreProduct (C.pre nm) {x | C.InsFeasible nm x} {y | C.OutFeasible nm y}`.
  - Done means: proved, or refuted by a concrete sealed cut where a pair of side-feasible parts with equal faces has no completion. A refutation would be equally valuable, because it would show sealed cuts support amalgamation but not computation from sides.
- **F3 (small).** `Cut.fibre_product`'s docstring currently reads "The family is the fibre product of its parts". It should say that this is over the realized parts, i.e. amalgamation.

**Archivist** (each direction is carried by the argument; nothing here obliges anyone):
1. *Relate* eatw8ek2 §3 (`Cut.fibre_product`) to h2m89gmt item 4 and kgmk83rg: it is the projection case and equivalent to `Cut.amalg`. Warrant: `CE22.sealed_fibre_iff_amalg`. A carry-over "as stated" needs that workspace published, which I am not permitted to do.
   - Distinction that must survive: eatw8ek2's "fibre product" is not wc6w95nz's. **Do not merge** the two cards or call the theorems the same result.
2. *Answer in part* wc6w95nz §8 "whether there is any relation between tree cuts and sealed presentation cuts", and qualify §7's "no Lean relates it":
   - both are instances of `FibreProduct`;
   - the sealed instance is at projection strength;
   - `amalg_cut`/`Cut.amalg` share an argument shape (the explicit recombinant).
   What remains open is F2.
3. *Fix* the stale section pointer in the wc6w95nz → eatw8ek2 `relates` note. It says "§6: the parallel derivation…", but the sealed parallel is §7 since the B060 revision.
4. A typed relation is better than `relates` here (research_between finds no typed path). Use `instance-of` for each card's theorem to a card holding `FibreProduct`, once one exists.

**Lexicographer.** The term "fibre product" licenses two different inferences in the release docstrings:
- `Tree.cut_image`: "the family … is the fibre product of its two halves";
- `Cut.fibre_product`: "the family is the fibre product of its parts".
The inference at stake: can one compute the family from side data defined separately? The tree statement licenses it; the sealed one does not.

**Critic** (claims to attack):
- (a) For every `C : Form.Pres.Open.Cut R` and every `nm`, the statement of `Form.Pres.Open.Cut.fibre_product` is equivalent to `Cascade.Assembly.Amalg (C.pre nm)`.
- (b) `Tree.cut_image` is not implied by `Tree.amalg_cut` together with the definitions alone, i.e. without `Forest.fits_append`-type facts. (Conjecture, argued.)

**Investigator.** See §6 APPLY. In one line: tree cuts let you glue separately computed sides, with no obligations. Sealed cuts give only amalgamation and field locality at the face, valid once you have a sealed `Cut` and fix a naming discipline. Inside routes also need the excursion summary.

**Teacher.**
- Begin with `Cascade.Assembly.join` and `PreSurgery`.
- Draw one picture: a family Γ with two readouts and an interface value. Mark the image of (ins, out) and the join of the two side sets.
- Then make the single point of the lesson. The picture says different things depending on *where Γ₁, Γ₂ come from*:
  - from outside (the tree's side subtrees), it is a theorem one can compute with;
  - from the image's own shadows (sealed cuts), it is amalgamation in disguise.
- Example: a root with two subtrees. Contrast "every pair of compatible side assignments occurs", which needs `fits_append`, with "every pair of *occurring* halves with the same root value occurs together", which is Amalg.
- Extracted edges to draw solid: X1, X6 (both statements reference `join`); X7 (the sealed proof calls `Cut.amalg`); X3 (the tree proof calls `fits_append`).
- Interpreted edges to draw dashed: I1–I3, and I5 (shared recombinant argument).
- Where the picture misleads: the shared word and the identical printed shape (`image = join … over equal interface`) make the two theorems look equally strong. They are not.
