# CE-22 — Three proposals about cuts, joins and a memory cycle

Build: active release 1.0.1 (`1.0.1+lean4.36.0-1657eb89fad5eb75`). Workspace `ce22-830322`.
Files: `ce22/account.md` (this), `ce22/structure.json`, `ce22/CutJoin.lean`.

**Status of everything below.** The Lean in `ce22/CutJoin.lean` passed a fresh `lean_check`: 22 declarations, no `sorryAx`, no warnings, axioms `propext`, `Classical.choice`, `Quot.sound`. Where I say **(checked)**, that file proves it. Release facts were read from the compiled build with `inspect_definition` and `trace_dependencies`. Memory facts were read with `research_get`, `research_grounds` and `research_history`. Readings and recommendations are **argued**. No case-bank draws and no independent review have examined any of this, so none of it is a conclusion in the CLAUDE.md sense. Everything here is provisional.

## 0. Schema of `structure.json`

The file has one JSON object, `ce22.structure/1`, with these keys:
- `declarations[]`: entries `{name, kind, source: release|workspace, statement, axioms?, proved_from?, used_by?, proof?}`. Statements are paraphrased in Lean notation.
- `relations[]`: entries `{from, to, type, evidence}`. The types are `instance_of`, `equivalent_route`, `implies`, `does_not_imply_alone`, `reshapes_to_node_cut_at_n=1`, `not_instance_in_general` and `share_only_generic_step`. Evidence names a checked workspace theorem, a release theorem or an experimental declaration, labelled as such.
- `axes`: the four-axis comparison table of §1.
- `proposals.P1|P2|P3`: the verdict, its key evidence and, for P3, the two cards' kinds, states, versions and depends_on neighbourhoods.
- `memory_cards_consulted`: the memory cards I read.

## Summary

| | Verdict | What I would do |
|---|---|---|
| P1 (merge three "family = join of its sides" results) | **Reject.** They share only a pattern, and that pattern is empty on its own (`join_trivial`). The three differ in form, in how the sides are given, in the compatibility relation and in the cut. Their content comes from three different places. | Keep the accounts separate. Add one comparison note and typed relations. Add the generic lemma (§3) to `Cascade.Assembly`. |
| P2 (transfer to independently specified halves) | **False as stated** (`P2_fails`, `P2_fails'`, checked). The example claim also fails: `amalg_cut` cannot give `cut_image`, and P2's hypothesis is false at tree cuts anyway (`tree_iface_differ`). | Replace it with the exact form `image_eq_join_iff_matched`, or the Amalg-free `image_eq_join_of_pairs`. Both are checked. `cut_image` follows from the second (`cut_image'`). |
| P3 (break a "circular warrant" by deleting an edge) | **The diagnosis is wrong.** Both cards are open, ungraded obligations, so no warrant circulates. The cycle is real, though: it means neither obligation can be discharged first. | Don't delete an edge arbitrarily. Keep `d2rzre4v → j247awyz`. Retype `j247awyz → d2rzre4v` to `relates`, with a reason, or better, split `j247awyz`. |

## 1. P1 — are `fits_edge_join`, `cut_image` and `fibre_product` one theorem?

### What each one says (release 1.0.1)

`Cascade.Assembly.join Γ₁ Γ₂ K = {p | p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ ∧ K p.1 p.2}`.

- **`Form.Pres.Open.Cut.fibre_product`** (`Form/OpenGlue.lean:569`)
  - Statement: `(ins, out) '' C.fam nm = join (ins '' fam) (out '' fam) (face x = face y)`.
  - The **sides are the projections of the family itself**, and the compatibility is equality of an interface map.
  - Proof: `face_compat` in one direction. In the other, `C.amalg nm`, which is proved by recombination (`recomb_completes`, `ins_recomb`, `out_recomb`).
- **`Cascade.TreeFamily.Tree.cut_image`** (`Assembly/JoinTree.lean:76`)
  - Statement: `(ins, out) '' Fits⟨vals, F.append G⟩ = join (Fits⟨vals, F⟩) (Fits⟨vals, G⟩) (x.1 = y.1)`.
  - The **sides are families defined independently of the whole**: the two side trees with the same root list. The compatibility is root-value equality, and the cut is a root node cut.
  - Proof: `Forest.fits_append` and `fits_append_split`. It does not use `amalg_cut`.
- **`Cascade.TreeFamily.Tree.fits_edge_join`** (`Assembly/JoinTree.lean:111`)
  - Statement: `⟨vals, cons c t.vals t.kids rest⟩.Fits (p, cons a ka ra) ↔ ((a, ka), (p, ra)) ∈ join (t.Fits) (⟨vals, rest⟩.Fits) (c y.1 x.1)`.
  - It is **pointwise**, at an **edge** (root to first child), and the compatibility is an **arbitrary Boolean relation** `c parent child`.
  - Proof: `simp [Tree.Fits, Forest.Fits, join]; tauto`. It is pure unfolding.
- None of the three has a user in the adopted library (`trace_dependencies used_by`: 0 each).

### Four axes on which they differ

| | form | sides | compatibility | where the content comes from |
|---|---|---|---|---|
| `fibre_product` | image | projections of Γ | `face x = face y` | Amalg, from recombination of sealed cuts |
| `cut_image` | image | independent side families | `x.1 = y.1` | pair realization, from `fits_append` |
| `fits_edge_join` | pointwise | independent (subtree, rest) | relation `c` | definitional unfolding of `Fits` |

### Why "one theorem schema" is the wrong unit

1. **The bare schema is empty.** `CE22.join_trivial` (checked) proves `Γ = join (fst '' Γ) (snd '' Γ) (fun x y => (x, y) ∈ Γ)` for every set of pairs. So "a family is the join of its two sides across a cut" is a theorem about every family. All the mathematics is in the restrictions:
   - (a) K is equality of interface maps, which is rectangularity (`irect_iff`);
   - (b) the sides are given independently of Γ (the identifications of h2m89gmt);
   - (c) which construction supplies (a) and (b).
   A schema that abstracts these away abstracts away the content.
2. **`fibre_product` is the generic projection case**, a one-liner from Amalg:
   - `CE22.fibre_product_of_amalg`: for any `PreSurgery S`, `Amalg S → img S = join (ins '' Γ) (out '' Γ) (ι = κ)`. Its converse is `amalg_of_fibre_product`. Both are checked.
   - `CE22.fibre_product_via_general` (checked) gives the release's exact statement as `fibre_product_of_amalg (C.pre nm) (C.amalg nm)`.
   - `fibre_product_of_amalg'` (checked) shows that this is `irect_iff` applied to the image.
   - So the only nongeneric content of `fibre_product` is `Cut.amalg`. The release proves the generic step again inline instead of stating it once in `Cascade.Assembly`.
3. **`cut_image` is strictly stronger than the projection case.** Its sides are independent families, so it carries two extra identifications: Amalg plus "realized halves = side-feasible halves that have a partner" (h2m89gmt, `Research.B002.image_eq_join_iff`, experimental). Those identifications do not follow from Amalg (§2).
   - `CE22.Tree.cut_image'` (checked) re-derives `cut_image` from `image_eq_join_of_pairs` (§2) and `fits_append`, with no Amalg at all.
   - So the tree result and the presentation result share only the generic step. Their real content is unrelated: `fits_append` on one side, sealed recombination on the other. wc6w95nz §7 records the same thing ("parallel derivations").
4. **`fits_edge_join` is not a fibre product over an interface value in general.**
   - `CE22.edge_rel_not_eq_iface` (checked): for `c p a = !p || a` on Bool, there are no `ι, κ` with `c p a ↔ κ p = ι a`. The release's `eqRep_iff_difunctional` gives the general criterion, and the experimental `Research.B002.Critic.edge_not_eq_interface` is the same witness.
   - It does reduce to a node cut if the parent value is moved inside. `CE22.Tree.edge_as_node_cut` (checked) shows that the membership is `((p, [a, ka]), (p, ra)) ∈ join (⟨vals, [c, t]⟩.Fits) (⟨vals, rest⟩.Fits) (x.1 = y.1)`, which is the root cut at `n = 1`.
   - After that reshaping, `c` lives inside a side family, so the edge statement becomes a pointwise instance of the *cut_image pattern* on a different family with different sides. It does not become the same theorem.

### Recommendation (P1)

- **Archivist:** do not merge. The accounts that present them are:
  - wc6w95nz §1 (cut_image) and §6 (fits_edge_join);
  - eatw8ek2 §3 (fibre_product);
  - the abstract cards kgmk83rg (irect_iff) and h2m89gmt (image_eq_join_iff).

  Merging would lose the distinctions in the axes table. Instead:
  - (i) add a comparison `note` with the axes table and `join_trivial`, related to all of them;
  - (ii) relate eatw8ek2 §3 to kgmk83rg/h2m89gmt with the note "fibre_product is the projection case (h2m89gmt item 4): Amalg + irect_iff; its only specific content is Cut.amalg";
  - (iii) wc6w95nz §7's "no Lean relates them" can be sharpened to "they share only the generic Amalg → projected fibre product step (`CE22.fibre_product_of_amalg`); their sources of Amalg/realization are unrelated".
- **Formalizer:** add `fibre_product_of_amalg` (or state it as `Amalg S ↔ IRect ι κ (img S)`) to `Cascade.Assembly`, and restate `Cut.fibre_product` as one line from it.
- **Teacher:** the one sentence to teach is "a family is *always* the join of its sides over *some* compatibility; the theorems are about when that compatibility can be equality of one interface value, and when the sides can be given without looking at the whole."

## 2. P2 — transferring the fibre product to independently specified halves

### Formalized and refuted

`CE22.P2` states the proposal: if `Amalg S`, `ins '' Γ ⊆ Γ₁`, `out '' Γ ⊆ Γ₂` and `ι '' Γ₁ = κ '' Γ₂`, then `img S = join Γ₁ Γ₂ (ι x = κ y)`.

`CE22.P2_fails` (checked) refutes it on a nonempty family:
- the family is one point, both halves are `false`, and the interface has one point, so Amalg is trivial;
- take `Γ₁ = univ` and `Γ₂ = {false}`;
- then `(true, false)` is in the join but not in the image.

The other reading of "same interface values" (each side set has the interface values of the realized halves) fails on the same witness (`P2_fails'`, checked). The empty family is a second counterexample (h2m89gmt, `Research.B002.Empty.separation`).

The defect: containment only bounds the side sets from below. A side set may hold halves that are never realized, and interface values cannot see them.

### The correct transfer (checked)

- `CE22.image_eq_join_iff_matched`: under `Amalg S` and containment, `img S = join Γ₁ Γ₂ (ι = κ)` **iff** every interface-matched pair `x ∈ Γ₁, y ∈ Γ₂` consists of realized halves (`x ∈ ins '' Γ ∧ y ∈ out '' Γ`). This is the containment form of h2m89gmt's two identifications.
- `CE22.image_eq_join_of_pairs`: if every matched pair is realized *by a single member* of Γ, the join follows from containment alone, **without Amalg**. Conversely, `amalg_of_image_eq_join` shows that the join forces Amalg.

### The example: `cut_image` "directly from `amalg_cut`"

This does not work, for two separate reasons:
- (a) `amalg_cut`'s statement mentions only the whole tree's cut. It says nothing about the families `⟨vals, F⟩.Fits` and `⟨vals, G⟩.Fits`, so the realization condition cannot come from it. The abstract counterexample shows that Amalg plus containment is not enough.
- (b) P2's "same interface values" hypothesis is false for tree cuts in general. `CE22.Tree.tree_iface_differ` (checked): with root values `[false, true]`, an empty inside forest has root values {false, true}, and an outside child forcing `true` has root values {true}. `cut_image` still holds there, so the hypothesis is neither necessary nor sufficient.

What does give `cut_image` is pair realization from `fits_append` (`CE22.Tree.cut_image'`). Given that, `amalg_cut` is a corollary (`amalg_of_image_eq_join`), not a premise. The experimental `Research.B002.cut_image_of_amalg_cut` uses `amalg_cut` together with both identifications, and the identifications are where `fits_append` enters.

### For an investigator applying this

To glue independently specified halves Γ₁, Γ₂ along an interface, you must supply **pair realization**: for every `x ∈ Γ₁, y ∈ Γ₂` with `ι x = κ y`, a whole `m ∈ Γ` with `ins m = x` and `out m = y`. Then add containment. Amalg is then free. Checking Amalg on the whole family and comparing interface values is not a substitute.

## 3. P3 — the `depends_on` cycle between `j247awyz` and `d2rzre4v`

**Facts.**
- `j247awyz` ("Whole-level meaning under each organization…") is an `obligation`, open, with no grade. Its version is N, unchecked.
  - It depends_on bq5dg7c9, tpgx49y2 and d2rzre4v.
  - It is depended on by d2rzre4v, k7b2axyg, rng9y58n and z68empv6, all of them obligations.
- `d2rzre4v` ("Reach between a whole and its parts") is an `obligation`, open, with no grade. Its version is 1.0.0, checked against 1.0.1.
  - It depends_on j247awyz and tpgx49y2.
  - It is depended on by j247awyz and j7cw4tr3 (an obligation, retired into we52kffb).
- **No finding depends_on either card.** The formal findings near them (tm2sdcb6, xcsc63rp and others) only `support` them.
- `research_grounds` reports `exposed: null` for both.
- Neither card has been settled or reviewed.
- The edges come from the Book III register's "Depends on" prerequisite lists (PA-A02, PA-B05), migrated as `depends_on`.

**Assessment.**
- "Their warrant is circular" is wrong: an open, ungraded obligation has no warrant to circulate, and nothing graded rests on the loop.
- The cycle is still not harmless. FORMAT §5 reads `depends_on` as "this record needs the target to hold". Between obligations that means "cannot be discharged before the target", and a 2-cycle says that neither can be settled first on its stated grounds. That is a defect in planning and settlement, not in warrant.
- Deleting one edge at random would erase a real prerequisite. It would also be a substantive change: depends_on is part of the revision digest (FORMAT §5; "Revision"), so the reason has to be the mathematics.

**Which edge is real.**
- `d2rzre4v` asks when a whole-level claim reaches "some part, every part, a designated part or a boundary quantity". Those are exactly `j247awyz`'s rival readings, so reach presupposes interpreted readings. Keep **`d2rzre4v depends_on j247awyz`**.
- `j247awyz` needs `d2rzre4v` only for its pairwise comparison of readings: "for each pair, agreement on a class or two disagreeing cases". That comparison is itself a whole/part reach question.

**What I would do.**
- The archivist proposes and the lead decides.
- Preferred option: split `j247awyz` into (a) the supply format for whole-level words and (b) the pairwise comparison of readings. Then (a) has no dependence on d2rzre4v, and (b) is related to d2rzre4v by `refines`/`relates`.
- Minimal option: retype `j247awyz → d2rzre4v` from `depends_on` to `relates`, with the note "comparison of readings is a reach question, taken up in d2rzre4v". The reason line would be: "mutual prerequisite inherited from register rows PA-A02/PA-B05; reach presupposes interpreted readings, not conversely".
- Also flag that `j247awyz` is still version N, unchecked.

I made no writes to the memory, as the study rules require.

## 4. What I could not establish

- I did not prove an edge-join theorem for an arbitrary edge (wc6w95nz §8). `edge_as_node_cut` covers only the root's first-child edge, pointwise.
- I did not prove that the containment form `image_eq_join_iff_matched` and h2m89gmt's equality form are equivalent under containment. I believe they are by unfolding (argued).
- I did not compile the B002 experimental declarations I cite. I relied on the memory's receipts for them.
- P3's split option is a proposal about content. I did not check every dependent (k7b2axyg, rng9y58n, z68empv6) for which part of j247awyz it needs.
- I did not dispatch the `cascade-architect` specialist. All findings here are my own, with no independent review.
