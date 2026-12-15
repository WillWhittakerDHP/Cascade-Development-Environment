# Three proposals about cuts, joins and two memory cards: an architectural assessment

Release 1.0.1 (build `1.0.1+lean4.36.0-1657eb89fad5eb75`). Depth: full. Modes: TRACE, COMPARE, CRITIQUE, and APPLY for the investigator.

## Verdicts in brief

| | Proposal | Verdict | Evidence |
|---|---|---|---|
| P1 | `fits_edge_join`, `cut_image`, `fibre_product` are one theorem; merge their accounts | **Reject the merge. Relate them instead.** The three share a target form ("a family is a join of two sides"), not a theorem and not an argument. Two of them are instances of one schema (G2 below), but the work in each is different, and the third is a node cut only after a translation. | proved (Lean below) + argued |
| P2 | `Amalg` + side families containing the realized halves + same interface values ⟹ family = `join Γ₁ Γ₂` | **False.** Counterexample proved. The correct transfer needs a gluing condition on the *side* families, which `Amalg` does not give. The proposed application (`cut_image` from `amalg_cut`) fails twice: tree halves need not have the same interface values, and the true derivation runs the other way. | proved |
| P3 | `j247awyz` ⇄ `d2rzre4v` is circular warrant; remove one edge | **The premise is wrong.** Both cards are ungraded open *obligations*. A mutual `depends_on` between open obligations records that two pieces of open work presuppose each other, and it carries no warrant. Don't delete an edge for this reason. If one edge is changed for a different, stated reason, it should be `j247awyz → d2rzre4v`, retyped rather than deleted. | computed (memory reads) + argued |

## Schema of `structure.json`

One JSON object:
- `provenance`: build, archive and manifest hashes, reference-index time, memory head, file hashes, date.
- `declarations`: each with `name`, `kind`, `module`, `lines`, `role`. Workspace declarations also carry `evidence`.
- `cards`: the memory cards involved, with kind, grade and role.
- `edges.extracted`: `{id, from, to, kind, call}`.
  - `kind` is `statement`, `proof` or `body` for Lean edges, and `card-relation <verb>` or `grounds` for memory edges.
  - `call` is the tool call whose output contains the edge.
  - E18 is an extracted *absence*: the reference is not there.
- `edges.interpreted`: `{id, from, to, relation, evidence, argument, rests_on}`.
  - `relation` is drawn from the method's list.
  - `argument` names the paragraph below.
  - `rests_on` lists extracted ids, workspace declarations or cards.
- `verdicts`: one line per proposal.

The two edge lists are never merged. Draw them differently.

## 1. Provenance

- Build `1.0.1+lean4.36.0-1657eb89fad5eb75`. Source archive `aef6620e…68bf2`. Native manifest `385de380…188e6`.
- Reference index CASCADE-REF-INDEX-1, generated 2026-12-07T20:33:22Z.
- Memory head `3c0705edd3520986a7e7eb814bee5449e628dbbd`.
- Files read:
  - `LEAN/Cascade/Assembly.lean` (sha256 `5a4c3d06…`);
  - `LEAN/Cascade/Assembly/JoinTree.lean` (`aab78740…`);
  - `LEAN/Form/OpenGlue.lean` lines 380–600 (`e280e492…`).
- Workspace `ce22-e57a32`, created 2026-12-15 from main `1c73a650…`. Unpublished.

## 2. Declarations

Release declarations. Lines are from `inspect_definition` unless marked "~", which means read from source.

| Declaration | Where | Role |
|---|---|---|
| `Cascade.Assembly.join` | Assembly.lean ~116 | `{p | p.1 ∈ Γ₁ ∧ p.2 ∈ Γ₂ ∧ K p.1 p.2}` |
| `Cascade.Assembly.IRect`, `irect_iff` | ~120; 126–136 | A set of pairs equals the join of its own projections over `ι x = κ y` iff it recombines at matching values. |
| `Cascade.Assembly.PreSurgery`, `Amalg` | ~158; ~173 | A family Γ with readouts `ins`, `out` and interface values `ι`, `κ`. `Amalg`: two *realized* halves with matching values occur together. |
| `Cascade.Assembly.eqRep_iff_difunctional` | ~70 | A compatibility is equality of single interface values iff it is difunctional. |
| `Cascade.TreeFamily.Tree.cut` | JoinTree ~53 | The root cut: `ins s = (s.1, first n labels)`, `out s = (s.1, rest)`, `ι = κ = Prod.fst`. |
| `Tree.amalg_cut` | JoinTree 59–74 | `Amalg (Tree.cut ⟨vals, F.append G⟩ F.len)`. |
| `Tree.cut_image` | JoinTree 76–91 | The image of the family under `(ins, out)` equals `join {⟨vals,F⟩.Fits} {⟨vals,G⟩.Fits} (x.1 = y.1)`. |
| `Tree.fits_edge_join` | JoinTree 111–120 | `⟨vals, cons c t.vals t.kids rest⟩.Fits (p, cons a ka ra) ↔ ((a,ka),(p,ra)) ∈ join {t.Fits} {⟨vals,rest⟩.Fits} (c y.1 x.1)`. |
| `Form.Pres.Open.Cut.pre`, `.amalg` | OpenGlue ~546; 554–560 | A sealed cut as a PreSurgery with interface `face`. `Amalg` proved by recombination (`C.recomb`). |
| `Form.Pres.Open.Cut.fibre_product` | OpenGlue 569–579 | The image of `C.fam nm` equals `join (C.ins '' fam) (C.out '' fam) (face x = face y)`. |

Workspace declarations (all **proved**; see §8):

| Declaration | Statement in words |
|---|---|
| `CE22.image_eq_join_iff_amalg` (G1) | For any PreSurgery: image = join of the *projected* halves over `ι = κ` ⟺ `Amalg S`. |
| `CE22.image_eq_join_iff` (G2) | For any PreSurgery and *any* side sets Γ₁, Γ₂: image = `join Γ₁ Γ₂ (ι = κ)` ⟺ (`ins''Γ ⊆ Γ₁` ∧ `out''Γ ⊆ Γ₂`) ∧ every `x ∈ Γ₁`, `y ∈ Γ₂` with `ι x = κ y` is realized together by some `m ∈ Γ` (**Glue**). |
| `CE22.amalg_of_image_eq_join` (G3) | Any join description over `ι = κ`, with any side sets, forces `Amalg`. |
| `CE22.Counter.proposal_false` | P2's hypotheses hold and its conclusion fails. |
| `CE22.amalg_cut_of_cut_image` | `Tree.amalg_cut` from `Tree.cut_image` in one line (via G3). |
| `CE22.halves_differ` | The two side trees of a root cut can admit different root values. |
| `CE22.single_fits` | A one-child forest fits iff the edge compatibility holds and the child fits. |
| `CE22.fibre_product_from_G1` | `Form.Pres.Open.Cut.fibre_product` = G1 applied to `Form.Pres.Open.Cut.amalg`. |
| `CE22.edge_join_iff_root_join` | `((a,ka),(p,ra))` is in the edge join over `c` ⟺ `((p,[a,ka]),(p,ra))` is in the root-cut join of the one-child tree `⟨vals,[c,t]⟩` and the rest over equal root value. |

## 3. Edges

The full lists are in `structure.json`. The ones that carry the argument:

- **Statement edges.** All three P1 theorems and `irect_iff` mention `Cascade.Assembly.join` in their statements (E1–E4). That is a shared *vocabulary*. It is not a relation between the theorems.
- **Proof edges.**
  - `fibre_product → Cut.amalg`, `face_compat` (E5, E6).
  - `cut_image → Forest.fits_append`, `fits_append_split` (E7, E8). `cut_image` does **not** reference `amalg_cut` or `Amalg` (E18, an absence in `value_refs`).
  - `amalg_cut → fits_append` (E9).
  - `fits_edge_join`'s proof is `simp only [Tree.Fits, Forest.Fits, join]; tauto` (E11).
- **Users (transitive, from the index).**
  - `cut_image`, `fits_edge_join` and `fibre_product` each have **0** users (E15–E17).
  - `amalg_cut` is used by `amalg_at` and `fieldEq_cut` (E13, E14).
  - `irect_iff` is used only by `rect_iff_product` (E12).
  - So none of the three P1 theorems is a chokepoint, and reorganizing them exposes no release dependents.
- **Memory edges.**
  - `j247awyz depends_on d2rzre4v` and the converse (M1, M2).
  - Both `depends_on tpgx49y2` (M3, M4).
  - Both are `supported` by the formal finding `xcsc63rp` (M5, M6).
  - `research_grounds` reports both cards as continuous and unexposed (M7, M8).

## 4. Reproduce

- `inspect_definition`, for each release name in §2.
- `source_read(path="LEAN/Cascade/Assembly.lean")` (lines 1–719).
- `source_read(path="LEAN/Cascade/Assembly/JoinTree.lean")`.
- `source_read(path="LEAN/Form/OpenGlue.lean", 380–600)`.
- `trace_dependencies(direction="used_by", transitive=true)` for:
  - `Tree.amalg_cut`, `Tree.cut_image`, `Tree.fits_edge_join`, `Form.Pres.Open.Cut.fibre_product`, `Cascade.Assembly.irect_iff`;
  - also `used_by` on `Cascade.Assembly.join` (12 users).
- `search_theorems(query="Cascade.Assembly.irect_iff", match="shape")`. Result: no other member.
- `research_get` for `j247awyz`, `d2rzre4v`, `h2m89gmt`, `kgmk83rg`, `tpgx49y2`, `k7b2axyg`, `rng9y58n`, `z68empv6`, `j7cw4tr3`, and for `wc6w95nz` §§claim, 1, 3, 4, 6, 7.
- `research_grounds` for `j247awyz` and `d2rzre4v`.
- `research_between(a="j247awyz", b="d2rzre4v", max_len=2)`.
- `lean_check(workspace="ce22-e57a32", files=["ce22/CutJoin.lean"])` and the same for `ce22/CutJoinCorollaries.lean`.

## 5. Interpretation

**¶1. `fibre_product` is the general theorem at the projected halves (proved).**
G1 holds for every PreSurgery. Its proof is two lines in each direction: ⊆ by `compat`, ⊇ by `Amalg`. `Form.Pres.Open.Cut.fibre_product` re-proves exactly this argument inline, and `CE22.fibre_product_from_G1` obtains it as `(image_eq_join_iff_amalg (C.pre nm)).2 (C.amalg nm)`.

So all of `fibre_product`'s mathematical content is `Cut.amalg`: the recombination construction `C.recomb`, `recomb_completes`, `ins_recomb` and `out_recomb`, several hundred lines of OpenGlue. The join statement is packaging.

G1 is in turn `irect_iff` applied to the image, together with `Amalg S ↔ IRect ι κ (image)` (argued here; `h2m89gmt` item 4 has it in experimental Lean as `amalg_iff_irect_image`).

**¶2. `cut_image` is the general theorem at *independently specified* halves; its content is `fits_append` (proved / argued).**
The side sets in `cut_image` are `{⟨vals,F⟩.Fits}` and `{⟨vals,G⟩.Fits}`. These are the side trees' own families, defined without reference to the whole tree. They are *not* the projected halves: an inside-feasible half whose root value the outside tree cannot meet is not realized (`CE22.halves_differ`; also `wc6w95nz` §1, `Research.B002.Example`).

So `cut_image` is an instance of G2, not G1. G2's Glue condition is what its proof establishes: any `x ∈ Fits⟨vals,F⟩` and `y ∈ Fits⟨vals,G⟩` with equal root value are realized by `(a, l₁ ++ l₂)`, by `Forest.fits_append` and `splitAt_append`.

Extracted: the proof does not use `amalg_cut` (E18). Mathematically it does not need `Amalg`: `Amalg` *follows* from it (G3, ¶P2-c).

**¶3. `fits_edge_join` is a different statement (proved).** It differs in three respects.
- (a) **The compatibility is an arbitrary Boolean relation `c`**, not equality of interface values. By `eqRep_iff_difunctional` it is equality of single values only when `c` is difunctional. The memory already holds an experimental witness that a root edge can fail this (`Research.B002.Critic.edge_not_eq_interface`, `wc6w95nz` §6).
- (b) **It is pointwise and needs no gluing argument.** Its proof is unfolding (`simp; tauto`). The "amalgamation" is built into the definition of `Fits`, because the edge constraint is the only link between the subtree and the rest.
- (c) **It becomes a node cut only after a translation.** Put the parent value on the inside half too, and move `c` into the inside half's condition. Then it is the root cut that puts the first child alone on the inside (`CE22.edge_join_iff_root_join`, proved at the release; `wc6w95nz` §6 has the same as experimental `Reroot.edge_cut_iff_node_cut`).

So `fits_edge_join` is related to `cut_image` by a **translation**, not identity: the edge's compatibility relation becomes a side condition, and the interface becomes the parent's value.

**¶4. Where hypotheses enter.**
- `cut_image` and `fits_edge_join` have no hypotheses. Every obligation is discharged by the definition of `Fits`.
- `fibre_product` has none beyond the `Cut` structure. Its seven fields (`ups_ins`, `ups_out`, `ups_face`, `face_bottom`, `sealed_ext`, `sealed_out`, `side`) are obligations on whoever *constructs* the cut. They are used inside `Cut.amalg` via `recomb_completes` and `sealed_edge`; I did not trace each field to its use site.
- `Amalg` in G1 is discharged per class: by `Tree.amalg_cut` for trees and `Cut.amalg` for presentations.

## 6. Findings

### P1: one theorem schema, merge the accounts

What is true in the proposal:
- G2 is one statement of which `cut_image` and `fibre_product` are both instances. `fibre_product` takes Γᵢ = the projected halves, where Glue reduces to `Amalg`. `cut_image` takes Γᵢ = the side trees' own families.
- `fits_edge_join` reaches G2 only through `edge_join_iff_root_join`.

So "one schema" is defensible for two of the three, and through a stated translation for the third. "The same result" is not. The **first inference that does not transfer**:
- From `fibre_product`'s side sets to `cut_image`'s, the step "Γ₁ = `ins''Γ`" fails. Witness: `CE22.halves_differ`.
- From `cut_image` to `fits_edge_join`, the step "the compatibility is equality of one interface value" fails unless `c` is difunctional (`eqRep_iff_difunctional`).

What a merged account would destroy:
1. **Where the work is.** The work is recombination of presentations for `fibre_product`, independence of forest blocks for `cut_image`, and nothing (definition) for `fits_edge_join`.
2. **Projected versus independently specified side families.** This is the distinction that makes the tree result usable for local computation: a side family can be computed without the whole.
3. **Relation versus single interface value.** This is the distinction `wc6w95nz` §6 builds its "one-variable separator" boundary on.

Alternative organization (argued):
- Keep the accounts.
- State G2 once, as a formal card or a release theorem. `h2m89gmt` already states an equivalent form experimentally.
- Relate each account to it with the precise relation: `fibre_product` *instance-of* G1/G2 at the projected halves; `cut_image` *instance-of* G2 at the side families; `fits_edge_join` *translates-to* a root cut (`edge_join_iff_root_join`).
- Nothing needs re-proving, and no release dependents are exposed (E15–E17).

### P2: transfer to independently specified halves

**P2-a. False as stated (proved).** `CE22.Counter.proposal_false`:
- Γ = {(false, ())} ⊆ Bool × Unit; one-point interface; Γ₁ = univ, Γ₂ = univ.
- `Amalg` holds, the realized halves are contained in the side families, and the interface values agree under every reading of "the same": ι''Γ₁ = κ''Γ₂ = realized values = {()}.
- But `(true, ())` is in the join and not in the image.

The extra inside half `true` is unrealized and still has a compatible partner. `Amalg` speaks only of realized halves, so it cannot exclude this.

**P2-b. The correct transfer (proved).** G2, `CE22.image_eq_join_iff`: given the containments, image = join ⟺ **Glue**, i.e. every compatible pair *from the side families* is realized together.
- `Amalg` is not a separate condition: G3 derives it.
- Equivalently (argued, by comparing statements): Glue ⟺ `Amalg` ∧ the two identifications of `h2m89gmt` (`ins''Γ = {x ∈ Γ₁ | ∃ y ∈ Γ₂, ι x = κ y}` and the mirror).
- `h2m89gmt` shows the three conjuncts are independent. My G2 packs them into one condition and shows which way implication runs. Both factorizations are useful: G2 says what to prove, `h2m89gmt` says what fails when you don't.

**P2-c. The proposed application is wrong twice.**
- (i) Tree side families need not have the same interface values. `CE22.halves_differ`: root values {0,1}, inside subtree compatible only with 0, so the inside half admits {0} and the outside half {0,1}. P2's hypotheses therefore do not even apply to `cut_image` in general.
- (ii) The derivation runs the other way. `CE22.amalg_cut_of_cut_image` gets `amalg_cut` from `cut_image` in one line, through G3. The converse needs Glue, which is `fits_append` again (proved). `wc6w95nz` §4 records the same reversal experimentally (`Research.B002.amalg_cut_of_cut_image`).

**Recommendation (argued).** In the release, `amalg_cut` and `cut_image` are proved independently from the same lemmas (E7, E9; `wc6w95nz` §1). The economical order is `fits_append` → `cut_image` → `amalg_cut` (one line) → `fieldEq_cut`, `amalg_at`. This reversal is grounded in a proof in the new direction (proved). It exposes `amalg_at` and `fieldEq_cut` only as re-derivations with unchanged statements.

### P3: the "circular" pair

**¶1. Facts (computed, by reading).**
- `j247awyz` (kind `obligation`, state open, no grade, version N, unchecked) has `depends_on` to `bq5dg7c9`, `tpgx49y2` and `d2rzre4v`.
- `d2rzre4v` (kind `obligation`, state open, no grade, version 1.0.0, checked against 1.0.1) has `depends_on` to `j247awyz` and `tpgx49y2`.
- `research_grounds` reports both continuous and unexposed.
- Every card with an inbound `depends_on` to either one is also an ungraded obligation: `k7b2axyg`, `rng9y58n`, `z68empv6`, and the retired `j7cw4tr3`.
- The two cards' only formal neighbour, `xcsc63rp`, relates to both by `supports`, not `depends_on`.
- Former ids show both are migrated Book III register rows (PA-A02, PA-B05).

**¶2. There is no circular warrant (argued).**
- In this memory, warrant is a property of *graded* kinds (finding, hypothesis, note, objection; `research_schema`). Obligations carry no grade.
- A `depends_on` between two open obligations says that discharging one presupposes the other: a scheduling or presupposition fact about open work.
- A cycle there means the two obligations must be discharged *together*, or one must first be narrowed. It is not a fallacy.
- No graded card within one hop rests on the cycle. I did not check further hops.

**¶3. Is either edge wrong on its merits? (argued)**
- `d2rzre4v → j247awyz` is sound. "When does a claim about a whole reach some, every or a designated part" is asked *per reading* of the whole claim, and `j247awyz` is the obligation to supply those readings.
- `j247awyz → d2rzre4v` is weaker. `j247awyz`'s discriminator ("some participant active holds, every specified participant active fails") is a separating case between readings. It needs no theory of reach, although `d2rzre4v`'s cases supply instances of it.
- If the archivist wants to change anything, retype `j247awyz depends_on d2rzre4v` to `relates` (or `motivates`, from `d2rzre4v` to `j247awyz`), with that reason recorded. Do not delete it. The schema permits retyping with a reason.
- The shared ground is already explicit: both depend on `tpgx49y2`.
- "Removing one of two edges to break circular warrant" would encode a false diagnosis and pick a direction without argument.

## 7. Coverage

- **Experimental Lean** (`Research.B002.*`, `Reroot.*`) is in no reference index. I read it only through the cards `h2m89gmt` and `wc6w95nz`, which cite it at `exp:50ea1fbd` and `exp:bb9b8843`; I did not compile it. Where I state agreement with those results, my evidence is my own Lean at the release.
- I did not trace `Form.Pres.Open.Cut`'s seven sealing fields to their individual uses.
- Module import closures were **not measured**.
- I checked only one hop of `depends_on` around the P3 cards.
- `bq5dg7c9` was not opened.
- I did not read `RESEARCH/` or the earlier register, which is excluded by the study rules. So the register's own reason for the mutual dependency (PA-A02 ⇄ PA-B05) is unknown to me.

## 8. Lean written, and its check

| File | sha256 | `lean_check` result |
|---|---|---|
| `ce22/CutJoin.lean` | `cc203a4d…e02b` | **pass**, 13 declarations, no `sorryAx`; module axioms `propext`, `Quot.sound`, `Classical.choice` (check `428bbb82…`) |
| `ce22/CutJoinCorollaries.lean` | `3b90ef0c…9e0f` | **pass**, 2 declarations; same axioms; imports `ce22.CutJoin` (check `a93db07c…`) |

The axioms are reported per module, not per declaration. `Classical.choice` enters at least through `Form.OpenGlue`, whose `fibre_product` itself depends on it. An earlier version of the corollary file failed: a `simp` reduced `p = p` to `True`. It was fixed by closing with `tauto`; no statement changed.

## 9. Directions

### Archivist

1. **Do not merge** the accounts presenting `fits_edge_join`, `cut_image` and `fibre_product` (`wc6w95nz`, `eatw8ek2`).
   - Warrant: ¶1–¶3; the distinctions listed under P1.
   - Instead add these relations:
     - `eatw8ek2` → `h2m89gmt`: `relates`, with the note "`fibre_product` is the projected-halves case; Glue = `Amalg`; `CE22.fibre_product_from_G1`".
     - `wc6w95nz` §7 claims "no Lean relates" sealed cuts to tree cuts. That remains true as a statement about `Amalg` proofs. Both join statements, however, are instances of one abstract theorem (G2); note this in §7 as a pointer, not as a dependency.
   - Exposed dependents: none.
2. **P2 must not be recorded as a finding.** If someone records it, attach `CE22.Counter.proposal_false` as a `refutes`.
   - The correct statement already exists as `h2m89gmt` (formal, experimental).
   - A carry-over "as stated" to the release would need G2 or `h2m89gmt`'s `image_eq_join_iff` in an adopted build.
3. **Do not remove** either `depends_on` between `j247awyz` and `d2rzre4v` on grounds of circular warrant; that diagnosis is false (P3 ¶2). Optionally retype `j247awyz depends_on d2rzre4v` to `relates` with the P3 ¶3 reason.
   - The distinction to keep: `d2rzre4v`'s reach questions are posed per reading.
   - Exposed: nothing graded.

### Formalizer

Items to prove. The first three are proved in `ce22-e57a32`; they are offered for adoption.

- **(F1)** `Cascade.Assembly.image_eq_join_iff` (G2) and `amalg_of_image_eq_join` (G3) in `Cascade.Assembly`, statements exactly as in `ce22/CutJoin.lean`.
  - Done = in a release, with `Form.Pres.Open.Cut.fibre_product`'s proof replaced by `(image_eq_join_iff_amalg (C.pre nm)).2 (C.amalg nm)`.
- **(F2)** Reverse the tree order: `Tree.amalg_cut := amalg_of_image_eq_join _ (Tree.cut_image vals F G)`.
  - Done = release builds, with `amalg_at` and `fieldEq_cut` unchanged.
- **(F3)** `Tree.fits_edge_join` restated as a corollary of `cut_image` through `edge_join_iff_root_join`.
  - Optional: it is already a one-line unfolding, so this is for exposition only.
- **(F4, open)** Independently specified side families for sealed cuts.
  - Define `C.insFam nm : Set Part` (completions of the inside sub-presentation, without reference to `C.fam`) and prove `(fun G => (C.ins G, C.out G)) '' C.fam nm = join (C.insFam nm) (C.outFam nm) (face = face)`, i.e. G2's Glue for presentations.
  - Evidence that this should hold: argued only, by analogy with `fits_append`. It is the presentation counterpart of what makes `cut_image` stronger than `fibre_product`.
  - Done = proved, or a counterexample showing that sealing does not give independent sides.

### Teacher

**Route.**
1. Begin with `join`.
2. Then draw the G1/G2 spine: one PreSurgery, two choices of side sets (projected or independent), and one condition (Glue). Glue reduces to `Amalg` when the side sets are projected.
3. Hang the three release theorems on it:
   - `fibre_product` at the projected end; its work is recombination;
   - `cut_image` at the independent end; its work is `fits_append`;
   - `fits_edge_join` off to the side, joined by a dashed "translation" edge (`edge_join_iff_root_join`); its work is definitional.

**The example that makes it visible.** `CE22.halves_differ`, a tree whose two halves admit different root values, shows why projected ≠ independent. `CE22.Counter` shows that `Amalg` alone cannot cross that gap.

**Where the picture misleads.** A shared `join` in three statements (extracted, E1–E3) looks like a shared theorem. It is shared vocabulary. Only the interpreted edges I1, I3 and I5 relate the theorems, and I5 is a translation, not an instance.

**For P3.** Draw the two obligations as a two-cycle of *open work* with a common ground `tpgx49y2`. Don't draw it as a cycle of support arrows.

### Investigator

**Entry points** ("smallest found" among the alternatives listed; closures unmeasured):
- **Any family with two readouts:** G2 (`CE22.image_eq_join_iff`, or experimental `h2m89gmt`).
  - Your obligations: the halves lie in your side families, and Glue for compatible side pairs. You do *not* need to prove `Amalg` separately (G3).
- **Tree-structured constraints:** `Tree.cut_image` has no hypotheses. It gives the family as a join of two *independently computable* side families, at any division of the root's children. Use `Tree.amalg_at` for non-root nodes (`Amalg` only).
  - For edge constraints that are not equalities, use `fits_edge_join`, or translate them to a node cut by carrying the parent value (`edge_join_iff_root_join`).
- **Presentations:** `Form.Pres.Open.Cut.fibre_product`.
  - You discharge the seven sealing fields of `Cut` when you construct the cut.
  - The side families are projections of the whole family, so you cannot compute a side without the whole (see F4).
- **Computation.** `join` is a `Set`. The executable counterparts are `Cascade.Assembly.route` / `route_agree` (single interface values; listed) and `shareRoute` / `shareRoute_agree` (any finite-witness compatibility, including non-difunctional edges). They are proved to agree with `Cascade.Listed.eval` on the explicit joint list. Their costs are modelled formulas (`ifaceCost_le`, `shareCost_le`), not measured; observed performance is unmeasured.

### Critic

Claims worth independent attack:
- (C1) "Glue ⟺ `Amalg` ∧ both identifications of `h2m89gmt`, given the containments."
- (C2) "`j247awyz` can be discharged without `d2rzre4v`."
