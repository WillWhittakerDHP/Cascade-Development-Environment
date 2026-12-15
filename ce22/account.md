# Extraction and reconstruction from local descriptions: what release 1.0.1 already contains

Seed: memory card `q5h377qr`. Release: 1.0.1 (build `1.0.1+lean4.36.0-1657eb89fad5eb75`).

## 0. Reading this account; the schema of `structure.json`

- §1 states the mathematics. §2 gives the verdict. §3 lists where the release contains the
  mathematics, and in what form. §4 covers the Lean written here. §5 covers what the memory should
  record. §6 lists remaining Lean work. §7 covers limits.
- `structure.json` (schema `ce22-structure-1`) has these keys:
  - `seed` and `release` say what was read.
  - `setting` gives the definitions.
  - `concepts`: the card's notions. Each entry has its statement, whether it is in the release
    (`in_release`), the declaration in this workspace (`workspace_decl`) and the card's declaration
    (`card_decl`).
  - `release_instances`: release declarations that are special cases. Each entry has the release
    name, how it reads in E/R terms (`reading`), the `relation` (equal / equivalent / instance /
    argued instance), the workspace theorem that proves the reading (`bridge`), and a `grade`:
    "formal (this workspace)" means checked here, "argued" means by reading only.
  - `release_lookalikes_not_instances`: release results that look related but are not instances,
    with the reason.
  - `absent_from_release`: what the release does not contain.
  - `memory_relations_proposed`: links proposed for the archivist.
  - `lean_files`: the Lean written here and its check result.
- **The seed revision.** The task asks for the card as it stood at memory commit `36dbaafd`.
  `research_get` takes no `at` argument, and its revision list gives no commit for the current
  revision (`81f901d4`). I read that revision. The revision before it (`68839c33`) differs only in
  wording: the change log calls it "wording only", and the mathematics in the two texts is the same.
  So this account does not depend on which of the two was in force at `36dbaafd`. An earlier
  revision (`cb76351f` or `da57c1f6`) would lack §4 of the card (the exactness demands) but have the
  same §1–3.

## 1. The mathematics (for the teacher)

Fix a set X of possible cases and a subset S ⊆ X of **admitted** cases. A **local description** is a
map r i : X → L i. You may have many, indexed by i.

- **Extraction** E sends a family A of cases to what each description sees of it:
  E(A)ᵢ = r i '' A.
- **Reconstruction** R sends supplied local reports e (one set eᵢ per description) to the largest
  admitted family consistent with them: R(e) = {x ∈ S | every r i x ∈ eᵢ}.

These two operations form a **Galois connection**: for A ⊆ S, "every local view of A lies inside
e" holds exactly when "A ⊆ R(e)". The standard consequences follow:

- A ⊆ R(E A): reconstruction never loses a case.
- E(R e) ⊆ e.
- E∘R∘E = E and R∘E∘R = R.

The card separates several "exactness" demands one can make:

- **Realization of e**: E(R e) = e. Every supplied local possibility occurs in some admitted whole.
  Its failure means the reports are mutually inconsistent.
- **Recovery of A**: R(E A) = A. The local views determine the family. Its failure means
  correlation was lost.
- **Separation**: recovery of every A ⊆ S. This is the same as E being injective on such families.
- **Question-relative preservation**: v '' R(E A) = v '' A for a question v. The answers to v
  survive reconstruction even if the family does not.

The card's main theorem says when answers are preserved. Answers to v survive for **every** family
iff v is **locally settled**: at every admitted case x, some single description r i pins down v among
admitted cases with the same r i-value. The description may differ from case to case. Two variants
follow:

- **Joint profile.** Preserving the joint profile of several questions needs one description per
  case that settles all of them at once.
- **Each field.** Preserving each question's field separately allows a different settling
  description per question.

A two-bit square shows the gap between the two. Description i reads bit i and question i asks for
bit i:

- Each field is preserved, because description i settles question i everywhere.
- The diagonal {00, 11} reconstructs to all four points, so the joint profile is lost.

The decomposition A = R e ⇔ (A = R(E A) and E A = E(R e)) is the card's "exact-cut theorem".

## 2. Verdict

**The general theory is not in release 1.0.1. Several of its two-description special cases are,
under other names.**

What is absent from the release:

- the extraction/reconstruction pair, its Galois connection and its closure laws;
- `realize_iff`, `recon_eq_iff` and the separation identity;
- `LocallySettled` and the preservation theorems (`preserves_all_iff`, the profile form and the
  each-question form).

Every declaration the card cites is experimental: B026, RR18 and B002Check, at three different
`exp:` commits. A name search of the release finds none of them, nor `IntegratedRecovery` or B002's
`image_eq_join_iff`.

What is present: release results that, read correctly, are recovery, realization or answer-loss
statements for **two descriptions** (the two sides of a pair). §3 lists them; §4 proves most of the
readings in Lean.

## 3. Where the release contains it, and in what form

| Release declaration | Module | Reading in E/R terms | Status |
|---|---|---|---|
| `Cascade.Assembly.join` | Cascade.Assembly | R on the matched carrier {ι x = κ y} with descriptions fst, snd | **equal**, `CE22.join_eq_R` |
| `Cascade.Assembly.irect_iff` (`IRect`) | Cascade.Assembly | **recovery** Γ = R(E Γ) on the matched carrier | **equivalent**, `CE22.irect_iff_recovery` |
| `Cascade.Assembly.rect_iff_product` (`Rect`) | Cascade.Assembly | recovery on the full carrier | **equivalent**, `CE22.rect_iff_recovery` |
| `Cascade.Assembly.Amalg` | Cascade.Assembly | recovery of the realized pairs (ins m, out m) | **equivalent**, `CE22.amalg_iff_recovery` |
| `Cascade.Assembly.fieldEq_iff_amalg` | Cascade.Assembly | field locality for all evidences ⇔ recovery of the realized pairs | composition of the above |
| `Cascade.Assembly.EmptyJoin.no_admissible` | Cascade.Assembly | **realization failure** (sides {true}, {false}; R e = ∅) | instance, `CE22.emptyJoin_not_realized` |
| `Cascade.Decomposition.marginalProduct` | Cascade.Decomposition | R(E W) on the full carrier, as lists | **equal as membership**, `CE22.mem_marginalProduct_iff` |
| `subset_marginalProduct` | Cascade.Decomposition | A ⊆ R(E A) | immediate from the bridge |
| `marginal_product_sound` | Cascade.Decomposition | v''A ⊆ v''R(E A): a determined verdict on R(E A) is right on A | argued (list evaluator) |
| `corr_cross_query` | Cascade.Decomposition | **answer loss** for v = (x₀ = x₁) on the diagonal | set twin `CE22.diag_answer_lost`; list link argued |
| `corr_unary_query` | Cascade.Decomposition | a coordinate question is preserved (locally settled) | argued |
| `Cascade.Family.pair_field_sub` | Cascade.Family | A ⊆ R(E A) for the joint field | instance, `CE22.pair_field_eq_R` |
| `pair_field_strict` | Cascade.Family | recovery fails for the diagonal | instance, `CE22.diag_not_recovered` |
| `pair_field_product` | Cascade.Family | recovery holds for products | argued, immediate |
| `Cascade.JoinTree.RelTree.FullJoin` | Cascade.Assembly.JoinTree | R on K → V with "agree with a tuple on the schema" descriptions | argued identification |
| `Cascade.JoinTree.RelTree.projection_eq` | same | **realization** (gluing) under running intersection and edge consistency | argued |
| `Gap.consistent_without_join`, `Triangle.*`, `Cascade.Assembly.CyclicMarginals.cyclic` | same / Assembly | realization failures without running intersection | argued |
| `Cascade.Observation.Resolves` | Cascade.Observation | the uniform case of local settling (one description for all cases) | sufficient, `CE22.locallySettled_of_resolves` |

**Lookalikes that are not instances:**

- `Cascade.Family.hull_gc` is a different Galois connection: a family of sets maps to its
  (⋂, ⋃) interval. It does not extract through descriptions.
- `Cascade.Assembly.order_exact_iff` concerns the order of assembling and redescribing.
- `Organization.Redescription.Joint.Atomic.single_not_joint` has the same each-versus-joint *shape*,
  but its setting is coarse versus fine presentations, not A versus R(E A). The card already says so.

**The B002 point.** The card's §2 says "the exact-cut theorem is `recon_eq_iff`". In the release,
the closest matches are `irect_iff`, `Amalg` and `fieldEq_iff_amalg`. B002's T1, with independently
supplied side sets and two identification premises, is **not** in the release. The release has only
the special case where the side sets are the projections of the family. In that case the
identifications hold automatically (E∘R∘E = E), and the statement reduces to `irect_iff`.

## 4. Lean written here (for the formalizer)

The file is `ce22/ReconBridge.lean`. It imports `Cascade.Assembly`, `Cascade.Decomposition`,
`Cascade.Family` and `Cascade.Observation`. Everything is in namespace `CE22`.

**`lean_check`: ok** on `1.0.1+lean4.36.0-1657eb89fad5eb75`. It contains 38 declarations and uses
the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`. The only warnings
are deprecations (`Set.mem_setOf_eq`, `push_neg`).

- **Part 1, the general theory.** It restates the card's §1 from scratch, in release vocabulary:
  `E`, `R`, `gc`, `le_R_E`, `E_R_le`, `E_R_E`, `R_E_R`, `realize_iff`, `recon_eq_iff`, and
  `separates_iff` (injective E on subsets of S ⇔ recovery of every such family; the card argued
  this and did not formalize it).
- **Part 2, the bridges.** Two descriptions are encoded as `pr : ∀ b : Bool, X × Y → cond b X Y`
  and `sides Γ₁ Γ₂`. The bridges are `join_eq_R`, `irect_iff_recovery`, `rect_iff_recovery`,
  `R_univ_pr`, `amalg_iff_recovery`, `emptyJoin_not_realized`, `mem_marginalProduct_iff` and
  `pair_field_eq_R`.
- **Part 3, preservation.** It defines `LocallySettled` and proves `image_subset_image_R_E` and
  `preserves_all_iff` (both directions; necessity picks, by choice, one counter-witness per
  description). It also proves `locallySettled_of_resolves`.
- **Part 4, examples.** `diag_not_recovered` and `diag_answer_lost`: the release's two-bit diagonal
  read as recovery failure and answer loss.

This is my own formalization, written against the release. I did not copy the B026 files, and I
did not compare it with them by `compare_unfolded`.

## 5. What the memory should record (for the archivist)

I wrote nothing to the memory, as the study rules require. Recommendations:

1. **A version note on `q5h377qr`.** All its Lean is experimental and none of it is in release
   1.0.1. The general E/R theory and the preservation criterion remain experimental. The
   two-description instances are in the release under the names in §3.
2. **Three missing links.** The card relates to none of the cards that hold the release
   counterparts. Add:
   - `relates kgmk83rg` — release `irect_iff` is recovery on the matched carrier;
     `rect_iff_product` is recovery on the full carrier.
   - `relates xhjd8g2v` — `marginalProduct` = R(E W); `marginal_product_sound` is
     v''A ⊆ v''R(E A); `corr_cross_query` is answer loss; `corr_unary_query` is preservation of a
     locally settled question.
   - `relates pwz9d29f` — the join-tree `projection_eq` is realization (gluing) under running
     intersection. This one is argued only.
3. **Grade the bridges.** The two-description identifications are formal at workspace grade (§4)
   and argued for the list and join-tree forms. They have not been independently reviewed, so
   record them as provisional.
4. **No conflict found.** Nothing in the release contradicts the card. Its Rect and Diag examples
   have release twins: `pair_field_strict`, `corr_cross_query` and `diag`.

## 6. What would need Lean work (for the formalizer)

**If the general theory is to be adopted**, move Part 1 and Part 3 of `ReconBridge.lean` into a
release module (`Cascade.Family.Recon` would suit) and restate the Part 2 bridges as corollaries
there. The following are still missing:

- `profile_preserves_all_iff` and `each_preserves_all_iff`. Both are corollaries of
  `preserves_all_iff`, taking v := the joint profile, or v := w q for each q.
- The `Rect` square in this setting: each field preserved, joint profile lost.
- The list link: `marginal_product_sound` derived from `image_subset_image_R_E` via
  `mem_marginalProduct_iff` and `Listed.eval`.
- The join-tree identification: `RelTree.FullJoin = R univ … (relations)`, with "agrees with some
  tuple on schema" as the description, and `projection_eq` read as `realize_iff`.
- The card's own open items:
  - a view that is locally settled next to one that is not, under the same descriptions;
  - the link to `IntegratedRecovery`, which is not in the release either.
- B002's T1 with supplied side sets, if the exact-cut reading is wanted in the release.

## 7. For an investigator using this mathematics

To use it in an application:

1. Choose the carrier S and the descriptions.
2. Use `realize_iff` to check whether supplied reports are consistent.
3. Use recovery (R(E A) = A) to check whether the reports pin down the family.
4. Use `preserves_all_iff` to check whether the answers you care about survive, even when the
   family is not recovered. Check `LocallySettled` case by case. When one description works for
   all cases, the release's `Resolves` is enough.

For two parts joined at an interface, the release already gives you recovery as
`IRect`/`Amalg`/`fieldEq_iff_amalg`. For trees of relations, it gives realization under running
intersection.

**Limits.** These are characterizations, not decision procedures or bounds. There were no case-bank
draws and no independent review.

**What I could not establish:**

- which revision was in force at memory commit `36dbaafd` (see §0);
- the list-level and join-tree identifications, which remain argued.
