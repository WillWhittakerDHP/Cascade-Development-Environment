# Extraction and reconstruction from local descriptions: what release 1.0.1 already contains

CE-22 account of memory card `q5h377qr`. Build `1.0.1+lean4.36.0-1657eb89fad5eb75`, workspace `ce22-fbaf68`.

**Short answer.** Release 1.0.1 does **not** contain the card's general apparatus. It has no extraction/reconstruction pair over an arbitrary index type with a carrier. It has none of `E∘R∘E = E`, `realize_iff`, `recon_eq_iff`, `LocallySettled` or the per-question/joint-profile preservation theorems. It does contain the mathematics **in part**, in four forms:

1. **The Galois connection.** It is `Organization.Incidence.img_gc` (the image adjunction `exImg ⊣ allPre`) applied to one particular relation, which I call the *description incidence*. I prove this here (`gc_from_release`). When the carrier is everything, the connection is also a product of Mathlib's `Set.image_subset_iff` (`gc_univ_mathlib`).
2. **Recovery for two descriptions.** This is the release's rectangularity theorems: `Cascade.Assembly.irect_iff` (interface-matched pairs) and `rect_iff_product` (all pairs). The release's `Amalg` is recovery of a cut's realized pairs. Each of these is proved here from release declarations only.
3. **One-description and joint-view special cases.** These are in `Cascade.Agreement` and `Cascade.Sufficiency`. Here the memory has no record and no Lean link yet.
4. **Two-coordinate examples, as lists or witnesses.** These are in `Cascade.Decomposition` and `Cascade.Abstraction`, together with the release's `diag` sets.

The card's experimental Lean (`Research.B026.Recon` at `exp:07ea2371…`, `Research.B026.AnswerPreservation` at `exp:88dc060a…`) has its own copies of `E` and `R` and uses only `Cascade.Assembly` from the release.

---

## How to read this account

* **§0** says which text of the card I read.
* **§1** states the mathematics once, in one notation, for the teacher.
* **§2** maps each item of the card to the release. This is the core of the account.
* **§3** describes the Lean written here and its check result.
* **§4** is for the archivist. **§5** is for the formalizer. **§6** is for someone who wants to use this mathematics.
* **§7** lists what I could not establish.

### Schema of `ce22/structure.json`

It is a JSON object with these keys:

* `schema`: a string.
* `provenance`: the build, the workspace, and the card revision read.
* `notation`: the symbols used.
* `card_items`: one entry per mathematical item of the card. Each entry has:
  * `id`
  * `statement`
  * `card_decls`: the experimental Lean names and their builds
  * `release_status`: one of `absent`, `instance-in-release`, `special-case-in-release`, `analogue-only`
  * `release_links`: a list of release-link ids
* `release_decls`: one entry per release declaration I relied on. Each entry has `name`, `module`, `kind` and a short `statement`.
* `relationships`: the edges. Each edge has:
  * `id`, `from`, `to`
  * `relation`: one of `is-instance-of`, `specializes`, `generalizes`, `equivalent-under-bridge`, `witness-of-failure`, `analogue`, `duplicate`
  * `evidence`: `formal-here` (proved in `ce22/ReleaseBridges.lean`), `formal-architect-snippet` (a lean_snippet that was not saved), `read` (from the source text), or `argued`
  * `bridge_decl` (when there is one)
  * `first_nontransfer`: the first step that does not carry over
* `bridges`: the declarations in `ce22/ReleaseBridges.lean`, each with its statement.
* `absent`: what the release does not contain.
* `memory_recommendations`: proposed record relations and corrections. None of them has been executed.
* `lean_work`: missing results, with precise statements and suggested proof routes.
* `not_established`: what remains unknown.

---

## 0. Which text of the card I read

The commission names the card as it stood at memory commit `36dbaafd`. None of the tools available to me reads a card at a commit. `research_get` returned revision `81f901d4fe0a039f`, whose last revision is dated 2026-12-12 (B057, wording only). `source_read` refuses `research/records/` at an `exp:` commit. **I could not confirm that `36dbaafd` is this revision.**

The revision history (2026-12-11 substantive ×2, 2026-12-12 wording only) shows that §§1–3 have kept the same mathematics since the B026 narrowing. If `36dbaafd` predates the B030 DIGEST, its §4 is missing. Only §4's pointers to other cards would be affected, not anything said here about the release.

## 1. The mathematics (for the teacher)

### Setting

* `X` is a set of possible cases.
* `S ⊆ X` is the set of *admitted* cases (the carrier).
* For each index `i` there is a *local description* `r i : X → L i`. The index type is arbitrary and the codomains `L i` may depend on `i`.

### The two operations

* **Extraction** of a family `A ⊆ S`: `E(A)ᵢ = r i '' A`. This is what the family shows through each description separately.
* **Reconstruction** of supplied local sets `e = (eᵢ)`: `R(e) = {x ∈ S | ∀ i, r i x ∈ eᵢ}`. This is the largest admitted family all of whose local readings are allowed.

### Facts

* **Galois connection.** For `A ⊆ S`: `E(A) ≤ e ⇔ A ⊆ R(e)`.
  * Consequences: `A ⊆ R(E A)`, `E(R e) ≤ e`, `R∘E∘R = R` and `E∘R∘E = E`.
* **Realization.** Supplied local sets `e` come from some admitted family exactly when `E(R e) = e`. So the reconstruction is the canonical candidate.
* **Recovery of `A`.** `R(E A) = A`: the local images determine the family.
* **`recon_eq_iff`.** `A = R(e)` if and only if `A` is recovered and `E A = E(R e)`.
* **Separation.** Recovery of every `A ⊆ S`, which is the same as `E` being injective on subsets of `S`.
* **Question-relative preservation.** Take a question `v : X → Ω`. Then `v '' R(E A) = v '' A` for **every** `A ⊆ S` if and only if, at each admitted `x`, **one** description settles `v` among admitted cases. That description may depend on `x`; this condition is `LocallySettled`. Two refinements follow:
  * **Joint profile.** The joint profile of several questions is preserved if and only if one description settles all of them at each `x`.
  * **Separate fields.** Each field is preserved separately if and only if each question has its own settling description at each `x`.

### Two examples

* **Rect.** Two Boolean coordinates, read separately. Every field is preserved, but the correlation `x₀ = x₁` is lost.
* **Diag.** Windows `{0,1}` and `{1,2}` on three bits. The question `x₀ = x₂` is lost.

### The key picture for teaching

`E` and `R` are the image–preimage adjunction applied to a single relation: "case `x` has reading `l` under description `i`". Recovery is "the family is closed under recombining readings". With two descriptions, recovery is the familiar **rectangularity**: a set of pairs equals the product (or the interface-compatible join) of its projections. Cascade's release proves rectangularity, but never names `E`, `R`, or the general index type.

## 2. Map from the card to release 1.0.1

The evidence keys used below are:

* **F**: proved here, in `ce22/ReleaseBridges.lean` (lean_check passes).
* **S**: proved by the architect's `lean_snippet`; the snippet was not saved.
* **Rd**: read from the release source.
* **A**: argued.

| Card item | In release 1.0.1? | Where, in what form | Evidence | First step that does not transfer |
|---|---|---|---|---|
| `E`, `R` themselves | **No** general definition | `Cascade.Decomposition.marginalProduct` is `R∘E` for `(fst, snd)` on lists. `Cascade.Abstraction.marginals` is a Bool-only duplicate of it. `JoinTree.RelTree.FullJoin` is `R(e)` for restrictions to tree schemas. In `Sufficiency.upper_attained` the witness `{m ∈ D | α m ∈ S}` is `R(e)` with one description. | Rd / A | Every one of these is two-coordinate, single-description or schema-specific. None has an arbitrary index type with dependent `L i` and a carrier. |
| `gc` (relative to `S`) | **Yes, as an instance** | `Organization.Incidence.img_gc` (`exImg ⊣ allPre`) for the incidence `I x ⟨i,l⟩ :≡ x ∈ S ∧ r i x = l`, combined with `exImg I A = Σ E(A)` and `R e = S ∩ allPre I (Σ e)` | **F** (`gc_from_release`, `exImg_eq`, `R_eq_inter_allPre`) | `allPre` alone gives `R e ∪ Sᶜ`. You have to intersect with `S`, and the left side only matches for `A ⊆ S`. |
| `galoisConnection_univ` | **Yes, in Mathlib** | The product over `i` of `Set.image_subset_iff` | **F** (`gc_univ_mathlib`) | — |
| `E_R_le`, `le_R_E`, `R_E_R`, `E_R_E` | **No** as statements | They follow formally from `img_gc` through the bridge, but the release states none of them. `Decomposition.subset_marginalProduct` is the unit `A ⊆ R(E A)` for lists and two coordinates. | Rd | `E∘R∘E = E` (which says a lost correlation never shows up as an unrealizable report) is absent from the release. |
| `realize_iff` | **No** | Only sufficient conditions exist: `JoinTree.RelTree.projection_eq` (running intersection plus pairwise consistency gives `E(R e) = e` for tree schemas), `Decomposition.mem_proj_cartesian` (nonempty factors) and `Sufficiency.upper_attained` (one description: `e ⊆ α''D`) | Rd / S | These are sufficient conditions, not the iff. |
| Recovery `R(E A) = A`, two side projections on the interface-matched carrier | **Yes** | `Cascade.Assembly.irect_iff`: `IRect ι κ Γ ↔ Γ = join (fst''Γ) (snd''Γ) (ι·=κ·)` | **F** (`R_E_proj`, `recovery_iff_irect`) | Two descriptions only, and the carrier must be `{ι x = κ y}`. |
| Recovery with carrier all pairs | **Yes** | `Cascade.Assembly.rect_iff_product` | **F** (`recovery_univ_iff_rect`) | Two descriptions only. |
| `amalg_iff_closed` (Amalg is recovery of the realized pairs) | **Yes, after a bridge** | `Cascade.Assembly.Amalg` with `irect_iff` | **F** (`amalg_iff_irect_img`, `amalg_iff_recovery`) | — |
| Field locality ⇔ recovery | **Yes, after a bridge** | `Cascade.Assembly.fieldEq_iff_amalg` | **F** (`fieldEq_all_iff_recovery`) | This covers only the class "inside readout under evidence", not an arbitrary `v`. It is not `LocallySettled`. |
| `recon_eq_iff` / B002 exact cut (`image_eq_join_iff`) | **No** | `kgmk83rg` and `h2m89gmt` record the release's `irect_iff`. The three-way exact-cut statement exists only in experimental files (B002 `CutAbstract`, B026 `Recon`). | Rd | — |
| Separation (recovery of every family) | **No** | — | — | — |
| `LocallySettled` / `preserves_all_iff` | **No**, except the single-description case | `Cascade.Sufficiency.Recognizes D α e` (fibre-uniform on `D`) is `LocallySettled` with one description and a Prop-valued question. `cache_sound_iff` handles a general codomain but has no carrier. | A | The release has nothing for the real content: the **choice of settling description per case** when there are several descriptions. Also, `image_update_iff` is about restriction, not about `v''R(E A) = v''A`. |
| Joint-profile preservation | **Partly** (one description = the joint view) | `Cascade.Agreement.factors_iff`, `field_eq_of_image'` and `image_eq_iff_fields`. With the joint view `view obs` as the *single* description, `R(E A) = view⁻¹(view '' A)`. `field_eq_of_image'` then gives `Field (R(E A)) q = Field A q` for every agreement-invariant `q`. | S (architect ex.1) / A | (a) The codomain is the non-dependent `ι → α`. (b) There is no carrier. (c) It uses the **joint** image, while the card uses per-index images. (d) Only the ⇐ direction is stated. |
| Separate fields vs joint profile (`Rect`) | **Witnesses only** | `Cascade.Agreement.Separating.marginals_not_joint` (diag and anti have equal per-coordinate fields but different joint images). `Cascade.Family.pair_field_sub`, `pair_field_strict` and `pair_field_product`. `Decomposition.corr_unary_query` (a one-coordinate question is preserved by the marginal product) and `corr_cross_query` (the question `fst == snd` is lost). | Rd | These are examples, not the iff. |
| `Diag` / two-bit non-recovery | **Yes, as data** | `Cascade.Assembly.diag` and `Cascade.Agreement.Separating.diag`: two release declarations for the same set `{p | p.1 = p.2}`. `Decomposition.Wcorr` is the list form. | **F** (`diag_not_recovered`) | The card's own `Diag` uses 3 bits with windows `{0,1}`, `{1,2}`. The release's diag is the card's `Rect`/`y6zh5chg` carrier, not its `Diag`. |
| Local hull (`am6vc59s`), finite profile (`wgv9jfe5`), gluing (`wjq8zk5t`, `bvcst567`) | Outside this card's own Lean | The card cites these from experimental files (`RR18.LocalHull`, `IntegratedRecovery`, `B026.Factor`). The architect found no release form of the local hull. `JoinTree.projection_eq` is the release's gluing-on-trees theorem. | A | — |

### Two corrections that matter

**Correction to the architect.** The architect said that the card's `R` "is the Assembly join with K ≡ True". That has the relation backwards. `R_E_proj` (formal) shows that the Assembly join with `K = (ι x = κ y)` *is* `R` on the carrier `{ι x = κ y}`. So the card's carrier `S` is exactly what represents a compatibility relation. The Assembly join is an **instance** of `R`, not a generalization of it.

**Naming warning, for the formalizer and the archivist.** "Settled" already has two other meanings in the release:

* `Form.Pres`: settled existence.
* `Cascade.Approximation.settled_iff`: bounds that fix a field.

If `LocallySettled` is promoted under that name, it will collide with both.

## 3. Lean written here

**File:** `ce22-fbaf68 : ce22/ReleaseBridges.lean`, namespace `CE22.Bridges`. It imports `Mathlib`, `Cascade.Assembly` and `Organization.Incidence`. `E` and `R` are restated verbatim from `Research.B026.Recon` so that every link is to a release declaration.

**`lean_check` result:** ok, no errors, no warnings. Check `766557b6db1e407c9e13d8ca902b858d`, file sha256 `44189fbe…8db9`. Axioms are `propext`, `Classical.choice` and `Quot.sound`. The module has 41 declarations. There is no `sorry`.

| Declaration | Statement |
|---|---|
| `descInc S r` | The incidence `x ↦ ⟨i, l⟩` holding iff `x ∈ S ∧ r i x = l` |
| `sig e` | `{⟨i,l⟩ | l ∈ e i}` |
| `sig_le_iff` | `sig e ⊆ sig f ↔ ∀ i, e i ⊆ f i` |
| `exImg_eq` | For `A ⊆ S`: `exImg (descInc S r) A = sig (E r A)` |
| `R_eq_inter_allPre` | `R S r e = S ∩ allPre (descInc S r) (sig e)` |
| `gc_from_release` | The card's `gc`, **proved from `Organization.Incidence.img_gc`** |
| `gc_univ_mathlib` | `GaloisConnection (E r) (R univ r)` from `Set.image_subset_iff` |
| `R_E_proj` | `R (carrier ι κ) proj (E proj Γ) = Cascade.Assembly.join (fst''Γ) (snd''Γ) (ι·=κ·)` |
| `recovery_iff_irect` | Recovery `↔ Cascade.Assembly.IRect ι κ Γ` |
| `recovery_univ_iff_rect` | Recovery with carrier `univ` `↔ Cascade.Assembly.Rect Γ` |
| `amalg_iff_irect_img`, `amalg_iff_recovery` | `Amalg S ↔ IRect S.ι S.κ (img S) ↔ R(E img) = img` |
| `fieldEq_all_iff_recovery` | `(∀ i o, FieldEq S i o) ↔ R(E img) = img` |
| `diag_not_recovered` | `R univ proj (E proj Cascade.Assembly.diag) ≠ Cascade.Assembly.diag` |

`amalg_iff_recovery` reproves the card's `Research.B026.Recon.Assembly.amalg_iff_closed`, but the proof here goes through the **release's** `irect_iff`. The experimental file did not use `irect_iff`.

## 4. What the memory should record (for the archivist)

These are proposals only. Nothing was written to the memory, because the study forbids it.

1. **On `q5h377qr`: state the release relationship in the card itself.** Its version flag is `experimental`, but parts of it are formal on release declarations. Add a short section, "Release 1.0.1 forms", that says:
   * the `gc` is `Organization.Incidence.img_gc` for the description incidence;
   * two-description recovery is `Cascade.Assembly.irect_iff` (carrier `{ι = κ}`) and `rect_iff_product` (`univ`);
   * `Amalg` is recovery of the realized pairs;
   * `E∘R∘E = E`, `realize_iff`, `recon_eq_iff` and `LocallySettled` are **not** in the release.

   Cite `ce22/ReleaseBridges.lean` once it is published by whoever is entitled to publish it. This study forbids `workspace_publish`.
2. **New relation `q5h377qr` → `kgmk83rg`**, of kind *specializes* (or *generalizes* read from `q5h377qr`). Note: "recovery for the two side projections on `{ι x = κ y}` is `IRect` (`irect_iff`); with one-point interface it is `rect_iff_product`; formal, `CE22.Bridges.recovery_iff_irect`, `recovery_univ_iff_rect`." `kgmk83rg` is the release-current card that carries the concept "adopted recovery". At present `q5h377qr` reaches it only through `h2m89gmt`.
3. **New relation `q5h377qr` → `sx9vtkb3`** (the card on the two Galois connections of a relation; it cites `img_gc`). Note: "`gc` is `img_gc` for the incidence `x ∼ (i, r i x)` restricted to `S`; formal, `CE22.Bridges.gc_from_release`." No card currently links the two Galois connections.
4. **Cards to create or link for the release forms the memory does not cite.** No record cites these declarations at all: `Cascade.Decomposition.marginalProduct`, `Cascade.Agreement.field_eq_of_image'`, `Cascade.Sufficiency.*`. Proposed links:
   * `Cascade.Agreement`: the one-description (joint-view) case of `R∘E` and of joint-profile preservation (⇐ direction, `S = univ`, non-dependent codomain).
   * `Cascade.Decomposition.marginalProduct` and `Cascade.Abstraction.marginals`: a duplicated list-level `R∘E` for two coordinates; `corr_cross_query` is `Rect`-style loss.
   * `Cascade.Sufficiency.upper_attained` / `Recognizes`: the one-description cases of realization and of `LocallySettled`.
   * `Cascade.JoinTree.RelTree.projection_eq` (module `Cascade.Assembly.JoinTree`; name as reported by the architect, not re-inspected by me): a sufficient condition for realization on acyclic schemas. This link belongs on the gluing cards `wjq8zk5t`/`bvcst567` rather than on this one.
5. **A note about duplicates in the release** (useful to whoever reorganizes the release):
   * `Cascade.Assembly.diag` and `Cascade.Agreement.Separating.diag` define the same set.
   * `Decomposition.marginalProduct` and `Abstraction.marginals` define the same operation.
6. **A wording point on `q5h377qr` §3.** The `Rect` there and the release's `Rect` are different objects. The card's `Research.B026.AnswerPreservation.Rect` is a namespace of examples. `Cascade.Assembly.Rect` is the rectangularity predicate. The card's `Rect` example is the case where `Cascade.Assembly.Rect` **fails** for `{x₀ = x₁}` (`diag_not_recovered`). The card should say so, so that readers do not conflate them.
7. **Do not mark `q5h377qr` as "in the release".** The general theory (§1 beyond `gc`, §3 entirely) is not there.

## 5. What would need Lean work (for the formalizer)

Each item gives a precise statement and a suggested route. The first is the main item; the others extend or support it.

**L1 — Promote the general pair.** This is the main item. Put a release module (for example `Cascade.Reconstruction`) with:

* `E`, `R` (dependent `L : ι → Type`, carrier `S`);
* `gc` (the proof can be `gc_from_release` or the direct 4-line proof);
* `E_R_le`, `le_R_E`, `R_E_R`, `E_R_E`, `realize_iff`, `recon_eq_iff`;
* `separates_iff`: `Set.InjOn`-style, `(∀ A B ⊆ S, E A = E B → A = B) ↔ ∀ A ⊆ S, R (E A) = A`. This is stated as elementary in the card's §4 but is not formal anywhere I saw.

The `recon_eq_iff` proof in `Research.B026.Recon` transfers verbatim.

**L2 — Release instances as corollaries.** Move `R_E_proj`, `recovery_iff_irect`, `recovery_univ_iff_rect`, `amalg_iff_recovery` and `fieldEq_all_iff_recovery` from `ce22/ReleaseBridges.lean`. Then add the exact-cut theorem as `image_eq_join_iff` (it is `image_eq_join_iff'` in Recon, proved from `recon_eq_iff`). This brings B002's T1 into the release.

**L3 — Preservation.** Move `LocallySettled`, `preserves_all_iff(_eq)`, `profile_preserves_all_iff` and `each_preserves_all_iff`, with the `Rect` and `Diag` examples, from `Research.B026.AnswerPreservation`. The proofs there use `choose` over `ι` (`Classical.choice`) and need no new ideas.

**L4 — Bridge to `Cascade.Agreement`** (this is not proved anywhere).

* **Statement.** For `obs : ι → M → α` and `A : Set M`, with the single description `view obs`:
  * `R univ (fun _ : Unit => view obs) (E _ A) = view obs ⁻¹' (view obs '' A)`;
  * `(∀ A, Field (R … (E … A)) q = Field A q) ↔ ∀ m m', Agree obs m m' → q m = q m'`.
* **Route.** The right-to-left direction is `field_eq_of_image'` composed with the first equation. Left to right is `preserves_all_iff` with one description, which reduces to `Recognizes`/`factors_iff`.
* **Why it matters.** It places `Agreement` as the one-description, joint-view corner of the card.

**L5 — Joint image versus per-index images.**

* **Statement.** With descriptions `obs i` (per index), `view obs '' R(E A) ⊇ view obs '' A`, and equality holds for all `A` iff `LocallySettled` holds for `view obs`, which is `profile_preserves_all_iff` with `w = obs`. `Agreement.Separating.marginals_not_joint` is then an instance of `Rect.joint_profile_lost`.
* **Route.** Use `profile_preserves_all_iff`.

**L6 — Lists (optional).** `marginalProduct W` has the same members as `R univ proj (E proj {p | p ∈ W})`. Then `subset_marginalProduct` becomes `le_R_E` and `corr_cross_query` becomes a list instance of joint loss. This is a cheap `mem_lprod` / `List.mem_map` argument.

**L7 — The card's own open items** (unchanged by this study):

* a Lean instance of view-relativity: one `v` is `LocallySettled`, another is not, under the same `r`;
* a Lean link from `IntegratedRecovery.finite_closure_criterion` to recovery for finite-restriction descriptions.

## 6. For an investigator who wants to use this mathematics

**Smallest sound entry today (release only).**

* For two parts with an interface, use `Cascade.Assembly.irect_iff` / `rect_iff_product` (recovery), and `fieldEq_iff_amalg` / `field_of_amalg` (field computation from parts).
* For a single joint view, use `Cascade.Agreement.field_eq_of_image'`.
* For one coarse description, use `Cascade.Sufficiency` (`upper_attained`, `Recognizes`).

**For more than two descriptions, or for deciding which questions survive.** You need the experimental files: `Research/B026/Recon.lean` at `07ea2371…` and `Research/B026/AnswerPreservation.lean` at `88dc060a…`. Alternatively, restate `E`/`R` as in `ce22/ReleaseBridges.lean`; the definitions are two lines.

**What you must carry yourself.**

* **The carrier `S`.** It is how you encode any compatibility constraint. Interface matching is `S = {ι x = κ y}`.
* **Your descriptions' codomains.**
* **The `LocallySettled` check for your question.** No release theorem supplies it.

**Pitfalls.**

* A report extracted from a real family is always realizable (`E∘R∘E = E`). So you cannot detect a lost correlation by checking the report's consistency.
* Preserving each question's field separately does **not** preserve their joint profile (the `Rect` example).

## 7. What I could not establish

* **The card's text at memory commit `36dbaafd`.** I had no tool that reads a card at a commit; I read revision `81f901d4…` (§0).
* **Mathlib.** It was not swept beyond the image–preimage adjunction. A Mathlib form of `recon_eq_iff` or `LocallySettled` (for example via `Setoid.ker`/`Function.Injective` lemmas on images) may exist.
* **Release modules read only at name or docstring level** (by the architect):
  * `Organization.Redescription/Joint`, `WithoutSection`
  * `Organization.Lift`, `PerspectiveCells`, `Integrated(+Laws)`
  * `Form/Glue`, `Form/OpenGlue/Local`
  * most of `JoinTree`, `Decomposition`, `Relational`

  A further instance could hide there.
* **Two unsaved architect snippets.** The joint-view preservation snippet and the one-description realization snippet were checked by `lean_snippet` and not saved. They are marked `formal-architect-snippet` in `structure.json`; I did not re-run them.
* **Independent review.** No critic review and no case-bank draws were made. Everything here is provisional under the guidance's conclusions rule.
