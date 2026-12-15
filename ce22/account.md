# Box covers recorded more than once: the unlinked restatements of memory card cy559xr7

CE-22. Build: 1.0.1+lean4.36.0-1657eb89fad5eb75. Memory head read: 3c0705edd3520986a7e7eb814bee5449e628dbbd. Workspace `ce22-46687a`, files under `ce22/`.

**About `structure.json`.** Schema `ce22.correspondence/1`. It has these parts:
- `seed`: the card and its sections, each with its claim and grade.
- `cards`: id → title, kind, grade, version and Lean declarations.
- `correspondences`: one entry per (card, seed section), with:
  - `type`: `identical`, `special_case`, `generalization`, `variant`, `dual`, `converse`, `qualification` or `instance`;
  - `dictionary`: how notation translates;
  - `evidence`: `formal-both-sides`, `formal-via-ce22-bridge` or `argued`;
  - `existing_link`: none, or the indirect path;
  - `recommended_relation`: a verb and a note for the archivist.
- `bridge`: my Lean, with its check result.
- `open`: what remains open.

Every id in it is a CascadeResearch card key.

---

## 0. The seed in one paragraph (for the teacher)

Take parts p with value sets V p, and a set Cr of *accepted* whole conditions g (one value per part). A **mode representation** offers a list of "modes" m. For each mode and part it gives a test R m p on that part's value. A condition is accepted exactly when some single mode passes every part's test: g ∈ Cr ↔ ∃ m, ∀ p, R m p (g p). Each mode carves out a **box** ∏ₚ {v | R m p v}, so a representation is the same thing as writing Cr as a union of boxes (§1). One mode is enough exactly when Cr is itself a box. That means Cr is determined by what each part separately can take (§2).

The criterion "the two parts are equal" (the diagonal of X × X) needs one mode per value of X. A box inside the diagonal has at most one point, and the value itself serves as the mode, so the least number of modes is |X| (§3). The criterion "at least k of n bits are on" needs C(n,k) modes (§4, argued). The count depends on how the whole is cut into parts (§5, argued).

For two parts, the box-cover number is the rectangle-cover number of the 0/1 matrix. In the literature this is the Boolean (Schein) rank, and its logarithm is nondeterministic communication complexity.

## 1. Findings: what the memory says twice without knowing it

None of the cards below has any relation, in either direction, to cy559xr7. I checked this with `research_partners` (seed cy559xr7, min_shared 1) and with the seed's own relation list. The archivist's `research_between` runs (CE-22/archivist-1) found that every indirect path is two `relates` steps, through am6vc59s, e24v8w23, df25qa4g or k7b2axyg. In the typed view (relations other than `relates`), cy559xr7 has no neighbours at all. The cards are ordered by strength.

### A. akn89d8z: the same theorem as §1, for two parts, already checked on 1.0.1

- **Statement there.** The section "Witness capacity as rectangle cover" of akn89d8z says: a constituent i carrying A_i ⊆ A and B_i ⊆ B realizes the pairs A_i × B_i. An exact relation R ⊆ A × B is realized by k constituents iff R is the union of at most k rectangles contained in R (`Research.PatternLadder.realizable_iff_rectCover`). In the exclusive case (|A_i|, |B_i| ≤ 1), R is realizable iff |R| ≤ k (`Research.PatternLadder.exclusive_realizable_iff`). The card also cites Boolean rank (Kim 1982; NP-hardness, Orlin 1977).
- **Correspondence: identical, for parts = Bool.**

  | akn89d8z | cy559xr7 |
  |---|---|
  | constituent i | mode m |
  | A_i | {v \| R m false v} |
  | B_i | {v \| R m true v} |
  | k | \|Mode\| (Mode = Fin k) |
  | "union of rectangles contained in R" | `represents_iff_boxes` |
  | unused constituents carrying ∅ | empty boxes |
  | exclusive case | representations whose boxes are points (`represents_points`) |

  The containment clause "rectangles contained in R" is automatic: every box of an exact union lies in R. My bridge checks this (`CE22.rect_subset`, `CE22.realized_iff_represents`).
- **Why it matters.**
  - akn89d8z's Lean was elaborated on 1.0.1+lean4.36.0 at exp:ff6bb098, with axioms propext, Classical.choice and Quot.sound only.
  - cy559xr7's own Lean was never re-elaborated on 1.0.1; its first Open item says so.
  - So the two-part case of the seed's §1 already has a 1.0.1-checked witness in the memory, and the seed does not know it.
  - In the other direction, akn89d8z does not know that its rectangle-cover number is the seed's mode number, nor that the diagonal shows the exclusive case is forced (§3).
- **Existing link.** Indirect only: e24v8w23 relates to both cards, and the note on its arc to akn89d8z is "realizable_iff_rectCover".

### B. mq28rkmj, section "Which laws are allowability constraints": the same theorem as §2, with bearers as parts

- **Statement there.** A law L is *Separable* when ∃ A : β → Set, ∀ c, L c ↔ ∀ b, sig c b ∈ A b. Separable ⇔ the models form a box ⇔ closed under bearerwise mixing (`Organization.SeparableLaws.separable_iff_mixing`, `sigMap_image_eq_pi`, exp:de2f238f). The card adds that this equals the singleton-window local hull (am6vc59s). Coupling laws are not Separable: `Critic.exLaw_not_separable_general`, and `atMostOneLaw_not_separable` with two bearers.
- **Correspondence: identical to §2** (`represents_unit_iff` with `box_iff_closed`).

  | mq28rkmj | cy559xr7 |
  |---|---|
  | bearers b | parts p |
  | signatures sig c b | values g p |
  | per-bearer allowed set A b | the single mode's test R () p |
  | Separable | a Unit-moded representation |
  | "box" | `IsBox` |
  | mixing closure | `box_iff_closed` |

  The two cards also make the same hull reading, independently.
- **What each adds.** ExLaw ("some bearer is in class x") and AtMostOne are two more criteria with no one-mode representation. They extend the seed's single example, the drain graph's isolation criterion (wtv4j5cc).
- **Existing link.** Through am6vc59s only.

### C. axp6q42f §2: §2 for two parts, plus a formal version of the seed's argued hull reading

- **Statement there.** On a product with L = univ, a service splits into per-component duties iff G is a rectangle (`Duty.product_separable_iff_rect`), iff G is closed under mixing (`Duty.product_separable_iff_mixing`). More generally, `separable_iff` holds with hull2 = am6vc59s's two-window local hull (`Duty.Bridges.hull2_eq_H`, `separable_iff_relLocal`).
- **Correspondence: special case of §2 (parts = 2).**

  | axp6q42f | cy559xr7 |
  |---|---|
  | exact pair (SA, SB) | a one-mode reading |
  | canonical pair of projection images (`canonical_exact`, `canonical_least`) | canon (singles) (familyOf Cr) |

- **Correction to the seed.** The seed's §2 says "No declaration links B3A12.Modes to RR18.LocalHull". That is literally true, but `Duty.Bridges.hull2_eq_H` is a declaration linking two-part splitting to `RR18.LocalHull.H`. So the seed's argued hull reading has a formal two-part instance in the memory.
- **What it adds.** `conjAccepted_eq_iff` and `Example.rect_not_conjAccepted` show something §2 does not: conjoining each part's weakest *individually sufficient* rule is strictly stronger than having a one-mode representation.
- **Existing link.** Through e24v8w23 (whose arc note is "product_separable_iff_rect") and through am6vc59s (axp6q42f depends_on it).

### D. qnkpv7m3 (one review stands): a variant of §2, through two-point mixing

- **Statement there.**
  - `mixClosed_iff_pi`: MixClosed S ↔ S = ∅ ∨ ∃ T, S = Set.pi univ T.
  - `detNeg_iff_prodHull` (finite, nonempty ι): `prodHull Γ` is the seed's `canon (singles) (familyOf Γ)`.
  - `Witness.diag_not_product`: the diagonal of Bool² is not a product.
- **Correspondence: variant of `box_iff_closed`.** There are two real differences, and a reader should keep both:
  1. **Emptiness.** In the seed, `IsBox Cr` means ∃ A, Cr = Set.pi univ A. When P is nonempty, ∅ is a box (take some A p = ∅). When P is empty, ∅ is *not* a box, because pi univ A = {the empty function}. qnkpv7m3 writes "∅ ∨ pi", and its §4 gives exactly the ι = Empty boundary. The two statements agree once this case is read correctly.
  2. **Finiteness.** qnkpv7m3's MixClosed is a *two-point* condition: mix two members coordinatewise. Its direction "mix-closed ⇒ contains the product hull" needs finite ι (induction on the differing coordinates). The seed's `box_iff_closed` closes under the whole canonical candidate at once and needs no finiteness. These are different closure conditions, and they coincide only for finite index sets. With infinitely many parts, a two-point-mix-closed set need not be a box: an example is the set of eventually-zero sequences in Bool^ℕ. This is consistent with mh3yy3cg's section "finite exclusion suffices, finite support fails".
- **What it adds.** The complement form, `marginalAdequate_iff_clause`: a question has a one-mode representation of its *negatives* iff it is a unary OR clause. Together with e2a4v8xa (dual, below), this is the seed's §2 applied to the complement.
- **Existing link.** None found within two steps.

### E. jpm9hqx8: §4's argument, restricted to principal boxes

- **Statement there.** The menu is H; W is accepted iff some s ∈ S has s ⊆ W. An exact submenu must contain every inclusion-minimal route (evaluate at W = r), and the minimal routes are exact.
- **Correspondence.** A route s is a mode whose box is the *principal* box {W | s ⊆ W}: "every coordinate in s is on, the rest free". So jpm9hqx8 is §4's lower bound, one mode per minimal accepted set, restricted to principal boxes.
- **Where the seed is stronger.** The seed's §4 claims the bound for *arbitrary* boxes: any box inside an upward-closed criterion that contains a minimal accepted set S has least element S. So no box covers two minimal sets.
- **Formal support from my bridge.** I proved the key lemma, `CE22.box_minimal_forces`. Let a box (any per-coordinate allowed sets) lie inside C and contain S, where S is minimal in C (accepted W ⊆ S implies W = S). Then every member of the box contains S. The proof takes the meet of S and W, which stays in the box coordinatewise.
- **For the formalizer.** The corollary "two distinct minimal sets cannot share a box", and from it binomial(n, k), still has to be stated in Lean; it is a few lines. §4 is then formal for arbitrary boxes, not only principal ones.
- **Existing link.** None found within two steps. jpm9hqx8 is fully disconnected from the seed's neighbourhood.

### F. n3tdcmj8: the singleton-box case of §1, checked on 1.0.1

- **Statement there.**
  - `IntegratedRecovery.realizesPairs_iff`: with at most one class per side at each leaf, R is realizable iff Pairs R ↪ L.
  - `allPairs_iff`: m·n ≤ k for the full relation.
  - Both have receipts on build 1.0.1+lean4.36.0-1657eb89.
- **Correspondence: special case of §1.** Leaves are modes, restricted to boxes that are points (or empty). The mode count is then |R|. The seed's §3 is the reason this restriction costs nothing on the diagonal: every box inside the diagonal is already a point (`CE22.diag_rect_subsingleton`). So the diagonal's least mode number |X| (`matched_modes_injective`, `matched_upper`) equals its exclusive realization number. `CE22.diag_injective` and `CE22.diag_upper` restate the seed's injection and upper bound in pair form.
- **Existing link.** Only through akn89d8z, which already calls n3tdcmj8 "the singleton-rectangle case".

### G. j52km5bk: the converse of §5's first bullet, on the Boolean cube

- **§5, first bullet (argued).** Coordinatewise bijections and reindexing take boxes to boxes, so they preserve the mode count.
- **j52km5bk (formal, RR18.HypercubeRecoding, 1.0.1+lean4.36.0).** On Fin n → Bool, the bijections that preserve *every* unary-conjunctive criterion (= every box, through `conj_iff_splits`) are *exactly* signed coordinate permutations.
- **Correspondence: converse (Boolean case).** No other recoding preserves boxes in general.
- **Its XOR example is §5's second bullet seen from the other side.** An XOR mixing makes parity unary, so the mode count of parity drops to 1. It is the same phenomenon as regrouping, which makes the equality diagonal one mode.
- **Existing link.** None to the seed. j52km5bk is not among the partners' shared neighbours.

### H. Weaker correspondences (instances, duals, qualification)

- **tdz2bzw3 §2** (`JointIdentification.Trials.twoTrial_imp_oneTrial_iff_rectangle`). "Every two-trial-explicable record is one-trial explicable" iff the joint image equals the product of its marginals. Through the release's `Cascade.Assembly.rect_iff_product`, this means the joint image has a one-mode representation (`CE22.unit_iff_product`). *Instance of §2.*
- **mh3yy3cg, section "Gluing closure"** (`B3A08.Grouping.conj_iff_splits`, `splits_two_iff_rect`). With the discrete grouping id, "unary-conjunctive" means closed under coordinatewise recombination. This is §2 with the closure stated as gluing. *Variant of §2.* It also has the infinite-coordinate boundary that matters for D.2 above.
- **e2a4v8xa** (`B3A05.Recovery.whole_not_unary_or`). The outdoor isolation criterion is not a unary OR. A unary OR is exactly a criterion whose *complement* is a box, i.e. a criterion whose complement has a one-mode representation. *Dual of §2.* (Its sibling wtv4j5cc, the unary-AND failure, is already related to the seed.)
- **zt8vvn8w** (argued, at the seed's own pin exp:63fcec7a). The square and the diagonal of Bool² have the same singleton projections, so closure "is a lossless reconstruction under the box promise … it does not prove that no other family explains those marginals". *Qualification of `box_iff_closed`.* It is not a counterexample: the diagonal is not a box. It is an orphaned companion of §2.
- **wjq8zk5t** (`Research.WindowGluing.coord_glue_iff_rectangle`) and **d79mgs2k** (`hull_least`: the marginal product is the least product containing the family). These are the hull side of §2. Both already reach the seed through am6vc59s. I list them for completeness, not as new links.

## 2. What the memory should record (for the archivist)

All relations go from the named card to cy559xr7, so each note can name the seed section. None of this was written in this trial.

| # | Relation | Note (proposed) |
|---|---|---|
| 1 | akn89d8z `relates` cy559xr7 | "`realizable_iff_rectCover` is §1 `represents_iff_boxes` with parts = Bool, constituent = mode, k = \|Mode\|; `exclusive_realizable_iff` is the point-box case. Checked on 1.0.1 (exp:ff6bb098), so the two-part §1 has a current proof. Bridge: CE-22 `ce22/Bridge.lean` `CE22.realized_iff_represents`." |
| 2 | mq28rkmj `relates` cy559xr7 | "Separable ⇔ box ⇔ bearerwise mixing (`separable_iff_mixing`) is §2 (`represents_unit_iff` + `box_iff_closed`) with parts = bearers; ExLaw and AtMostOne are further criteria with no one-mode representation." |
| 3 | axp6q42f `relates` cy559xr7 | "§2 `product_separable_iff_rect`/`_mixing` is §2 for two parts; `Duty.Bridges.hull2_eq_H` formally links two-part splitting to RR18.LocalHull, which §2 reports as unlinked; `conjAccepted_eq_iff` shows weakest-sufficient conjunction is strictly stronger than one mode." |
| 4 | qnkpv7m3 `relates` cy559xr7 | "`mixClosed_iff_pi` is `box_iff_closed` via two-point mixing; it agrees with IsBox up to the empty-index case (§4 of qnkpv7m3); the two closures coincide only for finite index; `marginalAdequate_iff_clause` is §2 on the complement." |
| 5 | jpm9hqx8 `relates` cy559xr7 | "Least exact submenu = minimal routes is §4's lower bound restricted to principal boxes; §4 claims it for all boxes (key lemma `CE22.box_minimal_forces`)." |
| 6 | n3tdcmj8 `relates` cy559xr7 | "Point-box (exclusive) case of §1; on the diagonal every box is a point, so §3's \|X\| is the exclusive count." |
| 7 | j52km5bk `relates` cy559xr7 | "Converse of §5 bullet 1 on the Boolean cube: the box-preserving bijections are exactly signed permutations; the XOR recoding is the parity analogue of §5's regrouping." |
| 8 | zt8vvn8w | Better *carried* into cy559xr7 §2 as a qualification (`carries`, part all, preserves as_stated). Otherwise `relates`: "closure is reconstruction under the box promise, not uniqueness of the family with given marginals". |
| 9 | tdz2bzw3, mh3yy3cg, e2a4v8xa | `relates`, with the one-line notes in §1.H above. Lower priority. |

**Revisions to cy559xr7 itself.**
- **§2.** Replace "No declaration links B3A12.Modes to RR18.LocalHull" with: "no declaration links B3A12.Modes itself; the two-part analogue is linked by `Duty.Bridges.hull2_eq_H` (axp6q42f) and asserted for bearers in mq28rkmj."
- **Open.** Note that a 1.0.1-checked proof of §1's two-part case exists (akn89d8z), and that the release's `Cascade.Assembly.Rect` and `rect_iff_product` give §2's two-part form in the adopted release (`CE22.unit_iff_rect`, `CE22.unit_iff_product`).
- **Concepts.** Add "separable law", "mix-closed", "Boolean rank", "biclique cover" and "minimal routes", so research_on finds the seed from these vocabularies. The duplication came about because each line of work named the object differently: constituents and patterns, duties, laws and bearers, negatives, routes, trials.

## 3. For the formalizer: results to state and prove

Statements are in the vocabulary of `ce22/Bridge.lean`.

1. **Two-part to dependent bridge.** For `V : Bool → Type` with `V false = A` and `V true = B`, `Represents R Cr` corresponds to `RepresentsPair` along `(A × B) ≃ ∀ b, V b`. With this, every pair result below becomes a corollary of the general definitions. Routine, but not done here.
2. **§4, formal.** If C is upward closed on `F → Prop`, S ≠ S' are both minimal in C, and `pi univ allow ⊆ C`, then S and S' are not both in `pi univ allow`. This follows from `CE22.box_minimal_forces`. Then, for finite F, the least |Mode| for the k-threshold is `Nat.choose n k`; principal boxes give the upper bound.
3. **Finite-index coincidence.** For finite nonempty ι, qnkpv7m3's `MixClosed S ∧ S ≠ ∅` ↔ the seed's `IsBox S ∧ S ≠ ∅`. A counterexample for ι = ℕ: the eventually-zero sequences in Bool^ℕ are mix-closed and nonempty but not a box.
4. **Re-elaboration.** Re-elaborate `B3A12.Modes` on 1.0.1 (the seed's Open item), then replace this file's restatements with imports.

## 4. For an investigator applying this

- **Count modes, then write the cover.** To know how many "ways of being in the intended condition" a whole has, count the least number of modes. Equivalently, find the least number of boxes, or for two parts the Boolean rank of the pass/fail matrix.
- **Easy upper bounds:**
  - |Cr|, with points as modes;
  - the number of distinct nonempty row pass-sets (seed, Connections);
  - the number of minimal accepted sets, for upward-closed criteria.
- **Lower bounds:** find a set of accepted conditions no two of which lie in a common box inside Cr. This is a fooling set; examples are the diagonal (§3) and the minimal sets (§4).
- **One mode suffices iff** Cr equals the product of its per-part projections. In the release that is `Cascade.Assembly.rect_iff_product`.
- **Fix the parts and the per-part tests before you count.** Regrouping parts or recoding values changes the count (§5, j52km5bk).
- **Hardness.** Computing the number exactly is NP-hard in general (Orlin, cited in akn89d8z, not formalized).

## 5. Lean written, and its check

`ce22-46687a : ce22/Bridge.lean` (sha256 070dba6d…2082). It imports Mathlib and `Cascade.Assembly` (release 1.0.1).

**Check result.** `lean_check` passed. Check id 6902e4167f54404bb5063b4300a98820, build 1.0.1+lean4.36.0-1657eb89fad5eb75, exit 0, no errors or warnings. The admission audit found 16 declarations, with axioms propext, Classical.choice and Quot.sound, and no sorryAx. An earlier submission failed: three `rw` errors in `box_minimal_forces`, fixed by adding a `show`.

| Declaration | What it states |
|---|---|
| `CE22.Represents`, `CE22.box`, `CE22.represents_iff_boxes` | the seed's §1, restated from the card and reproved |
| `CE22.RepresentsPair`, `CE22.representsPair_iff_rectUnion`, `CE22.realized_iff_represents`, `CE22.rect_subset` | the akn89d8z ↔ §1 dictionary |
| `CE22.representsPair_points` | points as modes |
| `CE22.unit_iff_rect`, `CE22.unit_iff_product` | one mode ↔ `Cascade.Assembly.Rect` ↔ product of the projections (release theorem `Cascade.Assembly.rect_iff_product`) |
| `CE22.diag`, `CE22.diag_injective`, `CE22.diag_upper`, `CE22.diag_rect_subsingleton` | §3 in pair form |
| `CE22.box_minimal_forces` | the §4 key lemma |

**Caveat on the restatements.** The seed's and akn89d8z's definitions are restated from the cards' text, not imported. Their experimental modules are not importable from a main-based workspace, and this trial forbids reading COMMISSIONS/. So "identical" in §1.A means identical to the statement as the card gives it, not a checked identity of compiled constants.

## 6. What I could not establish

- **No Lean identity of compiled constants.** None was checked between `B3A12.Modes.*` and `Research.PatternLadder.*`, `Duty.*`, `Organization.SeparableLaws.*` or `PartialClassification.Marginals.*`. All comparisons are of statements as the cards print them, plus my reproved restatements.
- **Archivist-only reading.** I read mq28rkmj's Lean names in its card text and did not inspect them.
- **§4 and §5 are still argued.** I proved only the key lemma of §4. The binomial count and the C(n,k) lower bound for arbitrary boxes are not formal.
- **Cards not opened.** Weaker leads from the archivist were not read by me: mte2q4s5, ypw2d7by, k7b4qheq, gbvvq3b4. The memory has 640 hits on "rectangle cover", so further restatements may exist under other vocabulary.
- **No independent case-bank draws and no critic review were run.** Per CLAUDE.md, every correspondence above is provisional until such review.
