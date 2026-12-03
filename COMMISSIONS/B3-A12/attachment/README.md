# B3-A12 · Where state attaches — a first return

[Commission](../README.md) · [Phase A advice](../../../GUIDANCE/PHASE_A.md) · [Verification](../VERIFICATION.md)

Provisional Phase A work on N-r2. Nothing here is adopted.

## The idea in one picture

The commission asks what it means to attribute a state to an organized bearer, and whether state belongs to the bearer, to an organization of it, or to a relationship carrying both. This return makes the first two precise and measures the gap between them. The gap turns out to be a familiar mathematical object: a **sheaf condition** over the organizations of the bearer.

```
   bearer-level attribution G  ⊆  complete conditions  ∀ p, V p
              │
              │ restrict to each organization U  (familyOf)
              ▼
   organization-level attribution  e U ⊆ local conditions on U,   for U in a cover C

   separation:  does e determine G?          gluing:  is a given e induced by some G?
```

Every attribution to the bearer induces one at each organization by restriction. The two directions back are the halves of the sheaf condition, and each fails for an instructive reason.

## What became clear

### 1. There is a canonical bearer-level reading, and it may be empty

For any organization-level attribution `e`, the conditions of the bearer whose every restriction is attributed form a greatest candidate, `canon C e`. A family is induced by *some* bearer-level attribution exactly when the canonical candidate induces it (`realizable_iff_canon`). So the question "is there a bearer-level state behind these organization-level states?" has one test, not a search.

### 2. Two organizations always glue; three in a cycle need not

If two organizations agree on their overlap, their attributions always come from a bearer-level one (`glue_two`). This is Book II's interface assembly restated as gluing.

Three organizations need not glue. Take three constituents and the three pair-organizations, each attributing "my two members differ" over Booleans. Every overlap agrees (`Triangle.compatible`), yet no condition of the bearer satisfies all three (`Triangle.not_realizable`). The Boolean core is N-r2's own `CyclicMarginals.cyclic`, which the proof reuses. This is the possibilistic form of Abramsky–Brandenburger contextuality. The boundary between gluing and non-gluing is the boundary studied for acyclic hypergraphs (Vorob'ev 1962) and acyclic database schemes (Beeri–Fagin–Maier–Yannakakis 1983).

The consequence for attachment is that **organization-level state is strictly more expressive than bearer-level state** whenever organizations overlap cyclically. Whether that extra expressiveness is welcome depends on a reading the mathematics cannot supply:

| If the organizations are… | then a compatible family with no bearer-level realisation is… |
| --- | --- |
| simultaneous descriptions of one bearer at one time (intended and observed; several inspectors) | an **inconsistency** to be located |
| different occasions, regimes or measurement contexts | possibly a **coherent attribution with no bearer-level state** |

A relationship-carrying attachment would record exactly this choice.

### 3. Withdrawal decides whether the bearer has a state

In the triangle, withdrawing any one organization's attribution restores a bearer-level realisation (`Triangle.withdraw_restores`). The minimal withdrawals are the single organizations, which are the diagnoses of consistency-based diagnosis (Reiter 1987). So whether the bearer has an attributable state depends on which attributions inquiry currently accepts. That bears directly on Will's question whether withdrawal is a Book I issue. Here withdrawal is not bookkeeping layered on top of state: it changes whether there is a bearer-level state at all.

### 4. Separation needs a whole-level organization

If every constituent can vary, organization-level attributions determine **every** bearer-level attribution exactly when some organization in the cover is the whole bearer (`separates_all_iff`). Without a whole-level organization, two attributions that differ only in a correlation spread across organizations look the same at every organization. This makes Will's whole-level hypothesis precise in one direction: a whole-level fact over and above the constituents is precisely what no proper organization can see. The result says nothing about whether such facts exist for a given subject. It says what an attachment must include if they do.

### 5. Beck–Chevalley is already in Book II

Will asked whether we see Beck–Chevalley conditions. We do, and Book II already proves one under another name.

Possibilities along a map can be *reindexed* (preimage) or *hidden* (image, existential quantification). For a commuting square, Beck–Chevalley asks that hiding after reindexing equal reindexing after hiding. For possibility sets this holds exactly when the square is a weak pullback (`bc_iff_weakPullback`, the classical characterisation). N-r2's `PreSurgery` is such a square over an admitted family. Its relative Beck–Chevalley condition is **equivalent to N-r2's amalgamation** (`bc_iff_amalg`), and so to Book II's field locality for every inside and outside evidence (`bc_iff_fieldEq`, through N-r2's own `fieldEq_iff_amalg`). With nothing shared at the interface, the condition is rectangularity (`bc_point_iff_rect`).

For state, the reading is that **Beck–Chevalley failure is the channel of inference about unseen state.** In the P-trap example, the seal is hidden and the smell is observed, and a supplied law correlates them. The square fails Beck–Chevalley (`Trap.trap_bc_fails`), and that failure is the inference "no smell ⇒ seal intact" (`Trap.no_smell_full`). Hiding first loses it (`Trap.hide_first_loses`). Passive, unobservable state is inferable exactly where hiding and conditioning fail to commute.

### 6. Boolean readings "as intended for this state of the whole" relocate the whole-level content

Will proposed reading each heterogeneous part through a Boolean question: is it in the condition intended for this state of the whole? A *mode reading* gives such a Boolean per part for each whole mode. It *represents* a whole criterion when a condition is accepted exactly if, for some mode, every part reads as intended.

- The reduction **always exists** (`represents_points`), so heterogeneous vocabularies (on/off, maintained/unmaintained, full/empty) are fully absorbed into Boolean readings.
- A representation is exactly a **cover of the criterion by boxes**, one per mode (`represents_iff_boxes`). The least number of modes is the box-cover number. In the two-part case that is the rectangle-cover number from communication complexity (Yao 1979; Kushilevitz–Nisan 1997).
- **One mode suffices exactly for a box** (`represents_unit_iff`). A box is exactly a criterion that attachment to the separate parts already determines (`box_iff_closed`), which ties this section back to section 4.
- **Matched criteria need a mode per shared value** (`matched_modes_injective`). "Both parts in the same setting" over `X` needs at least `|X|` modes. With three settings, two modes cannot work (`matched_three_not_two`).

So the proposal is sound, and its residue is a whole-level coordinate: the mode. That coordinate is state attributed to the *whole organization*. It is trivial for "everything as intended", ranges over which parts may be out for tolerance criteria ("k of n"), and must carry the shared target for matched and feedback criteria.

## Assumptions that do real work

- **Constituents are fixed and identified.** Every result here holds a set `P` of constituents fixed across organizations. Replacement, merge/split and re-identification (A03, A07) change `P` itself, and the return does not touch them.
- **Organizations are subsets of constituents.** Ports, directed reach, hierarchy and blob nesting are not represented. A cover is a flat family. Book II's richer organizations are a reason to expect more structure, not less.
- **Attributions are possibility sets.** The possibilistic sheaf condition is weaker than probabilistic or quantitative ones; Abramsky–Brandenburger distinguish these levels. Graded or weighted attributions (A09's error bounds) would need the stronger forms.
- **Time is absent.** The cover is synchronic. The same mathematics applies to overlapping time windows, which is the bridge to recurrence below, but it is not built here.
- **Values per part are given types.** Choosing `V p` is itself supply (C01). Results are relative to it.

## Rivals still standing

The carrier-plus-views architecture from A11 is the bearer-level attachment here, and the results say when it is equivalent to the organization-level one. They do not refute it. Where gluing holds and a whole-level organization is present, the two accounts carry the same information. The difference is which one fails gracefully: bearer-level attachment cannot express a contextual family, and organization-level attachment cannot by itself say whether such a family is an error.

A dependent or relational presentation (state on pairs of organization and local condition, a Grothendieck construction) is the natural third candidate. It has not been built. The result in section 2 is the strongest argument for building it.

## Questions this opens

- **Acyclicity for state.** Does Vorob'ev's theorem (pairwise consistency suffices exactly for acyclic covers) transfer to Book II organizations with interfaces? The two-organization case is proved here. A general running-intersection theorem is the natural next Lean target.
- **Cyclicity in time.** On overlapping time windows, "toggle every step" around a cycle of odd length is the triangle: no Boolean state realises it, while three values do. That suggests recurrence questions (on/off/on versus three-phase cycles) are colouring questions on the cover of time. Will's cyclicity question can be posed exactly here.
- **Locating inconsistency.** The withdrawal result points to minimal conflicts and diagnoses (hitting sets) as the shape of revision when intended and observed organizations disagree. That connects E02 withdrawal, E07 dependence and intended/observed attribution.
- **Box-cover number as a measure of whole-level state.** Is the least number of modes stable under the presentation changes of B02, and how does it interact with A10/A11's operation-relative retention?
- **Affine logic.** Not examined in this return. The withdrawal result suggests a place to look: support that is copied (contraction) versus used once behaves differently when an organization's attribution is withdrawn.

## Lean

| Module | Content | Declarations |
| --- | --- | --- |
| [`Hiding.lean`](Hiding.lean) | Beck–Chevalley ⇔ weak pullback; relative BC ⇔ N-r2 amalgamation ⇔ field locality; point interface ⇔ rectangularity; P-trap | 14 |
| [`Attachment.lean`](Attachment.lean) | Canonical bearer reading; compatibility; two-organization gluing; the contextual triangle; withdrawal restores realisation; separation ⇔ whole-level organization | 60 |
| [`Modes.lean`](Modes.lean) | Whole-relative Boolean readings; boxes; one mode ⇔ box ⇔ part-determined; matched criteria lower bound | 15 |

All three elaborate against locked N-r2 with the standard three axioms and no `sorry`. See [VERIFICATION.md](../VERIFICATION.md) for the run and its limits.

## What was not done

No case-bank draws were made. The protected store was not opened in this session, so the comparison of these constructions with original records remains open. Historical preparation Lean was not replayed. The Harel, control-theory and A07/A08/A10 operation constructions were read through the register, not re-examined in source.
