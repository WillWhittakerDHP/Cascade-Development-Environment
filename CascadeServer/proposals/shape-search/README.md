# CE-16 Tier 1 shape search: blind evaluation record

Build `1.0.1+lean4.36.0-1657eb89fad5eb75`, served reference index of 2026-12-07T20:33:22Z (23,580 declarations).

## What was reviewed

We took the shape groups of Cascade theorems after the brief's filters: at least 20 tokens, at least 2 modules, at most 12 members, generated lemmas excluded. Before review that was **148 groups with 404 members**, 10 of them exact duplicates. We added three known-unrelated pairs as negative controls: R054, R071 and R115. The 151 items were shuffled with seed 16016 and numbered R001–R151, and `review_key.json` records which item is which. The packets (`packet_1..4.json`) show only the members' names, modules, statements and docstring openings. They contain no shapes, no "known" flags and none of the probe's examples or verdicts.

The archivist and a critic each worked through the packets alone. Neither saw the other's verdicts: the critic's transcript shows it read only the four packets and live declarations. Each gave every item one of SAME / PARALLEL / COINCIDENCE, said whether it is a defensible consolidation or refactoring candidate, and gave a confidence. Their verdicts are in `verdicts_archivist.txt` and `verdicts_critic.txt`, and `unblind.py` recomputes the counts below.

## Known before review

`baseline.txt` and `groups_known.json` were written at 03:16:49Z and 03:17:26Z. The packets were written at 03:17:11Z and the reviews followed. For each group we looked up its members in research memory with `research_search`. In 5 groups the members are cited together on a card. In **21 groups** they are mentioned together on a card. We counted those 21 as already recognized.

## Results

| | Archivist | Critic | Both |
|---|---|---|---|
| SAME / PARALLEL / COINCIDENCE (of 148) | 15 / 104 / 29 | 15 / 99 / 34 | — |
| defensible candidates | 113 | 110 | — |
| **of which not previously recognized** | **97 / 148 = 66%** | **95 / 148 = 64%** | **95 / 148 = 64%** |
| controls judged COINCIDENCE | 3 / 3 | 3 / 3 | — |

The two reviewers disagreed on 5 of 148 verdicts. In each case the archivist said PARALLEL and the critic COINCIDENCE: R001, R036, R107, R142 and R151.

**Threshold.** The brief requires at least 1/4 of reviewed groups to yield a previously unrecognized, defensible candidate. Both reviewers clear that. **Automatic leads are retained.**

**What is on the commission's record (correction, 10 December 2026, at close).** Only one blind review is filed under CE-16: critic-1's return `001-critic-1-ce16-critic1-blind-review`. archivist-1 filed no return. `verdicts_archivist.txt` was transcribed from the archivist's final message to the lead. It is kept here as working evidence, but it is not a filed review, so the precision test rests on **one reviewer on record**. The decision still stands on that review alone: the critic's verdicts give 95 / 148 = 64% previously unrecognized, defensible candidates, against a threshold of 25%. Still, the brief asked for an archivist **and** a critic, and the second independent review is not on record. Two remedies exist. Automatic leads can be switched off with `CASCADE_SHAPE_LEADS=0` until a second review is filed. Alternatively, a later commission can run a fresh blind archivist review from the packets and `review_key.json` here. The archivist column in the table above and the five disagreements come from that unfiled transcription.

## Caveats

- **The yield comes in families.** Each group counts once, but the candidates fall into a few refactors. By the critic's notes, the 95 groups split as follows:
  - 33: the `Combined.Public` T-view copies `Ops` (`ClassT` and `es2T`).
  - 24: twin developments in `Form.JointPotential` and `Form.JointSlots` over two strata.
  - 11: verbatim duplicates. These include `corefA` and `corefIn` (identical bodies, checked), and helpers repeated across `Examples.Supplied` and `Examples.SuppliedLanding`.
  - 7: `Standin` candidates mirroring the union and presence routes.
  - 5: `Input` and `Reference.InputA` compile lemmas.
  - 3: repeated structure fields, fixable with `extends`.
  - 2: the edge-sublist chain.
  - 10: other.
- **One family was already recognized.** `Input`/`InputA` is recognized in card fr7aqp5t, which cites different declarations from these groups, so the baseline missed it. Excluding it leaves **90 / 148 = 61%**.
- **Even a family-level reading passes.** If the T-view and stratum families each counted as a single candidate, about 30 or more distinct candidates would remain against roughly 90 distinct items, which is still over a quarter.
- **The dossier block stays short.** It shows at most 5 leads, and a lead whose mates the card already cites is dropped.
- **The generated-lemma filter had a gap.** Both reviewers flagged R056 and R068 as generated `brecOn` equations. The filter now excludes `.brecOn.go/.eq*`, `.binductionOn` and per-constructor `.elim` (commit f55e796). After that change there are **146 groups with 390 members**, and the counts above are unchanged with that denominator: 95 / 146 = 65%.
- **Some groups are deliberate.** R050 is a re-derivation check and R061 holds Audit negative controls. Both reviewers marked them SAME but not candidates.

## Replay: relation functionality

The twelve-declaration example is item R151. It contains 11 `Cascade.Answer.*Correct_functional` declarations plus `DescriptionCount.exact_functional`, and their shared shape is `∀ (V1 : C1) (V2 V3 : C2), C3 V1 V2 → C3 V1 V3 → V2 = V3`. Both `match="shape"` and the statement query recover all 12. The reviewers split on it. The archivist called it PARALLEL. The critic called it COINCIDENCE: these are per-setting obligations of the route framework, so a shared lemma would be cosmetic.

## Definitions

Definition shapes are only signatures, because the index holds types, not bodies. Before the filter fix there were 88 definition groups (313 members), 24 of which were bare signatures, and the largest were generated `.elim` and `brecOn.go` declarations. After the fix there are 44 groups (140 members), 19 of them exact. **Matching definitions by shape is mostly noise at Tier 1, so we should not promise definition matches to the lexicographer.** Comparing bodies needs Tier 2 unfolding.

## Cost

- Loading the index: 0.45 s.
- Building theorem shapes: 2.3 s, with a 2.8 MB allocation peak.
- Gateway cache for theorems and definitions together: 12,207 declarations and 7,022 shapes, built in 3.95 s, holding 4.4 MB, with 0.26 ms per lookup. The cache is warmed at startup.
