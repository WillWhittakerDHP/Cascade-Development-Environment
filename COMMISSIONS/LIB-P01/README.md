# B3-A15 (LIB-P01) · Pilot bridge: partition refinement and bisimilarity, against Book I inquiry

**Commission number: B3-A15.** It was launched as `LIB-P01`, which the research memory's commission tools refuse. Library commissions are numbered as book commissions (Owner decision, 4 Dec 2026). This directory keeps its original name, because the library records pin file paths under it. The pilot's existing library and bank entries, with participant IDs like `LIB-P01 critic-1`, stay as they are; they belong to this commission.

**Commissioned by Will on December 4, 2026.** This is CascadeLibrary's first bridge. It tests the library's whole loop as well as the mathematics: source → extraction cards → companion formalization → independent fidelity review → bridge → build → assessment. Use the [Phase A guidance](../../GUIDANCE/PHASE_A.md) and the [library design](../../RESEARCH/library/CascadeLibrary_Registry_Design.md). Return one PR with the Lean, the library records it registered, an independent challenge, and the next question worth asking.

## The question

**Is refining an inquiry's partition until it is stable under transitions the same thing as bisimilarity—and what does Cascade's own account of inquiry gain or lose when compared with that construction?**

Three traditions arrive at "the coarsest distinctions a system's behavior forces":

- **Questions as partitions** (Groenendijk–Stokhof, SRC-0020): a question is an equivalence relation on states; answers are its cells.
- **Coarsest stable refinement** (Paige–Tarjan, SRC-0022): start from an initial partition and split blocks until every block is stable with respect to the transition relation.
- **Bisimilarity** (Rutten, SRC-0005; also SRC-0006 for automata, SRC-0010 for the general text): the largest bisimulation, characterized as the kernel of the map to the final coalgebra where one exists.

The folklore claim is that, for a labeled transition system and an initial partition by observation, the coarsest stable refinement equals bisimilarity relative to that observation. Establish what is actually true, at what generality (finite or arbitrary state spaces, image-finite or not, which functors), and in what sense.

Then compare with **Book I inquiry** as the active Cascade release states it. Find the declarations with `search` and `inspect_definition`; don't take them from this brief. Possible outcomes, all acceptable:

- a **correspondence** or **representation** bridge (Cascade inquiry, restricted suitably, is stable refinement or bisimilarity);
- a **common generalization** of which both are instances;
- an **obstruction**: a class of translations S and a property P such that no translation in S preserves P. The registry requires both to be stated.

The outcome is a finding, not a goal. An honest obstruction with a sharp S and P is as valuable as a correspondence. Note where Inquisitive Semantics (SRC-0024, not held; CC BY-NC-ND, readable at OAPEN) shows that questions need not be partitions, and whether that bears on the comparison.

## Sources and their status

As of the evening of 4 Dec 2026. During the pilot run, SRC-0005, -0006 and -0010 were readable through the library. They're owner-only now, because their copies grant no reuse license (design R4).


| Source | Held | Investigators may read |
|---|---|---|
| SRC-0005 Rutten, *Universal coalgebra* (final version) | yes | no: owner-only (no reuse license); read the free copy at ir.cwi.nl/pub/48 |
| SRC-0006 Rutten, *Automata and coinduction* | yes | no: owner-only; read the free copy at ir.cwi.nl/pub/4661 |
| SRC-0010 Jacobs, *Introduction to Coalgebra* (author's draft) | yes | no: owner-only; read the author's posted draft |
| SRC-0020 Groenendijk–Stokhof thesis | no (personal-use only) | read it at the ILLC/UvA-DARE copy; restate in cards |
| SRC-0022 Paige–Tarjan | no (paywalled) | not yet; work from the algorithm's standard statement and say so, until it's acquired |

Mathlib's order theory (`Setoid`, partition lattices, fixed points) and any existing coalgebra or bisimulation material should be checked with `search_theorems` and `find_related_mathlib_results` before writing new definitions.

## How the library is used

- **Cards:** one extraction card per definition or theorem you rely on, restated in your own words with a page locator (R3). The registry refuses 12-word verbatim runs from held texts unless declared as justified quotations.
- **Formalization:** companion Lean in **its own lakefile pinned to the same Mathlib** as CascadeRuntime (Owner decision, §6.2). Companion code never imports canonical Cascade. Record the deviations honestly.
- **Review:** a `cascade-critic` who has not seen your reasoning compares each cited definition with the named Lean declarations and registers a scoped `review`. You may not review your own formalization.
- **Bridge:** the bridge file is the only place both sides meet. Pin both endpoints: the formalization at its commit, Cascade at `{math_version, commit}`.
- **Build and assessment:** `library_rebuild` records compiled/failed only. The judgment (survived / narrowed / strengthened / failed) is a separate `assessment` citing a proof or counterexample.

## What counts as done

The bridge is registered with status `kernel-checked` or an explicit obstruction; its formalization carries a valid review at the current revision; at least one assessment exists; and the return explains, in prose Will can read, what the comparison taught about Cascade's inquiry. Conclusions remain provisional until the [conclusions and resolution](../../GUIDANCE/README.md#conclusions-and-resolution) rule is met.
