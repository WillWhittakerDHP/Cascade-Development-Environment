+++
id = "R-20261203-organization-gluing"
kind = "idea"
status = "open"
targets = ["Book III", "Book II", "Book I", "cross-book"]
sources = ["B3-A12 return 63fcec7a8a839ea02992378a6926aa83a9ddda19, COMMISSIONS/B3-A12/attachment and VERIFICATION.md (provisional, N-r2; no case-bank draws)", "N-r2 Cascade.Assembly: fieldEq_iff_amalg, rect_iff_product, CyclicMarginals.cyclic", "Theory connections suggested by the A12 return: Abramsky and Brandenburger (2011), Vorob'ev (1962), Beeri, Fagin, Maier and Yannakakis (1983), Reiter (1987)"]
related = ["R-20261202-bearer-degrees-of-freedom", "R-20261202-b3-pa-b02-comparing-presentations-subject", "R-20261202-b3-pa-c02-criterion-applied-value-equality", "R-20261202-b3-pa-e02-withdrawal", "R-20261202-intended-observed-attribution", "R-20261202-b3-pa-c06-order-change-recurrence", "R-20261202-state-through-interfaces"]
+++
# When does state attributed to organizations amount to state of the bearer?

How do descriptions of local conditions become an account of one organized bearer, and which whole relationships can disappear when only the local descriptions are kept? These questions connect the meaning of attribution to joint witnesses, inquiry and the information an organization makes available.

## A provisional local/global comparison

[A12's `Attachment`](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/63fcec7a8a839ea02992378a6926aa83a9ddda19/COMMISSIONS/B3-A12/attachment/Attachment.lean) fixes constituents `P`, supplied value types `V p` and complete assignments `g : ∀ p, V p`. It treats organizations as subsets of `P`, and attributions as sets of assignments. Its family of selected subsets is called a cover, although the definition does not require their union to be all of `P`. Time, hierarchy, ports, directed reach and changes of constituents are absent.

The source develops distinct questions of **gluing**—whether local possibility families are projections of some global family—and **separation**—whether those projections determine the global family. Its supplied [verification](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/63fcec7a8a839ea02992378a6926aa83a9ddda19/COMMISSIONS/B3-A12/VERIFICATION.md) reports elaboration on N-r2. The return made no case-bank draws, so the following constructions remain provisional research material and do not resolve the attachment question.

- `realizable_iff_canon` gives an exact logical criterion using the greatest global candidate consistent with every selected local attribution. It does not supply a general executable decision procedure.
- `glue_two` constructs a global family for two compatible local families, assuming nonempty constituent value types. The construction exposes the role of common assignments at overlaps.
- Three pair-descriptions over three Boolean constituents can agree on every overlap yet have no joint realization: each pair says that its two values differ. Removing any one description restores a realization. This concerns consistency of accepted descriptions, not the existence of a physical state.
- `separates_all_iff` concerns recovery of **every arbitrary global possibility set**, assuming every coordinate can vary. That universal recovery requires the whole constituent set among the selected subsets. Recovery of a particular class of states from proper parts can have weaker conditions.

## What the comparison leaves open

The global-to-local map can both lose correlations and omit compatible local families that have no global realization. This does not establish a simple ordering in which one attachment is universally more expressive. Nor does it select the correct meaning of an organization or state. A relational or organization-indexed account is a live rival; A12 did not construct it.

An incompatible joint description, a discrepancy between intended and observed conditions, and a contextual account involving different occasions can have different meanings. What identifies a common bearer, occasion and quantity across the descriptions? A sheaf-inspired treatment makes gluing and separation useful questions, while the interpretation of its contexts remains part of the inquiry.

The return suggests connections with contextuality, acyclic database schemes and consistency-based diagnosis. Their relevance to Cascade remains open beyond the concrete comparisons in the source. Rich organizations and changing constituents may alter the objects and maps involved; graded evidence may require a different account of compatibility. The [presentation inquiry](R-20261202-b3-pa-b02-comparing-presentations-subject.md) and [whole-relative criteria](R-20261202-b3-pa-c02-criterion-applied-value-equality.md) connect these possibilities to interfaces, hiding and retained whole information.

The analogy with overlapping time windows also remains provisional. Does it illuminate [recurrence](R-20261202-b3-pa-c06-order-change-recurrence.md) once transition laws, occasions and hidden history are represented? Likewise, a connection from conflicts to diagnoses needs to meet the [withdrawal inquiry](R-20261202-b3-pa-e02-withdrawal.md)'s questions about source identity, copying, support and reinstatement. These relationships may enlarge or change the local/global account itself.
