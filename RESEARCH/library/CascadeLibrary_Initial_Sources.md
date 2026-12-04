# CascadeLibrary — Initial Source List (draft 0.1)

*Candidate starting collection, organized by mathematical tradition rather than by Book. About 50 works. This is a map for discussion, not a commitment.*

**Access key**
- **OA✓**: open access, checked 3 Dec 2026 (open license, institutional repository, or government publication).
- **OA?**: believed to be freely available from the author or on arXiv. Check before acquiring.
- **PW**: publisher copyright, so acquire it legitimately. Copies of these sometimes turn up on third-party course pages. That doesn't make them licensed for our store (Registry Design, R5).

**Stance key:** **F** foundational · **R** rival to a current Cascade commitment · **B** candidate bridge language · **bg** background

---

## A. Free and partial logic: existence, reference, definedness

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| A1 | Nolt, "Free Logic," *Stanford Encyclopedia of Philosophy* | OA? | F | Survey entry: positive, negative and neutral free logics compared |
| A2 | Lambert, *Free Logic: Selected Essays* (CUP 2003) | PW | F | Non-denoting terms; existence as a predicate vs. quantifier domain |
| A3 | Feferman, "Definedness," *Erkenntnis* 43 (1995) | PW / OA? | F | Partial terms with a definedness predicate; a close analogue of attribution-or-absence |
| A4 | Farmer, "A partial functions version of Church's simple theory of types," *JSL* (1990) | PW | B | Partiality in a typed setting, close to how Lean must handle it |

## B. Four-valued and bilattice logic: intended vs. observed, conflicting evidence

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| B1 | Belnap, "A useful four-valued logic" (1977) | PW | F | Told-true / told-false / both / neither, as a model of supplied evidence |
| B2 | Ginsberg, "Multivalued logics: a uniform approach to reasoning in AI," *Computational Intelligence* (1988) | PW | F | Bilattices: truth order vs. knowledge order |
| B3 | Fitting, "Bilattices and the semantics of logic programming," *JLP* (1991) | PW / OA? | F | Fixed-point semantics over the knowledge order |
| B4 | Arieli & Avron, "Reasoning with logical bilattices," *JoLLI* (1996) | PW | bg | Consequence relations on bilattices |

## C. Partitions, questions and information orders: inquiry and question relevance

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| C1 | Davey & Priestley, *Introduction to Lattices and Order*, 2nd ed. (CUP 2002) | PW | F | Lattices, Galois connections, closure, and the formal-concept-analysis chapter |
| C2 | Groenendijk & Stokhof, *Studies on the Semantics of Questions* (PhD thesis, 1984) | OA? | F | **Questions as partitions of logical space.** Probably the closest classical precedent for question-relative discrimination |
| C3 | Ciardelli, Groenendijk & Roelofsen, *Inquisitive Semantics* (OUP 2018) | **OA✓**, CC BY-NC-ND 4.0 | **R** | Questions as downward-closed sets of information states, not partitions. A direct rival to a partition-based account of inquiry |
| C4 | Lewis, "Relevant implication," *Theoria* (1988), on subject matters as partitions | PW | F | Subject matter / aboutness as a partition |
| C5 | Yablo, *Aboutness* (Princeton 2014) | PW | R | Subject matters as non-partitional "ways of being true". A rival to C4 |
| C6 | Paige & Tarjan, "Three partition refinement algorithms," *SIAM J. Comput.* (1987) | PW | B | Computing the coarsest stable refinement. Algorithmic content for the pilot bridge |

## D. Relational algebra and database theory: supplied information and inference

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| D1 | Abiteboul, Hull & Vianu, *Foundations of Databases* (1995) | **OA✓** (free from the authors' Webdam site) | F | Relational model, dependencies, incomplete information |
| D2 | Codd, "A relational model of data for large shared data banks," *CACM* (1970) | PW | bg | Origin point |
| D3 | Imieliński & Lipski, "Incomplete information in relational databases," *JACM* (1984) | PW | F | Null semantics; what a missing value is taken to mean |
| D4 | Spivak, "Functorial data migration" (2012) | OA? (arXiv) | B | Schemas as categories, instances as functors; data transport as adjunctions |

## E. Higraphs, hypergraphs and bigraphs: organization, containment, connectivity

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| E1 | Harel, "On visual formalisms," *CACM* 31(5) (1988) | PW | F | Higraphs: blobs, containment, partitioning, edges between blobs |
| E2 | Milner, *The Space and Motion of Communicating Agents* (CUP 2009) | PW (drafts OA?) | **R** | Bigraphs: separate **place graph** (nesting) and **link graph** (connectivity). A strong rival or bridge for Book II organization, because it splits containment from connection |
| E3 | Berge, *Hypergraphs* (North-Holland 1989) | PW | bg | General hypergraph theory |

## F. Category theory: composition, transport, invariance

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| F1 | Leinster, *Basic Category Theory* (CUP 2014) | OA? (arXiv) | F | Core text for investigators |
| F2 | Riehl, *Category Theory in Context* (Dover 2016) | OA? (author site) | F | Deeper on adjunctions, limits, Kan extensions |
| F3 | Fong & Spivak, *Seven Sketches in Compositionality* (2018) | OA? (arXiv) | B | Applied CT: orders, databases, monoidal categories, signal flow |
| F4 | Mac Lane, *Categories for the Working Mathematician* (Springer) | PW | bg | Reference |

## G. Mereology and mereotopology: parts, wholes, boundaries, location

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| G1 | Varzi, "Mereology," *Stanford Encyclopedia of Philosophy* | OA? | F | Survey of axiom systems and their disputes |
| G2 | Simons, *Parts: A Study in Ontology* (OUP 1987) | PW | F | Classical and non-classical mereology |
| G3 | Casati & Varzi, *Parts and Places* (MIT 1999) | PW | F | Mereotopology plus location theory: parts vs. where things are |
| G4 | Randell, Cui & Cohn, "A spatial logic based on regions and connection," *KR* (1992) | PW | R | RCC: connection as primitive rather than parthood |
| G5 | Smith, "Mereotopology: a theory of parts and boundaries," *Data & Knowledge Engineering* (1996) | OA? (author site) | F | Boundaries and adjacency |

## H. Statecharts: hierarchical and concurrent state

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| H1 | Harel, "Statecharts: a visual formalism for complex systems," *Sci. Comput. Program.* 8 (1987) | PW | F | Hierarchy, orthogonality, broadcast. Bridges Books II and III |
| H2 | Harel & Naamad, "The STATEMATE semantics of statecharts," *TOSEM* (1996) | PW | F | A precise semantics, needed for fidelity, since H1 is informal in places |
| H3 | von der Beeck, "A comparison of statecharts variants" (1994) | PW | R | Many inequivalent semantics exist. "Statecharts" isn't one theory |

## I. Transition systems and automata: state, progression, admissible change

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| I1 | Baier & Katoen, *Principles of Model Checking* (MIT 2008) | PW | F | Transition systems, simulation, bisimulation, temporal logic |
| I2 | Rutten, "Automata and coinduction (an exercise in coalgebra)" (CWI report, 1998) | **OA✓** (CWI repository) | B | Automata redone coalgebraically. A short on-ramp to J |

## J. Coalgebra and bisimulation: observable behavior, equivalence of systems

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| J1 | Rutten, "Universal coalgebra: a theory of systems," *TCS* 249 (2000) | **OA✓** (final version, CWI repository) | F | Coalgebra, homomorphism and bisimulation as the duals of algebra, homomorphism and congruence |
| J2 | Jacobs, *Introduction to Coalgebra: Towards Mathematics of States and Observation* (CUP 2017) | PW (book); OA? (earlier author draft) | F | The standard text. Its subtitle names Book III's subject |
| J3 | Sangiorgi, "On the origins of bisimulation and coinduction," *TOPLAS* (2009) | PW | bg | How the same idea arose independently in modal logic, set theory and concurrency |
| J4 | Sangiorgi, *Introduction to Bisimulation and Coinduction* (CUP 2011) | PW | F | Textbook treatment, many equivalences compared |

## K. Dynamical systems, behaviors and control: conditions, evolution, feedback

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| K1 | Willems, "The behavioral approach to open and interconnected systems," *IEEE Control Systems Mag.* (2007) | PW / OA? | **R** | A system **is** its set of admissible trajectories; interconnection is variable sharing, with no input/output split assumed in advance. Possibly Cascade's most serious rival on state and interaction |
| K2 | Polderman & Willems, *Introduction to Mathematical Systems Theory: A Behavioral Approach* (Springer 1998) | PW | F | Textbook for K1 |
| K3 | Åström & Murray, *Feedback Systems*, 2nd ed. | OA? (authors' site) | bg | Standard control theory: feedback, stability |
| K4 | Tabuada, *Verification and Control of Hybrid Systems* (Springer 2009) | PW | B | Simulation and bisimulation relations as abstractions of continuous systems. A bridge between K and J |

## L. Process algebra and Petri nets: activity, interaction, concurrency, transfer

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| L1 | Hoare, *Communicating Sequential Processes* (1985) | OA? (author-sanctioned online edition) | F | Traces, failures, refinement |
| L2 | Milner, *Communication and Concurrency* (Prentice Hall 1989) | PW | F | CCS and strong/weak bisimulation |
| L3 | Murata, "Petri nets: properties, analysis and applications," *Proc. IEEE* (1989) | PW | F | Survey: places, transitions, invariants |
| L4 | Baez & Master, "Open Petri nets" (2018) | OA? (arXiv) | B | Compositional Petri nets via cospans |

## M. Bond graphs and networks: Book IV passage, loading, balance

*Not on ChatGPT's map, but Cascade claims bond-graph grounding.*

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| M1 | Karnopp, Margolis & Rosenberg, *System Dynamics: Modeling and Simulation of Mechatronic Systems* (Wiley) | PW | F | Bond graphs: effort/flow, power ports, junction laws |
| M2 | Baez & Fong, "A compositional framework for passive linear networks" (2015) | OA? (arXiv) | B | Circuits as morphisms; black-boxing as a functor |

## N. Fault trees and causation: Cascade's other declared groundings

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| N1 | Vesely et al., *Fault Tree Handbook*, NUREG-0492 (US NRC 1981) | **OA✓** (US government publication) | F | Fault tree construction, Boolean reduction, minimal cut sets |
| N2 | Pearl, *Causality*, 2nd ed. (CUP 2009) | PW | F | Structural causal models, interventions |
| N3 | Halpern, *Actual Causality* (MIT 2016) | PW | R | Token causation: what caused *this* defect. Contested definitions |

## O. Proposed additions: theories of translation, coarsening and classification

| ID | Work | Access | Stance | Bears on |
|---|---|---|---|---|
| O1 | Ganter & Wille, *Formal Concept Analysis: Mathematical Foundations* (Springer 1999) | PW | B | Objects, attributes and the concept lattice they generate. Relevant to attribution and to which questions are answerable |
| O2 | Cousot & Cousot, "Abstract interpretation: a unified lattice model…," *POPL* (1977) | PW / OA? | B | Sound coarsening via Galois connections. A candidate formalism for the re-graining test |
| O3 | Goguen & Burstall, "Institutions: abstract model theory for specification and programming," *JACM* 39 (1992) | PW (Edinburgh LFCS tech-report version OA?) | B | What it means to translate one logic into another while preserving satisfaction. Bears directly on what "in Cascade" means |
| O4 | Barwise & Seligman, *Information Flow: The Logic of Distributed Systems* (CUP 1997) | PW | **R / B** | Classifications (tokens × types), infomorphisms, local logics, channels. A full rival account of attribution, regularity and how distinct components carry information about one another |
| O5 | Pratt, "Chu spaces" (course notes) | OA? | B | General framework containing O1 and O4 classifications. Possible common-generalization target |

---

## Notes on the selection

1. **Rivals are marked deliberately.** C3, C5, E2, G4, H3, K1, N3 and O4 each contest something Cascade currently commits to. K1 (Willems) and O4 (Barwise–Seligman) seem to me the two most likely to force a real choice. That's an interpretive judgement, not an established result.
2. **Pilot bridge candidates.** C2 + C6 + J1 support a first bridge: refining a question's partition until it's stable under transitions gives bisimilarity. Everything needed is either open access or already in Mathlib's order theory.
3. **What to acquire first.** The OA✓ and OA? items can go straight into your collection folder now. The PW items that matter most early are E1, H1, H2 and K1. Those are worth buying or getting through a library before Book III work leans on them.
4. **Gaps.** This list barely touches probability and uncertainty beyond B (e.g. Dempster–Shafer, imprecise probability), sheaf-theoretic approaches to local-to-global consistency, and temporal logics in their own right. Each of these is a plausible later addition, especially for Book III's history.
