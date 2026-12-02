+++
id = "R-20261201-n-oq-blob-candidate-bearers"
kind = "idea"
status = "open"
targets = ["Book II", "Book III"]
sources = ["B3-A04 Phase A return, branch research/b3-a04-harel-state-work, COMMISSIONS/B3-A04/harel/Config.lean (provisional, on N-r2; not adopted)", "N archive 023f045e…5e91 (native manifest 554151c1…34d2), NATIVE/BOOK/technical/09_limits_and_open_questions.md §9.4 item 1 (file sha256 89a5894c…02c5)"]
aliases = ["N:tech09:9.4.1"]
related = ["R-20261202-n-obl-org-carrier"]
+++
# Are candidate bearers blobs of a finer organization?

Encoding descriptions as atomic blobs would forbid co-reference by atomic disjointness (`Cascade.Examples.Organization.alias_encoding_violates_disjointness`), while the reference layer allows it (`Cascade.Examples.Organization.coref_legal`); N therefore keeps reference out of the organization. Whether candidate bearers themselves could be blobs of a finer organization, coherently with co-reference, is undecided. A rival worth keeping: blob placement as an attribute of the candidate bearer, so placement can differ among candidates and blob structure can change without changing the bearer. Discriminator: a co-reference example that one formulation admits and the other refuses.

**B3-A04 (provisional).** A related discriminator for *simultaneous conditions*. Placing one bearer (or one situation) as a domain element in `μ` of every atomic blob it is "in" fails Harel's atomic disjointness under orthogonality. In every disjoint model a root value pairs distinct elements, so over a one-element domain the root means nothing (`root_entries_ne`, `one_element_root_empty`). Reading blob meanings as occurrence tags of the bearer's *condition* values works, with the bearer kept outside the organization. This supports the attribute-style rival for state, not for co-reference, and leaves the question above undecided.

Standing: open question stated in locked N; the B3-A04 addition is provisional evidence.
