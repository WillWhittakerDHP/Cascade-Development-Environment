# Gen 9 final Lean state — provenance

The last state of the Gen 9 Lean development, assembled for the recovery: the 2March05 integrated candidate, overlaid with the files changed by 1March09, 2March07 and 2March08, plus 1March08 `Orders`/`OrderUse`, 1March10 `Distinctions` r1, the 2March09 `CrossOrgProbe` and the RCD-A1 `Accounts` candidate, over the pinned Cascade 3.0.0 (`Cascade.lean`, sha256 2b7e2310…). None of this was ever seated or accepted in Gen 9. Rebuilt 2026-12-01 with Lean 4.35.0 and Mathlib 56a00585: all modules compile (`../../evidence/GEN9_FINAL_TREE_BUILD.log`; that log also lists the 11 case modules and 2 aggregators that are withheld here); 1,943 theorems in the `CascadeGen9`/probe namespaces, axioms `propext`, `Classical.choice`, `Quot.sound` only.

Each file is byte-identical to the Gen 9 folder file named (first match; identical copies exist in other packets). `CascadeGen9/Cases/`, `CascadeGen9/All.lean` and `CascadeGen9.lean` are withheld: they formalize case-bank families. Also withheld: `CascadeGen9/Books/II/OrderUse.lean` (1March08; its body is organized around drawn case uses), so `Books/II/Applicable.lean`, `Books/II.lean` and their dependents do not compile from this copy alone; they did compile in the full rebuild. In `Books/I/Records.lean`, `Grain.lean` and `Steps.lean` one case id each, in a comment, is replaced by `[case id withheld]`; those three files are otherwise identical to their sources and their sha256 below is that of the original. `build.py SRC OUT` recompiles the tree against the provisioned runtime.

| file here | sha256 (16) | Gen 9 source | lines |
|---|---|---|---|
| `Cascade.lean` | `2b7e2310d7e78a1c` | `lean/Cascade.lean` | 67189 |
| `CascadeGen9/Books/I.lean` | `3aaa22898ee1a17a` | `work/2March08/lean_candidate_changed/CascadeGen9/Books/I.lean` | 140 |
| `CascadeGen9/Books/I/Admission.lean` | `5d3ea7f42e55ffec` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Admission.lean` | 250 |
| `CascadeGen9/Books/I/Agreement.lean` | `af5cd54e4fb02325` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Agreement.lean` | 236 |
| `CascadeGen9/Books/I/Applicability.lean` | `7366ecb1bc8d54c2` | `work/2March07/lean_candidate_changed/CascadeGen9/Books/I/Applicability.lean` | 563 |
| `CascadeGen9/Books/I/Attribution.lean` | `da23a8286d8afa51` | `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_i/Attribution.lean` | 799 |
| `CascadeGen9/Books/I/Coarse.lean` | `bcf6a31f024a675f` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Coarse.lean` | 286 |
| `CascadeGen9/Books/I/Contrast.lean` | `b835a7101fc1c46a` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Contrast.lean` | 227 |
| `CascadeGen9/Books/I/Correspondence.lean` | `a1a3bde9cf731d8f` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Correspondence.lean` | 587 |
| `CascadeGen9/Books/I/Determination.lean` | `1c87273ad6ee0533` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Determination.lean` | 331 |
| `CascadeGen9/Books/I/Distinctions.lean` | `399f2857bc5b5d59` | `work/1March10/lean/Distinctions_r1.lean` | 705 |
| `CascadeGen9/Books/I/Evidence.lean` | `9286e7973d4e7956` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Evidence.lean` | 308 |
| `CascadeGen9/Books/I/Grain.lean` | `0eaa06382a13cb26` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Grain.lean` | 451 |
| `CascadeGen9/Books/I/Joins.lean` | `fe638a0e375a3ed6` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Joins.lean` | 290 |
| `CascadeGen9/Books/I/Layers.lean` | `07f58e06111b1d13` | `work/2March08/lean_candidate_changed/CascadeGen9/Books/I/Layers.lean` | 189 |
| `CascadeGen9/Books/I/Lifting.lean` | `6d66a67d68690a10` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Lifting.lean` | 663 |
| `CascadeGen9/Books/I/OneStep.lean` | `b49c40118e340637` | `work/2March05/lean_candidate/CascadeGen9/Books/I/OneStep.lean` | 644 |
| `CascadeGen9/Books/I/Orders.lean` | `723eedc6c87e847f` | `commissions/Repeal_Checkpoints_Definitions01/basis/source/Orders.lean` | 800 |
| `CascadeGen9/Books/I/Patterns.lean` | `cbdf2f32c7d8c159` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Patterns.lean` | 190 |
| `CascadeGen9/Books/I/Population.lean` | `09677e60b2509e89` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Population.lean` | 581 |
| `CascadeGen9/Books/I/Reach.lean` | `f29acb90196cc048` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Reach.lean` | 455 |
| `CascadeGen9/Books/I/Readings.lean` | `25ea97bc091129f3` | `work/1March09/lean_candidate_changed/CascadeGen9/Books/I/Readings.lean` | 492 |
| `CascadeGen9/Books/I/Records.lean` | `4e0b25404cb3f18a` | `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_i/Records.lean` | 477 |
| `CascadeGen9/Books/I/Reference.lean` | `68132634bf7bcdee` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Reference.lean` | 282 |
| `CascadeGen9/Books/I/Register.lean` | `ca3e2f649aa90863` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Register.lean` | 406 |
| `CascadeGen9/Books/I/Revision.lean` | `92b9277499e382dd` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Revision.lean` | 447 |
| `CascadeGen9/Books/I/Steps.lean` | `5383d0696284f696` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Steps.lean` | 821 |
| `CascadeGen9/Books/I/Summaries.lean` | `4d0bd41727bb29c9` | `work/2March05/lean_candidate/CascadeGen9/Books/I/Summaries.lean` | 384 |
| `CascadeGen9/Books/II.lean` | `ca1daf6b388258c2` | `work/2March08/lean_candidate_changed/CascadeGen9/Books/II.lean` | 54 |
| `CascadeGen9/Books/II/AdjConn.lean` | `8e97fcf5b2801218` | `work/2March08/lean_candidate_changed/CascadeGen9/Books/II/AdjConn.lean` | 1066 |
| `CascadeGen9/Books/II/Applicable.lean` | `aba330dd9c073998` | `work/2March07/lean_candidate_changed/CascadeGen9/Books/II/Applicable.lean` | 659 |
| `CascadeGen9/Books/II/Assembly.lean` | `2028e5a14049fea2` | `work/2March05/lean_candidate/CascadeGen9/Books/II/Assembly.lean` | 302 |
| `CascadeGen9/Books/II/Incidence.lean` | `69e0f73a5e4538b6` | `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_ii/Incidence.lean` | 887 |
| `CascadeGen9/Books/II/Organization.lean` | `da3beed92c756dad` | `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_ii/Organization.lean` | 448 |
| `CascadeGen9/Books/II/ReadLinks.lean` | `9d3f21ca7d343513` | `work/1March09/lean_candidate_changed/CascadeGen9/Books/II/ReadLinks.lean` | 170 |
| `CascadeGen9/Books/II/Redescription.lean` | `543ece78041b6bcb` | `work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean` | 444 |
| `CascadeGen9/Books/II/Relations.lean` | `215da225c063b049` | `commissions/Repeal_Checkpoints_Definitions01/basis/source/book_ii/Relations.lean` | 838 |
| `CascadeGen9/Books/II/Routes.lean` | `8027149a5417b2f2` | `work/2March05/lean_candidate/CascadeGen9/Books/II/Routes.lean` | 246 |
| `CascadeGen9/Books/III.lean` | `dbffaa7013632ea1` | `work/2March05/lean_candidate/CascadeGen9/Books/III.lean` | 5 |
| `CascadeGen9/Books/IV.lean` | `35583106b2ed7237` | `work/2March05/lean_candidate/CascadeGen9/Books/IV.lean` | 5 |
| `CascadeGen9/Books/V.lean` | `2c47175b7139c441` | `work/2March05/lean_candidate/CascadeGen9/Books/V.lean` | 5 |
| `CascadeGen9/Books/VI.lean` | `35db7579a5afeb46` | `work/2March05/lean_candidate/CascadeGen9/Books/VI.lean` | 5 |
| `Extra/AccountsRCDA1.lean` | `957269cfae2ece29` | `work/Repeal_Checkpoints_Definitions01/lean/Accounts_RCD-A1.lean` | 750 |
| `Extra/CrossOrgProbe.lean` | `179bec71e5eb106f` | `work/2March09/probe/CrossOrgProbe.lean` | 334 |
