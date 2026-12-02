# Independent challenge

A fresh reviewer read the draft at commit `b7ced9f` against N-r2's declarations and Book I §3.1. It recompiled `Identity.lean` and `Hybrid.lean` on the verified r2 build, ran `check.py`, and compiled its own probe, [`CriticProbe.lean`](CriticProbe.lean), which has five theorems and uses only standard axioms.

**Verdict.** The Lean is correct, and nothing is fatal. The worked revision, the merge obstruction and `coref_forces_existence` are sound. The refutation of B3-A02's predicted re-indexing advantage stands for the tested operation. The comparison claims overreached in two directions: congruence was imposed on every kind, and the anchor bridge was proved only in abstract form.

## Strongest objection (adopted, with a construction)

**Designation forced every kind to agree under identification.** In the draft, `satD (.attr h k b)` read the value at the handle's subject. Identified handles therefore agreed on *every* kind. The account never faced the commission's question of what agreement a kind requires.

**The probe.** `designation_congruent` and `selective_anchor_separates` take the inquiry "the plan lists α, the plan does not list β, α is β".

- No designation case satisfies it.
- An anchor that is congruent only for `present` does.

**What follows.**

- At handle level the anchor was strictly more expressive.
- `uncoupled_detected` measured distance from an all-kinds-congruent account, not the supply that identity needs.
- The README's "congruence is per kind … the construction allows either" was false of the Lean.
- It bore on the Book I Option B proposal: moving designation first would make congruence a theorem for every kind, which is what the commission warns about.

**Disposition.** Adopted, and repaired in the construction rather than only in the wording.

- **Two sorts of kind.** Cases now carry handle-level values (`Case.u`) alongside subject-level ones. Which kinds are subject-level is supplied (`sub`). The couplings require congruence only for those kinds.
- **Re-proved.** The bridge (`coupled_iff_view`, `famA_eq_image`, `field_bridge`) holds for every `sub`. check.py confirms it for both readings on all 4,526 claim sets of size at most 3.
- **New results.**
  - `agreement_is_per_kind`: the critic's inquiry is inconsistent *de re* and consistent at the plan's labels.
  - `merge_breaks_handle_kind`: for a handle-level kind, merging empties a consistent family. `merge_conservative` now carries the exact proviso, `Encodes`: identification plus agreement on handle-level kinds.
- **Rewrites.** The README's "precise trade" and the Option B text were rewritten. Option B must declare which kinds are subject-level; designation does not decide it.

## Other objections

| # | Objection | Severity | Response |
|---|---|---|---|
| 1 | The bridge is abstract. N-r2 cannot state couplings uniformly: `attrIs` takes a literal attribute. With per-pair couplings for three handles, N-r2 admits "1≡2, 2≡3, 1≢3" with all subjects absent (`intransitive_absent_admitted`). Once subject 1 is present, the same couplings force transitivity (`transitive_when_present`). | scope | Adopted. The README and the `Hybrid.lean` header now say:<br>• the native result is a two-handle instance;<br>• native co-reference supplies transitivity only for present subjects;<br>• absent identification needs explicit triangle couplings.<br>This is a substantive finding about where N-r2's reference helps, and it is credited to the critic. |
| 2 | The hybrid links only existence and identity to native reference. An admitted world has α called for on the anchor while the native attribute of α's referent is false (`hybrid_attribute_disconnect`). | scope | Adopted as stated scope. Linking values needs further per-kind couplings. |
| 3 | "Designating nothing" is a larger change than "B3-A02's `none` would add it". Book I §3.1 makes co-reference a partial equivalence. Adding non-designation would make identity a partial equivalence relation (PER), change the reflexivity coupling and the `apart` detector, and separate "two subjects" from "not the same". | scope | Adopted. The README states that this is not modelled and what it would change. |
| 4 | `mergeQ` is the simplest merge. "Any account must keep each claim at the handle" is not proved. | wording | Adopted. The README now says that this merge, and any function of the accepted family, cannot compute the withdrawal. The sufficiency of the handle-level record is the trivial direction, and no characterization of every summary is claimed. |
| 5 | "Each coupling is needed" was shown only on inquiries the designation account finds inconsistent, and independence of the four couplings is not shown. | wording | Repaired. The new `uncoupled_changes_field` exhibits a **consistent** claim list of at most two claims, together with a further claim the anchor admits and designation excludes. Independence is explicitly not claimed. |
| 6 | The bridge is close to definitional. "Commutes with every revision" covers edits of claims and accepted sources, not adding a handle or a kind. A weaker form of B3-A02's asymmetry survives there: designation adds one handle, while the anchor adds O(n·k + n²) couplings, plus triangles. | scope | Adopted in the docstring and the README. This is now the stated cost comparison. |
| 7 | `satD_relabel` is a within-case sanity check. The real cross-case supply is the handle vocabulary. Conservativity theorems quantify over arbitrary questions. | wording | Adopted in the header and the README. |
| 8 | The hybrid needs as many bearer tokens per description as there can be distinct present subjects; with fewer, coupling 3 forces an identification. | wording | Adopted as a listed supply in the `Hybrid.lean` header. |

## Where the critic found the work sound

- The worked revision's theorems match their docstrings, with non-vacuous hypotheses and nonempty families where determination is claimed.
- `merge_misattributes` uses `Support.Excludes` and `Support.Essential` correctly.
- `no_withdraw_on_identified_families` is correctly presented as an instance of Book I's `no_withdraw_on_families`.
- `identification_alone_conservative` and `profile_not_identity` are correct.
- `rep` hides no identification.
- The anchor's cross-case identity is carried by description 0, not by reading a bearer token across worlds.

## Recheck after repair

All four files, `Identity.lean`, `Hybrid.lean`, `CriticProbe.lean` and `check.py`, pass:

| File | Theorems | Result |
|---|---|---|
| `Identity.lean` | 39 | no diagnostics |
| `Hybrid.lean` | 9 | no diagnostics |
| `CriticProbe.lean` | 5 (unchanged) | no diagnostics |
| `check.py` | — | 7 items pass |

The axioms are only `propext`, `Classical.choice` and `Quot.sound`, or subsets of them, and there is no `sorry`.

The four adverse controls each fail at the expected step:

1. the worked inquiry without the identification;
2. the identity renaming in place of the merge;
3. the hybrid without the existence-congruence coupling;
4. the critic's inquiry claimed inconsistent under the plan-level reading, which fails where congruence would be needed.
