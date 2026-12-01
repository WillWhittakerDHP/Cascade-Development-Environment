import Cascade.PriorArt.Partition
import Cascade.Relations

/-!
# Cascade.Correspondence.Partition — the partitions Cascade uses, against the classical notions

Cascade uses five partitions on four kinds of carrier and never identifies them:

| partition | carrier | Lean |
|---|---|---|
| orthogonal components `π(x)` | immediate subblobs `σ(x)` of one blob | `PriorArt.Harel.Higraph.π`, presented by `FinHigraph.piRel` |
| co-reference in a world `W` | the *denoting* descriptions of `W` | `corefSetoid` |
| answer partition of `q` | admissible worlds | `Cascade.answerSetoid` |
| reference partition of a description `d` | admissible worlds, by `d`'s referent | `Setoid.ker (fun W => W.1.ref d)`; it refines the answer partition of a component-placement question (`Cascade.inComponent_ker_le`) |
| polar cells of `q` | all worlds (three formulas) | `Inquiry.polarIssue_partition` |

The symbol `π` is reserved for Harel's orthogonal components; a partition in general is named by
its carrier.

**Proved here.**  A question whose answer is a function of another's is coarser
(`answerSetoid_le_of_factor`, an instance of `PriorArt.Partition.ker_le_ker_comp`); the core's
answer partition is the Groenendijk–Stokhof partition of the admissible worlds
(`answerSetoid_eq_answerPartition`); co-reference is a partition of the *denoting* descriptions
only (`corefSetoid`, `corefSetoid_iff`, `coref_isPartition`), and it is not the kernel of the
reference map on all descriptions: two non-denoting descriptions share the kernel block of
`none` but co-refer with nothing (`ker_ref_not_coref`).
-/

namespace Cascade.Correspondence.Partition
open Cascade

/-- If the answer of `q'` is, on admissible worlds, a function of the answer of `q`, then `q`'s
answer partition refines `q'`'s. -/
theorem answerSetoid_le_of_factor (I : Input) (q q' : Question) (g : Ans → Ans)
    (h : ∀ W, Admissible I W → answerOf I q' W = g (answerOf I q W)) :
    answerSetoid I q ≤ answerSetoid I q' := by
  intro W W' hWW
  change answerOf I q W.1 = answerOf I q W'.1 at hWW
  change answerOf I q' W.1 = answerOf I q' W'.1
  rw [h W.1 W.2, h W'.1 W'.2, hWW]

/-! ## Co-reference: a partition of the denoting descriptions only -/

/-- The descriptions that denote in `W`. -/
abbrev Denoting (W : World) : Type := {d : Nat // W.ref d ≠ none}

/-- Co-reference in `W` as a setoid on the denoting descriptions (the kernel of reference
restricted to them). -/
def corefSetoid (W : World) : Setoid (Denoting W) := Setoid.ker (fun d => W.ref d.1)

theorem corefSetoid_iff (W : World) (d e : Denoting W) :
    corefSetoid W d e ↔ corefIn W d.1 e.1 := by
  change W.ref d.1 = W.ref e.1 ↔ ∃ b, W.ref d.1 = some b ∧ W.ref e.1 = some b
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp d.2
    exact ⟨b, hb, h.symm.trans hb⟩
  · rintro ⟨b, h1, h2⟩
    rw [h1, h2]

/-- Within one world, co-reference partitions the denoting descriptions. -/
theorem coref_isPartition (W : World) : Setoid.IsPartition (corefSetoid W).classes :=
  Setoid.isPartition_classes _

/-- **Non-denotation is not a co-reference block.**  On *all* descriptions the kernel of the
reference map puts two non-denoting descriptions together (both have reference `none`), but they
do not co-refer — a non-denoting description co-refers with nothing, not even itself. -/
theorem ker_ref_not_coref :
    ∃ (W : World) (d e : Nat), Setoid.ker W.ref d e ∧ ¬ corefIn W d e ∧ ¬ corefIn W d d := by
  refine ⟨⟨fun _ => none, fun _ => false, fun _ _ => false⟩, 0, 1, ?_, ?_, ?_⟩
  · exact Setoid.ker_def.mpr rfl
  · rintro ⟨b, h, -⟩; simp at h
  · rintro ⟨b, h, -⟩; simp at h

/-! ## The answer partition and the polar cells (references) -/

/-- The core's answer partition is the partition induced by the answer function on the
admissible worlds, in the sense of `PriorArt.Partition.answerPartition` — a Groenendijk–Stokhof
partition restricted to the admissible family, with up to three blocks (yes, no, inapplicable). -/
theorem answerSetoid_eq_answerPartition (I : Input) (q : Question) :
    answerSetoid I q = PriorArt.Partition.answerPartition (fun W : {W // Admissible I W} =>
      answerOf I q W.1) := rfl

end Cascade.Correspondence.Partition
