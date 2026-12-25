import CascadeMemory.State.Operations.FormationQualificationSuccession

/-!
# Summaries that suffice for composition

* `factors_iff_contexts_agree`: composition with every context factors through a summary iff cases with equal summaries
  compose alike in every context.  Only the supplied contexts are compared: two graphs that connect the same vertices
  can be separated by deleting an edge
  (`Dynamics.FutureEquivalence.EdgeDeletion.Examples.ChainTriangle.deletion_separates`).
* For two binary channels A and B composed with a third, C, the count of active channels suffices when C is free
  (`count_suffices_for_free_join`).  When C mirrors A, a summary suffices iff it is injective on the four cases
  (`mirror_summary_suffices_iff`), as A with the count is (`keeping_A_and_count_suffices`) and the count alone is not
  (`count_loses_compatibility`).
-/

namespace Cascade.State.Operations.Composition

open Cascade.Observation

theorem factors_iff_contexts_agree {X S C V : Type} (cases : Set X) (summary : X → S)
    (compose : X → C → Option V) :
    (∃ run : S → C → Option V, ∀ x ∈ cases, ∀ c, run (summary x) c = compose x c) ↔
    (∀ x ∈ cases, ∀ y ∈ cases, summary x = summary y → ∀ c, compose x c = compose y c) := by
  constructor
  · rintro ⟨run, hr⟩ x hx y hy he c
    rw [← hr x hx c, ← hr y hy c, he]
  · intro agree
    have resolves : Resolves cases summary compose := by
      intro x hx y hy he
      exact funext (agree x hx y hy he)
    obtain ⟨run, hr⟩ := (resolves_iff_factor.mp resolves)
    exact ⟨run, fun x hx c => congrFun (hr x hx).symm c⟩

/-- Whether the channels A and B are active. -/
abbrev PairState := Bool × Bool

/-- The count of active channels when C is not coupled to A and B: every combination is admitted. -/
def freeJoin (x : PairState) (c : Bool) : Option Nat := some (pairCount x + c.toNat)

theorem count_suffices_for_free_join :
    ∃ run : Nat → Bool → Option Nat, ∀ x c, run (pairCount x) c = freeJoin x c :=
  ⟨fun n c => some (n + c.toNat), fun _ _ => rfl⟩

theorem free_join_agreement_iff (x y : PairState) :
    freeJoin x = freeJoin y ↔ pairCount x = pairCount y := by
  constructor
  · intro h
    simpa [freeJoin] using congrFun h false
  · intro h
    funext c
    simp [freeJoin, h]

/-- The combinations in which C mirrors A. -/
def admitted : Set (PairState × Bool) := Cascade.Assembly.join Set.univ Set.univ
  (fun x c => c = x.1)

/-- The count of active channels when C mirrors A, and `none` for a combination that is not admitted. -/
def mirrorJoin (x : PairState) (c : Bool) : Option Nat :=
  if c = x.1 then some (pairCount x + c.toNat) else none

theorem mirrorJoin_admitted (x : PairState) (c : Bool) :
    (mirrorJoin x c).isSome = true ↔ (x, c) ∈ admitted := by
  cases x with
  | mk a b => cases a <;> cases b <;> cases c <;> simp [mirrorJoin, admitted, Cascade.Assembly.join]

theorem mirror_responses_injective : Function.Injective mirrorJoin := by
  rintro ⟨a, b⟩ ⟨d, e⟩ h
  have off := congrFun h false
  have on := congrFun h true
  cases a <;> cases b <;> cases d <;> cases e <;> simp_all [mirrorJoin, pairCount, countOn]

theorem mirror_summary_suffices_iff {S : Type} (summary : PairState → S) :
    (∃ run : S → Bool → Option Nat, ∀ x c, run (summary x) c = mirrorJoin x c) ↔ Function.Injective summary := by
  have h := factors_iff_contexts_agree Set.univ summary mirrorJoin
  simp only [Set.mem_univ, true_implies] at h
  exact h.trans ⟨fun h x y e => mirror_responses_injective (funext (h x y e)), fun h x y e c => by rw [h e]⟩

theorem count_loses_compatibility :
    ¬ ∃ run : Nat → Bool → Option Nat, ∀ x c, run (pairCount x) c = mirrorJoin x c :=
  fun h => absurd ((mirror_summary_suffices_iff _).1 h (a₁ := (true, false)) (a₂ := (false, true)) rfl) (by decide)

theorem keeping_A_and_count_suffices :
    ∃ run : (Bool × Nat) → Bool → Option Nat, ∀ x c, run (x.1, pairCount x) c = mirrorJoin x c :=
  (mirror_summary_suffices_iff fun x => (x.1, pairCount x)).2 (by decide)

end Cascade.State.Operations.Composition
