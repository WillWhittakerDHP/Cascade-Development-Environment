import Cascade.Observation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Adding an observation to resolve a question

Fix an available observation `s : M → B`, a question `q : M → A` and a further observation `o : M → C`, over a family
`Γ : Set M`.  `Confused Γ s q x y` holds of the pairs of situations that `s` leaves together although their answers
differ.

* `(s, o)` resolves `q` iff `o` separates every confused pair (`resolves_pair_iff`), iff every block of situations with
  the same readings of both has at most one answer (`resolves_pair_iff_outcomes`).  The kernel of `(s, q)` on `Γ` is the
  coarsest refinement of the kernel of `s` that resolves `q` (`joint_kernel_coarsest`).
* An `o` that factors through `s` on `Γ` completes nothing that `s` alone does not resolve
  (`presentation_resolves_iff`).
* Every block of a cell of `s` can keep all the answers of the cell although `o` separates a confused pair
  (`Examples.FourPoint.converse_fails`).
* Neither of two completing observations need be a function of the other (`Examples.XorAxis.not_unique`), and a
  completing observation can leave every answer possible by itself and not refine `s` (`Examples.XorAxis.o₁_silent`).
* On three bits viewed through the first, no one coordinate completes the view for the exclusive or of the other two,
  and both together do (`Examples.TwoCoordinates.no_single_coordinate`).  This is relative to the presentation: a
  recoding can make the exclusive or a coordinate, as `Cascade.Form.Splits.Recoding.XorRecoding.φ` does for two bits.
* A subfamily has no confused pair that the family lacks (`confused_mono`).  How the need for `o` changes with the
  family is shown in `Examples.DifferenceMeasurement.need_changes`.
-/

namespace Cascade.Family.Expansion.Refinement

open Cascade.Observation Cascade.Family

section General

variable {M B C A : Type}

/-! ## 1. Confused pairs -/

/-- `x, y` are **confused** by `s` for `q` on `Γ`: both in the family, same `s`-outcome,
different answers. -/
def Confused (Γ : Set M) (s : M → B) (q : M → A) (x y : M) : Prop :=
  x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ q x ≠ q y

theorem resolves_iff_no_confused {Γ : Set M} {s : M → B} {q : M → A} :
    Resolves Γ s q ↔ ∀ x y, ¬ Confused Γ s q x y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩
    exact hq (h x hx y hy hs)
  · intro h x hx y hy hs
    by_contra hq
    exact h x y ⟨hx, hy, hs, hq⟩

/-! ## 2. Completion -/

theorem resolves_pair_iff {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔ ∀ x y, Confused Γ s q x y → o x ≠ o y := by
  constructor
  · rintro h x y ⟨hx, hy, hs, hq⟩ ho
    exact hq (h x hx y hy (Prod.ext hs ho))
  · intro h x hx y hy he
    by_contra hq
    exact h x y ⟨hx, hy, congrArg Prod.fst he, hq⟩ (congrArg Prod.snd he)

theorem resolves_pair_iff_outcomes {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (∀ x y, Confused Γ s q x y → o x ≠ o y) ↔
      ∀ bc : B × C,
        (Cascade.Answer.Field (restrict Γ fun m => (s m, o m) = bc) q).Subsingleton :=
  resolves_pair_iff.symm.trans resolves_iff_outcomes

/-! ## 3. The least refinement -/

theorem resolves_pair_iff_kernel {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    Resolves Γ (fun m => (s m, o m)) q ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, s x = s y → o x = o y → q x = q y := by
  constructor
  · intro h x hx y hy hs ho
    exact h x hx y hy (Prod.ext hs ho)
  · intro h x hx y hy he
    exact h x hx y hy (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem resolves_self_pair (Γ : Set M) (s : M → B) (q : M → A) :
    Resolves Γ (fun m => (s m, q m)) q :=
  fun _ _ _ _ he => congrArg Prod.snd he

theorem joint_kernel_coarsest {Γ : Set M} {s : M → B} {q : M → A} :
    (∀ x ∈ Γ, ∀ y ∈ Γ, (s x, q x) = (s y, q y) → s x = s y) ∧
    Resolves Γ (fun m => (s m, q m)) q ∧
    ∀ {R : Type} (r : M → R), (∀ x ∈ Γ, ∀ y ∈ Γ, r x = r y → s x = s y) → Resolves Γ r q →
      ∀ x ∈ Γ, ∀ y ∈ Γ, r x = r y → (s x, q x) = (s y, q y) :=
  ⟨fun _ _ _ _ he => congrArg Prod.fst he, resolves_self_pair Γ s q,
   fun _ hr hq x hx y hy he => Prod.ext (hr x hx y hy he) (hq x hx y hy he)⟩

/-! ## 4. Observations that factor through `s` -/

theorem presentation_resolves_iff {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (f : B → C) (hf : ∀ m ∈ Γ, o m = f (s m)) :
    Resolves Γ (fun m => (s m, o m)) q ↔ Resolves Γ s q :=
  ⟨fun h => Resolves.trans (fun x hx y hy e => by simp [hf x hx, hf y hy, e]) h,
    fun h => Resolves.trans (fun _ _ _ _ e => congrArg Prod.fst e) h⟩

/-! ## 5. Blocks that keep every answer of their cell -/

theorem field_sub_eq_of_cover {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (b : B) (c : C)
    (h : ∀ y ∈ Γ, s y = b → ∃ x ∈ Γ, s x = b ∧ o x = c ∧ q x = q y) :
    Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q =
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨⟨hx, hxs⟩, -⟩, rfl⟩
    exact ⟨x, ⟨hx, hxs⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    obtain ⟨x, hx, hxs, hxo, hq⟩ := h y hy hys
    exact ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, hq⟩

end General

/-! ### 5'. One `s`-cell of four points with answers 0,1,0,1;
`o` splits it into points {0,1} (answers 0,1) and {2,3} (answers 0,1). -/

end Cascade.Family.Expansion.Refinement
namespace Cascade.Family.Expansion.Examples.FourPoint
open Cascade.Observation Cascade.Family

def s : Fin 4 → Unit := fun _ => ()
def q : Fin 4 → Bool := fun m => decide (m.val % 2 = 1)
def o : Fin 4 → Bool := fun m => decide (2 ≤ m.val)

theorem cover : ∀ c : Bool, ∀ y : Fin 4, ∃ x : Fin 4, o x = c ∧ q x = q y := by decide

theorem converse_fails :
    (∃ x y, Refinement.Confused Set.univ s q x y ∧ o x ≠ o y) ∧
    ¬ ∃ (b : Unit) (c : Bool),
      (Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q).Nonempty ∧
      Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q ⊂
        Cascade.Answer.Field (restrict Set.univ fun m => s m = b) q := by
  refine ⟨⟨0, 3, ⟨trivial, trivial, rfl, by decide⟩, by decide⟩, ?_⟩
  rintro ⟨b, c, -, hlt⟩
  rw [Refinement.field_sub_eq_of_cover b c (fun y _ _ => by
      obtain ⟨x, hxo, hxq⟩ := cover c y
      exact ⟨x, trivial, rfl, hxo, hxq⟩)] at hlt
  exact hlt.ne rfl

end Cascade.Family.Expansion.Examples.FourPoint

/-! ## 6. The completing observation is not unique -/

namespace Cascade.Family.Expansion.Examples.XorAxis
open Cascade.Observation Cascade.Family

def s : Bool × Bool → Bool := Prod.fst
def q : Bool × Bool → Bool := fun m => xor m.1 m.2
def o₁ : Bool × Bool → Bool := Prod.snd

/-! Two axes complete `s`: the second coordinate `o₁`, and the question `q` itself (the xor of the
two coordinates), which always does (`Refinement.resolves_self_pair`).  Neither is a function of the other. -/

theorem completes₁ : Resolves Set.univ (fun m => (s m, o₁ m)) q := by
  rintro ⟨a, b⟩ - ⟨c, d⟩ - h
  simp only [s, o₁, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem q_not_through_o₁ : ¬ ∃ f : Bool → Bool, ∀ m, q m = f (o₁ m) := by
  rintro ⟨f, hf⟩
  have h1 := hf (false, false)
  have h2 := hf (true, false)
  simp only [o₁, q] at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

theorem o₁_not_through_q : ¬ ∃ f : Bool → Bool, ∀ m, o₁ m = f (q m) := by
  rintro ⟨f, hf⟩
  have h1 := hf (false, false)
  have h2 := hf (true, true)
  simp only [o₁, q] at h1 h2
  rw [show xor true true = xor false false from rfl, ← h1] at h2
  exact absurd h2 (by decide)

theorem not_constant {C : Type} (c : C) : ¬ Resolves Set.univ (fun m => (s m, c)) q := by
  intro h
  have := h (false, false) trivial (false, true) trivial rfl
  exact absurd this (by decide)

theorem joint_kernels_equal (x y : Bool × Bool) :
    ((s x, o₁ x) = (s y, o₁ y) ↔ (s x, q x) = (s y, q y)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem not_unique :
    Resolves Set.univ (fun m => (s m, o₁ m)) q ∧ Resolves Set.univ (fun m => (s m, q m)) q ∧
    (¬ ∃ f : Bool → Bool, ∀ m, q m = f (o₁ m)) ∧ (¬ ∃ f : Bool → Bool, ∀ m, o₁ m = f (q m)) ∧
    (∀ (C : Type) (c : C), ¬ Resolves Set.univ (fun m => (s m, c)) q) :=
  ⟨completes₁, Refinement.resolves_self_pair Set.univ s q, q_not_through_o₁, o₁_not_through_q,
    fun _ c => not_constant c⟩

theorem o₁_silent :
    (∀ c, Cascade.Answer.Field (restrict Set.univ fun m => o₁ m = c) q = Set.univ) ∧ ¬ Resolves Set.univ o₁ s :=
  ⟨fun c => Set.eq_univ_of_forall fun a => ⟨(xor a c, c), ⟨trivial, rfl⟩, by simp [q]⟩,
    fun h => absurd (h (false, false) trivial (true, false) trivial rfl) (by decide)⟩

end Cascade.Family.Expansion.Examples.XorAxis

/-! ## 7. A distinction no single coordinate makes -/

namespace Cascade.Family.Expansion.Examples.TwoCoordinates
open Cascade.Observation

theorem no_single_coordinate :
    (∀ i, ¬ Resolves Set.univ (fun m : Fin 3 → Bool => (m 0, m i)) (fun m => xor (m 1) (m 2))) ∧
      Resolves Set.univ (fun m : Fin 3 → Bool => (m 0, m 1, m 2)) (fun m => xor (m 1) (m 2)) := by
  simp only [Resolves, Set.mem_univ, true_imp_iff]; decide

end Cascade.Family.Expansion.Examples.TwoCoordinates

namespace Cascade.Family.Expansion.Refinement
open Cascade.Observation Cascade.Family

/-! ## 8. Restriction

On a subfamily there are no new confused pairs, so completion and any other resolution survive there
(`Cascade.Reference.Kinds.DegreesOfFreedom.resolves_antitone`), and an observation that separates none on the family
separates none on the subfamily. -/

section Restriction

variable {M B C A : Type}

theorem confused_mono {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {s : M → B} {q : M → A} {x y : M}
    (hc : Confused Γ' s q x y) : Confused Γ s q x y :=
  ⟨h hc.1, h hc.2.1, hc.2.2⟩

end Restriction

end Cascade.Family.Expansion.Refinement
