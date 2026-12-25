import CascadeMemory.Abstraction.Bridges.UnmediatedSteps
import CascadeMemory.Abstraction.Bridges.Examples.HypothesisLimits
import Mathlib.Data.Fin.VecNotation
import Organization.Incidence

/-!
# Crossings under splits and merges

A crossing counts in the direction of the step (`oneWay_crossing`), and for a symmetric relation this is uniqueness of
the undirected edge (`uniqueCrossing_iff_sym2`). The simple quotient does not determine whether a crossing is unmediated
(`quotient_forgets_crossings`). Merging or splitting changes which pairs are linked, share a whole or are mediated
(`path_merge_wholes`, `split_mediates`, `split_member_separates`). Strong blocks along the coarse routes are not
necessary for an unmediated step to stay unmediated (`deadEnd_block`), and an implication between the two verdicts does
not make coarse detours lift (`detour_without_lift`).
-/

set_option autoImplicit false

namespace Cascade.Abstraction.Bridges

open Relation

theorem uniqueCrossing_iff_sym2 {V β : Type*} {R : V → V → Prop} {f : V → β} {u v : V} (hR : ∀ a b, R a b → R b a)
    (hne : f u ≠ f v) : UniqueCrossing R f u v ↔ ∀ a b, R a b →
      (f a = f u ∧ f b = f v ∨ f a = f v ∧ f b = f u) → s(a, b) = s(u, v) := by
  constructor
  · rintro h a b hab (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨rfl, rfl⟩ := h a b hab h1 h2; rfl
    · obtain ⟨rfl, rfl⟩ := h b a (hR _ _ hab) h2 h1; exact Sym2.eq_swap
  · intro h a b hab h1 h2
    obtain h | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 (h a b hab (.inl ⟨h1, h2⟩))
    exacts [h, absurd h1.symm hne]

theorem adjUnmediated_of_cut {V : Type*} {R : V → V → Prop} {u v : V} (S : V → Prop)
    (h : ∀ a b, R a b ∧ S a ∧ ¬ S b ↔ a = u ∧ b = v) : AdjUnmediated R u v :=
  adjUnmediated_iff_leavingArcs.2 ⟨{a | S a}, Set.ext fun ⟨a, b⟩ => (h a b).trans (by simp)⟩

theorem quotient_forgets_crossings : coarseGraph pathG f1 = coarseGraph ⊤ f1 ∧
    (∀ b, BlockStrong pathG.Adj f1 b ∧ BlockStrong (⊤ : SimpleGraph (Fin 3)).Adj f1 b) ∧
    pathG.IsBridge s(0, 1) ∧ ¬ (⊤ : SimpleGraph (Fin 3)).IsBridge s(0, 1) :=
  ⟨by ext b c; revert b c; decide, fun b => ⟨path_merge_not_adj.1 b, C1_blocks b⟩, path_isBridge,
    triangle_not_isBridge 0 1⟩

theorem oneWay_crossing :
    let R : Fin 3 → Fin 3 → Prop := fun a b => (a, b) ∈ ({(0, 1), (1, 2), (2, 1), (2, 0)} : Finset _)
    (∀ b, BlockStrong R f1 b) ∧ R 2 0 ∧ UniqueCrossing R f1 0 1 ∧ AdjUnmediated R 0 1 ∧
      ¬ AdjUnmediated (SymmGen R) 0 1 :=
  ⟨fun b => blockStrong_of_complete (by revert b; decide), by decide, by decide,
    adjUnmediated_of_cut (· = 0) (by decide),
    not_adjUnmediated_of_steps (c := 2) (by decide) (.inr (by decide)) (.inr (by decide))⟩

theorem path_merge_wholes (e : Bool) :
    let R : Fin 5 → Fin 5 → Prop := fun a b =>
      a.val + 1 = b ∨ b.val + 1 = a ∨ e = true ∧ (a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1)
    let f : Fin 5 → Fin 4 := ![0, 1, 2, 1, 3]
    ((∀ b, BlockStrong R f b) ↔ e = true) ∧ UniqueCrossing R f 0 1 ∧ AdjUnmediated R 0 1 ∧
      AdjUnmediated (Coarse R f) (f 0) (f 1) ∧ (R 1 3 ↔ e = true) ∧ f 1 = f 3 ∧ ¬ R 0 3 ∧
      (∀ w, ¬ (R 0 w ∧ R w 4)) ∧ Coarse R f (f 0) (f 1) ∧ Coarse R f (f 1) (f 4) := by
  intro R f
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · by_contra he
    refine not_rtg_of_closed (· = 1) rfl (by decide) ?_ (h 1 1 3 (by decide) (by decide))
    rintro a b rfl ⟨h, -, hb⟩
    simp only [R, he] at h
    revert b; decide
  · rintro rfl b
    exact blockStrong_of_complete (by revert b; decide)
  · cases e <;> exact ⟨by decide, adjUnmediated_of_cut (· = 0) (by decide), adjUnmediated_of_cut (· = 0) (by decide),
      by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem split_mediates : let R : Fin 3 → Fin 3 → Prop := fun a b => (a, b) ∈ ({(0, 1), (0, 2), (2, 1)} : Finset _)
    AdjUnmediated (Coarse R f3) (f3 0) (f3 1) ∧ ¬ AdjUnmediated R 0 1 ∧ ¬ UniqueCrossing R f3 0 1 :=
  ⟨adjUnmediated_of_no_third (by decide) (by decide) (by decide),
    not_adjUnmediated_of_steps (c := 2) (by decide) (by decide) (by decide), by decide⟩

theorem split_member_separates : let I : Unit → Bool → Prop := fun _ _ => True
    Relation.Map (· = · : Bool → Bool → Prop) (fun _ => ()) id = I ∧
      Organization.Incidence.ShareM I false true ∧
      ¬ Organization.Incidence.ShareM (· = · : Bool → Bool → Prop) false true :=
  ⟨by ext _ w; simp [Relation.Map], ⟨(), trivial, trivial⟩, by simp [Organization.Incidence.ShareM]⟩

theorem deadEnd_block : let G := finGraph (n := 4) {(0, 1), (1, 0), (0, 2), (2, 0)} (by decide) (by decide)
    DelArc (coarseGraph G f2).Adj (f2 0) (f2 1) (f2 0) (f2 2) ∧ ¬ BlockStrong G.Adj f2 (f2 2) ∧
      G.IsBridge s(0, 1) ∧ (coarseGraph G f2).IsBridge s(f2 0, f2 1) := by
  intro G
  refine ⟨by decide, fun h => not_rtg_of_closed (· = 2) rfl (by decide) ?_ (h 2 3 rfl rfl),
    ((adjUnmediated_iff_isBridge _ _ _).1 (adjUnmediated_of_cut (· ≠ 1) (by decide))).2,
    ((adjUnmediated_iff_isBridge _ _ _).1 (adjUnmediated_of_cut (· ≠ 1) (by decide))).2⟩
  decide

theorem detour_without_lift :
    let R : Fin 5 → Fin 5 → Prop := fun a b => (a, b) ∈ ({(0, 1), (0, 2), (2, 1), (0, 3), (4, 1)} : Finset _)
    let f : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
    ¬ AdjUnmediated R 0 1 ∧ DelArc (Coarse R f) (f 0) (f 1) (f 0) 3 ∧ DelArc (Coarse R f) (f 0) (f 1) 3 (f 1) ∧
      (∀ p, R 0 p → f p = 3 → p = 3) ∧ ¬ ReflTransGen R 3 1 := by
  intro R f
  exact ⟨not_adjUnmediated_of_steps (c := 2) (by decide) (by decide) (by decide), by decide, by decide, by decide,
    not_rtg_of_closed (· = 3) rfl (by decide) (by decide)⟩

end Cascade.Abstraction.Bridges
