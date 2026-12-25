import CascadeMemory.Correspondence.Harel.Configurations.GuardedMenus
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.FixedPoints.Basic

/-!
# What each menu of guarded tests separates

A menu confuses two distinct configurations exactly when they share their source and neither of their `D` modes is
tested there (`menuEquiv_iff_eq_or`).  This gives the number of blocks on each source (`ncard_blocks`) and the menus
that identify every configuration: those with at least two of the three guards at each source (`separates_iff`,
`card_separating_menus`).  With an unguarded move added to the menu, agreement on single attempts does not decide
agreement on sequences of them (`unguarded_move_needs_sequences`).

`betaClass` is the class of agreement on `A` after every number of `β` steps (`betaClass_eq_iff_iterate`).
`local_beta_families` lists the 40 families on which `A` alone decides the after-answer: any `B` cases beside `(C, G)`
alone or beside `C` cases without it.  In `free_equals_joint_other_occasion` the free product equals the joint range,
while some mixed pair is realized only on a third occasion and the projections do not determine the occasion.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.Configurations.GuardedMenus

open Configurations Cascade.Sufficiency

theorem menuEquiv_iff_eq_or (available : AMode → DMode → Prop) (c c' : Cfg) :
    menuEquiv available c c' ↔
      c = c' ∨ c.1 = c'.1 ∧ ¬ available c.1 c.2 ∧ ¬ available c.1 c'.2 := by
  rw [menuEquiv_iff]
  obtain ⟨a, d⟩ := c
  obtain ⟨a', d'⟩ := c'
  constructor
  · rintro ⟨h, k⟩
    obtain rfl : a = a' := h
    by_cases e : d = d'
    · exact .inl (e ▸ rfl)
    · exact .inr ⟨rfl, fun t => e ((k d t).1 rfl).symm, fun t => e ((k d' t).2 rfl)⟩
  · rintro (h | ⟨h, k, k'⟩)
    · exact h ▸ ⟨rfl, fun _ _ => .rfl⟩
    · exact ⟨h, fun g t => ⟨fun e => (k (e ▸ t)).elim, fun e => (k' (e ▸ t)).elim⟩⟩

theorem ncard_blocks (available : AMode → DMode → Prop) (a : AMode) :
    (Set.range fun d => {d' | menuEquiv available (a, d) (a, d')}).ncard =
      min ({g | available a g}.ncard + 1) 3 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : DMode → Bool, ∀ g, available a g ↔ b g = true :=
    ⟨fun g => decide (available a g), by simp⟩
  have h₁ : (Set.range fun d => {d' | menuEquiv available (a, d) (a, d')}) =
      (fun s : Finset DMode => (s : Set DMode)) '' ↑(Finset.univ.image fun d =>
        Finset.univ.filter fun d' => d = d' ∨ b d = false ∧ b d' = false) := by
    ext s; simp [menuEquiv_iff_eq_or, hb]
  have h₂ : {g | available a g} = ↑(Finset.univ.filter fun g => b g = true) := by ext g; simp [hb]
  rw [h₁, h₂, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Set.ncard_coe_finset]
  clear h₁ h₂ hb
  revert b
  decide

/-- The menu identifies every configuration. -/
def Separates (available : AMode → DMode → Prop) : Prop :=
  ∀ c c', menuEquiv available c c' → c = c'

theorem separates_iff (available : AMode → DMode → Prop) :
    Separates available ↔ ∀ a, 2 ≤ {g | available a g}.ncard := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : AMode → DMode → Bool, ∀ a g, available a g ↔ b a g = true :=
    ⟨fun a g => decide (available a g), by simp⟩
  have h (a) : {g | available a g} = ↑(Finset.univ.filter fun g => b a g = true) := by
    ext g; simp [hb]
  simp only [h, Set.ncard_coe_finset]
  simp only [Separates, menuEquiv_iff_eq_or, hb]
  clear h hb
  revert b
  decide +kernel

theorem card_separating_menus :
    {M : Finset (AMode × DMode) | Separates fun s g => (s, g) ∈ M}.ncard = 16 ∧
      {M : Finset (AMode × DMode) | Minimal (fun M => Separates fun s g => (s, g) ∈ M) M} =
        {M | ∀ a, (Finset.univ.filter fun g => (a, g) ∈ M).card = 2} ∧
      {M : Finset (AMode × DMode) | ∀ a, (Finset.univ.filter fun g => (a, g) ∈ M).card = 2}.ncard
        = 9 := by
  have h (M : Finset (AMode × DMode)) : (Separates fun s g => (s, g) ∈ M) ↔
      ∀ a, 2 ≤ (Finset.univ.filter fun g => (a, g) ∈ M).card := by
    simp [separates_iff, ← Set.ncard_coe_finset]
  simp only [h, Minimal, Set.ncard_eq_toFinset_card', Set.ext_iff, Set.mem_ofPred_eq]
  decide +kernel

theorem unguarded_move_needs_sequences :
    (∀ t ∈ [⟨3, 4, some 5⟩, ⟨3, 4, some 6⟩, βfree],
      cmem 3 (Trans.fire t (ι (.C, .E))).1 = cmem 3 (Trans.fire t (ι (.C, .F))).1) ∧
    cmem 3 (Trans.fire ⟨3, 4, some 5⟩ (βfree.fire (ι (.C, .E))).1).1 ≠
      cmem 3 (Trans.fire ⟨3, 4, some 5⟩ (βfree.fire (ι (.C, .F))).1).1 := by decide

theorem betaClass_eq_iff_iterate (c c' : Cfg) : betaClass c = betaClass c' ↔
    ∀ n, viewA ((fun x => (stepβ x).1)^[n] c) = viewA ((fun x => (stepβ x).1)^[n] c') := by
  have h (x : Cfg) (n : ℕ) : (fun x => (stepβ x).1)^[n + 1] x = (stepβ x).1 :=
    Function.IsFixedPt.iterate (f := fun x => (stepβ x).1) (beta_step_idempotent x) n
  have k : ∀ c c' : Cfg, betaClass c = betaClass c' ↔
      viewA c = viewA c' ∧ viewA (stepβ c).1 = viewA (stepβ c').1 := by decide
  rw [k]
  exact ⟨fun e n => by cases n <;> simp only [h, e, Function.iterate_zero, id], fun e => ⟨e 0, e 1⟩⟩

theorem viewAG_refines_betaClass :
    (∀ c c' : Cfg, viewAG c = viewAG c' → betaClass c = betaClass c') ∧
      (Finset.univ.image viewAG).card = 4 ∧ (Finset.univ.image afterB).card = 2 := by decide

theorem local_beta_families :
    {Γ : Finset Cfg | ∃ f : AMode → Bool, SuffOn (Γ : Set Cfg) afterB viewA f} =
        ↑(Finset.image₂ (· ∪ ·) (Finset.powerset {(.B, .E), (.B, .F), (.B, .G)})
          {∅, {(.C, .G)}, {(.C, .E)}, {(.C, .F)}, {(.C, .E), (.C, .F)}} : Finset (Finset Cfg)) ∧
      {Γ : Finset Cfg | ∃ f : AMode → Bool, SuffOn (Γ : Set Cfg) afterB viewA f}.ncard = 40 := by
  have h : {Γ : Finset Cfg | ∃ f : AMode → Bool, SuffOn (Γ : Set Cfg) afterB viewA f} =
      ↑(Finset.image₂ (· ∪ ·) (Finset.powerset {(.B, .E), (.B, .F), (.B, .G)})
        {∅, {(.C, .G)}, {(.C, .E)}, {(.C, .F)}, {(.C, .E), (.C, .F)}} : Finset (Finset Cfg)) := by
    ext Γ
    rw [Set.mem_ofPred_eq, local_beta_suff_iff]
    simp only [Finset.mem_coe]
    revert Γ
    decide +kernel
  exact ⟨h, by rw [h, Set.ncard_coe_finset]; decide +kernel⟩

theorem free_equals_joint_other_occasion :
    let a : Bool × Bool × Bool → Bool := fun i => i.1
    let d : Bool × Bool × Bool → Bool := fun i => i.2.1
    Set.range (fun p : (Bool × Bool × Bool) × (Bool × Bool × Bool) => (a p.1, d p.2)) =
        Set.range (fun i => (a i, d i)) ∧
      (∃ i j, ∀ k, a k = a i ∧ d k = d j → k ≠ i ∧ k ≠ j) ∧
      ¬ ∃ r : Bool × Bool → Bool × Bool × Bool, ∀ i, r (a i, d i) = i := by
  intro a d
  refine ⟨(free_equals_joint_iff a d).2 fun i j => ⟨(i.1, j.2.1, true), rfl, rfl⟩, by decide, fun ⟨r, h⟩ => ?_⟩
  exact absurd ((h (true, true, true)).symm.trans (h (true, true, false))) (by decide)

end Cascade.Correspondence.Harel.Configurations.GuardedMenus
