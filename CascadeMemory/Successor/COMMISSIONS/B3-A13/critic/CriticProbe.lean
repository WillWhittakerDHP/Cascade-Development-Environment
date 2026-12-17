import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Cascade.Answer.Field
import COMMISSIONS.«B3-A13».state.Bridge
import COMMISSIONS.«B3-A13».state.Change
import COMMISSIONS.«B3-A13».state.ChangeReplacementBoundaries
import COMMISSIONS.«B3-A13».state.Replacement
import COMMISSIONS.«B3-A13».state.Views

open B3A13.Change (before present present_sufficient_iff revise reviseFB update)
open B3A13.Replacement (Config install repair repairRole)
open B3A13.Views (Isolates isolating_injects profile)


/-!
# B3-A13 critic probe

Independent probe of `COMMISSIONS/B3-A13/state/{Change,Views,Replacement}.lean`.  Nothing here is
adopted.  The probe first restated the few definitions it needed; it now imports the reviewed
modules, and the theorems it proved that `state/Bridge.lean` re-proved on the modules' own
definitions (`revise_union`, the sufficiency direction of `change_explains_revision_iff_refl`,
`present_sufficient_iff`, `isolating_injects`, `runRepairs`, `one_step_separates`,
`shelf_invisible_under_repairs`) are declared there once and cited here by name.

* §1 Change: the module's `revise` is pointwise too; a revision with a fallback is not; change
  explains every narrowing under a reflexive law; dated but *conflicting* grounds remain
  order-dependent under a recency revision; **the present is a sufficient summary for later
  revisions of the past exactly when the law is backward-deterministic** (`present_sufficient_iff`).
* §2 Views: separation forces an injection `S ↪ Σ i, L i` (cost bound); **two views glue for every
  compatible pair exactly when their square is a weak pullback** (`glue_two_iff`); a three-point
  carrier and the module's own `Coupled` law both break two-view gluing.
* §3 Replacement: `install` can create double occupancy; role-addressed repair does not commute with
  installation; under {repair, install} one step of role observation separates configurations
  (the configuration is the Nerode state); under repairs alone a shelf spare is invisible.
-/

set_option autoImplicit false

namespace B3A13.CriticProbe

/-! ## §1 Change -/
section Change
variable {W : Type}


/-- **A revision with a fallback is not pointwise.**  This is where KM revision and update differ. -/
theorem reviseFB_not_pointwise :
    reviseFB ({0, 1} : Set (Fin 3)) {1, 2} ≠ reviseFB {0} {1, 2} ∪ reviseFB {1} {1, 2} := by
  have h1 : ({0, 1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
  have h2 : ({0} ∩ {1, 2} : Set (Fin 3)) = ∅ := by ext x; fin_cases x <;> simp
  have h3 : ({1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
  simp only [reviseFB, h1, h2, h3, Set.singleton_nonempty, if_true, Set.not_nonempty_empty,
    if_false]
  intro h
  have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := by rw [h]; simp
  simp at this


/-- **Dated grounds that conflict are still order-dependent** under a revision that must accept the
latest ground.  Both grounds concern the *earlier* time, so dating does not remove the order
dependence; it is A10's "we were wrong", which needs a resolution policy. -/
theorem dated_conflict_order_dependent :
    reviseFB (reviseFB (Set.univ : Set (Bool × Bool)) (before {true}))
        (before {false}) ≠
      reviseFB (reviseFB (Set.univ : Set (Bool × Bool)) (before {false})) (before {true}) := by
  have ne : ∀ b : Bool, ((Set.univ : Set (Bool × Bool)) ∩ before {b}).Nonempty :=
    fun b => ⟨(b, b), trivial, rfl⟩
  have em1 : (before {true} ∩ before {false} : Set (Bool × Bool)) = ∅ := by
    ext ⟨x, y⟩; cases x <;> simp [before]
  have em2 : (before {false} ∩ before {true} : Set (Bool × Bool)) = ∅ := by
    ext ⟨x, y⟩; cases x <;> simp [before]
  have hT : reviseFB (Set.univ : Set (Bool × Bool)) (before {true}) = before {true} := by
    rw [reviseFB, if_pos (ne true), Set.univ_inter]
  have hF : reviseFB (Set.univ : Set (Bool × Bool)) (before {false}) = before {false} := by
    rw [reviseFB, if_pos (ne false), Set.univ_inter]
  rw [hT, hF, reviseFB, reviseFB, em1, em2]
  simp only [Set.not_nonempty_empty, if_false]
  intro h
  have : ((false, false) : Bool × Bool) ∈ before ({true} : Set Bool) := by
    rw [← h]; rfl
  simp [before] at this


/-- The module's `onlyBook` law is not backward-deterministic, which is all that
`Table.present_forgets_past` exhibits. -/
theorem onlyBook_not_backward :
    ¬ ∀ w v w' : Bool × Bool, (w'.2 = w.2) → (w'.2 = v.2) → w = v := by
  intro h
  have := h (true, false) (false, false) (true, false) rfl rfl
  simp at this

end Change

/-! ## §2 Views -/
section Views
open Cascade.Answer
variable {W ι : Type} {L : ι → Type}


theorem isolating_card [Finite W] [Finite ι] [∀ i, Finite (L i)] (S : Set W)
    (v : ∀ i, W → L i) (h : ∀ w ∈ S, Isolates S v w) :
    S.ncard ≤ Nat.card (Σ i, L i) := by
  obtain ⟨f, hf⟩ := isolating_injects S v h
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f hf

/-- **Two-view gluing is the weak-pullback condition.**  Given a common coarsening
`f₁ ∘ v₁ = f₂ ∘ v₂` (the "overlap"), every pair of individually realisable local attributions
agreeing on the overlap is the profile of some admissible attribution iff every pair of admissible
conditions agreeing on the overlap is matched by one admissible condition.  A12's `glue_two` is
the case of restrictions of a free product, and A12 `Hiding.bc_iff_weakPullback` is the same
condition. -/
theorem glue_two_iff {L₁ L₂ L₀ : Type} (S : Set W) (v₁ : W → L₁) (v₂ : W → L₂) (f₁ : L₁ → L₀)
    (f₂ : L₂ → L₀) :
    (∀ (e₁ : Set L₁) (e₂ : Set L₂), e₁ ⊆ v₁ '' S → e₂ ⊆ v₂ '' S → f₁ '' e₁ = f₂ '' e₂ →
        ∃ G ⊆ S, v₁ '' G = e₁ ∧ v₂ '' G = e₂) ↔
      (∀ x ∈ S, ∀ y ∈ S, f₁ (v₁ x) = f₂ (v₂ y) → ∃ z ∈ S, v₁ z = v₁ x ∧ v₂ z = v₂ y) := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨G, hG, h1, h2⟩ := h {v₁ x} {v₂ y} (by simpa using ⟨x, hx, rfl⟩)
      (by simpa using ⟨y, hy, rfl⟩) (by simp [hxy])
    have : v₁ x ∈ v₁ '' G := h1 ▸ rfl
    obtain ⟨z, hz, hzx⟩ := this
    have : v₂ z ∈ ({v₂ y} : Set L₂) := h2 ▸ ⟨z, hz, rfl⟩
    exact ⟨z, hG hz, hzx, this⟩
  · intro h e₁ e₂ h1 h2 hc
    refine ⟨{z | z ∈ S ∧ v₁ z ∈ e₁ ∧ v₂ z ∈ e₂}, fun z hz => hz.1, ?_, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hz.2.1
      · intro l hl
        obtain ⟨x, hx, rfl⟩ := h1 hl
        have : f₁ (v₁ x) ∈ f₂ '' e₂ := hc ▸ ⟨v₁ x, hl, rfl⟩
        obtain ⟨m, hm, hfm⟩ := this
        obtain ⟨y, hy, rfl⟩ := h2 hm
        obtain ⟨z, hz, hzx, hzy⟩ := h x hx y hy hfm.symm
        exact ⟨z, ⟨hz, hzx ▸ hl, hzy ▸ hm⟩, hzx⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩; exact hz.2.2
      · intro m hm
        obtain ⟨y, hy, rfl⟩ := h2 hm
        have : f₂ (v₂ y) ∈ f₁ '' e₁ := hc.symm ▸ ⟨v₂ y, hm, rfl⟩
        obtain ⟨l, hl, hfl⟩ := this
        obtain ⟨x, hx, rfl⟩ := h1 hl
        obtain ⟨z, hz, hzx, hzy⟩ := h x hx y hy hfl
        exact ⟨z, ⟨hz, hzx ▸ hl, hzy ▸ hm⟩, hzy⟩

/-- **Two non-permuting partitions of three conditions do not glue**, although their only common
coarsening is trivial, so every pair of nonempty local attributions "agrees on the overlap". -/
theorem three_no_glue :
    ¬ ∀ x ∈ (Set.univ : Set (Fin 3)), ∀ y ∈ (Set.univ : Set (Fin 3)),
      (fun _ : Bool => ()) (decide (x = 2)) = (fun _ : Bool => ()) (decide (y = 0)) →
      ∃ z ∈ (Set.univ : Set (Fin 3)), decide (z = 2) = decide (x = 2) ∧
        decide (z = 0) = decide (y = 0) := by
  intro h
  obtain ⟨z, -, h1, h2⟩ := h 2 trivial 0 trivial rfl
  fin_cases z <;> simp_all

/-- **The module's own `Coupled` law breaks two-organization gluing.**  On `S = {g | g 0 = g 1}`
the two single-constituent organizations have an empty overlap, so A12's compatibility holds for
"constituent 0 is true" and "constituent 1 is false"; no admissible condition matches them. The law
that makes `{0}` sufficient (`Coupled.separates`) is the same law that destroys `glue_two`. -/
theorem coupled_no_glue :
    ¬ ∀ x ∈ ({g | g 0 = g 1} : Set (Fin 2 → Bool)), ∀ y ∈ ({g | g 0 = g 1} : Set (Fin 2 → Bool)),
      (fun _ : Bool => ()) (x 0) = (fun _ : Bool => ()) (y 1) →
      ∃ z ∈ ({g | g 0 = g 1} : Set (Fin 2 → Bool)), z 0 = x 0 ∧ z 1 = y 1 := by
  intro h
  obtain ⟨z, hz, h1, h2⟩ := h (fun _ => true) rfl (fun _ => false) rfl rfl
  simp only [Set.mem_setOf_eq] at hz
  rw [hz, h2] at h1; exact Bool.false_ne_true h1

end Views

/-! ## §3 Replacement -/
section Replacement
variable {R K V : Type}


/-- **`install` does not evict**: one pump can come to occupy two roles. -/
theorem install_double_occupancy :
    let σ : Config Bool (Fin 2) Bool := ⟨fun r => if r then 1 else 0, fun _ => true⟩
    Function.Injective σ.occ ∧ ¬ Function.Injective (install true 0 σ).occ := by
  refine ⟨fun a b h => ?_, fun h => ?_⟩
  · cases a <;> cases b <;> simp_all
  · exact absurd (h (a₁ := true) (a₂ := false) (by simp [install])) (by decide)


/-- **Role-addressed repair does not commute with installation**: commutation in the module is a
property of constituent-addressed operations, not of "condition versus organization". -/
theorem repairRole_install_not_comm :
    let start : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![false, true]⟩
    repairRole () true (install () 1 start) ≠ install () 1 (repairRole () true start) := by
  intro start h
  have := congrArg (fun σ : Config Unit (Fin 2) Bool => σ.cond 0) h
  simp [repairRole, repair, install, start] at this


end Replacement

end B3A13.CriticProbe

#print axioms B3A13.Change.present_sufficient_iff
#print axioms B3A13.CriticProbe.glue_two_iff
#print axioms B3A13.CriticProbe.isolating_card
#print axioms B3A13.Replacement.one_step_separates
#print axioms B3A13.Replacement.shelf_invisible_under_repairs
#print axioms B3A13.CriticProbe.dated_conflict_order_dependent
#print axioms B3A13.CriticProbe.repairRole_install_not_comm
#print axioms B3A13.CriticProbe.coupled_no_glue
#print axioms B3A13.CriticProbe.three_no_glue
#print axioms B3A13.CriticProbe.reviseFB_not_pointwise
