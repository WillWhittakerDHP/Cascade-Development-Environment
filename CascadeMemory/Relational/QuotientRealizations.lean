import Cascade.Relational
import CascadeMemory.Excursion.Confinement.ConfinedRoutes
import Mathlib.Data.Set.Subsingleton

/-!
# What a relation between classes says about routes between their members

Fix a map `r` and a relation `T` on its values that is the image of some relation along `r`.  Many relations `R` have
`push r R = T`, and they differ in which classes a route of `R` joins.  The largest, `pull r T`, joins every occupied
class to each class reached from it by `T` (`push_rtc_pull_iff`), so a pair is possible exactly then
(`possible_iff`).  Another joins only an occupied class to itself and the ends of a walk of `T` whose inner classes have
one member each (`exists_lower_realization`); such walks lift to every `R`, so these are the pairs joined in all of them
(`entailed_iff`).  The remaining pairs depend on `R`.

A step inside a class gives a step of the class to itself, so a cycle of classes need not come from a cycle of members
(`self_step_without_cycle`).
-/

set_option autoImplicit false

namespace Cascade.Relational.Realizations

open Relation Excursion.Confinement

variable {X Y : Type} {r : X → Y} {T : Y → Y → Prop} {y z : Y}

theorem push_pull_eq (hT : ∃ R, push r R = T) : push r (pull r T) = T := by
  obtain ⟨R, rfl⟩ := hT
  ext y z
  exact ⟨fun ⟨_, _, hy, hz, h⟩ => hy ▸ hz ▸ h, fun ⟨a, b, hy, hz, h⟩ => ⟨a, b, hy, hz, a, b, rfl, rfl, h⟩⟩

theorem push_rtc_pull_iff (hT : ∃ R, push r R = T) :
    push r (ReflTransGen (pull r T)) y z ↔ y ∈ Set.range r ∧ ReflTransGen T y z := by
  constructor
  · rintro ⟨a, b, rfl, rfl, h⟩
    exact ⟨⟨a, rfl⟩, ReflTransGen.lift r (fun _ _ h => h) _ _ h⟩
  · rintro ⟨⟨a, rfl⟩, h⟩
    induction h with
    | refl => exact ⟨a, a, rfl, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨a', b, ha, rfl, hb⟩ := ih
      obtain ⟨_, c, -, rfl, -⟩ := (push_pull_eq hT).symm ▸ h
      exact ⟨a', c, ha, rfl, hb.tail h⟩

theorem possible_iff (hT : ∃ R, push r R = T) :
    (∃ R, push r R = T ∧ push r (ReflTransGen R) y z) ↔ y ∈ Set.range r ∧ ReflTransGen T y z := by
  refine ⟨?_, fun h => ⟨_, push_pull_eq hT, (push_rtc_pull_iff hT).2 h⟩⟩
  rintro ⟨R, rfl, a, b, rfl, rfl, h⟩
  exact ⟨⟨a, rfl⟩, Abstraction.zoom_path R r h⟩

theorem push_rtc_of_forced {R : X → X → Prop}
    (h : y = z ∧ y ∈ Set.range r ∨ Exc {y | (r ⁻¹' {y}).Nontrivial} (push r R) y z) :
    push r (ReflTransGen R) y z := by
  rcases h with ⟨rfl, a, rfl⟩ | ⟨_, ⟨a, b, rfl, rfl, hR⟩, h⟩
  · exact ⟨a, a, rfl, rfl, .refl⟩
  · induction h with
    | refl => exact ⟨a, b, rfl, rfl, .single hR⟩
    | tail _ h ih =>
      obtain ⟨a', c, ha, hc, hac⟩ := ih
      obtain ⟨hn, d, e, hd, rfl, hde⟩ := h
      exact ⟨a', e, ha, rfl, hac.tail (Set.not_nontrivial_iff.1 hn hd hc ▸ hde)⟩

theorem exists_lower_realization (hT : ∃ R, push r R = T) : ∃ R, push r R = T ∧ ∀ y z,
    push r (ReflTransGen R) y z → y = z ∧ y ∈ Set.range r ∨ Exc {y | (r ⁻¹' {y}).Nontrivial} T y z := by
  have ports (y : Set.range r) : ∃ a d, r a = y ∧ r d = y ∧ (a = d → ¬ (r ⁻¹' {y.1}).Nontrivial) := by
    by_cases hn : (r ⁻¹' {y.1}).Nontrivial
    · obtain ⟨a, ha, d, hd, h⟩ := hn; exact ⟨a, d, ha, hd, fun e => (h e).elim⟩
    · obtain ⟨a, ha⟩ := y.2; exact ⟨a, a, ha, ha, fun _ => hn⟩
  choose arr dep harr hdep hne using ports
  refine ⟨fun a b => ∃ y z : Set.range r, T y z ∧ a = dep y ∧ b = arr z, ?_, ?_⟩
  · ext y z
    constructor
    · rintro ⟨_, _, rfl, rfl, y, z, h, rfl, rfl⟩; rwa [hdep, harr]
    · intro h
      obtain ⟨R, rfl⟩ := hT
      obtain ⟨a, b, rfl, rfl, -⟩ := id h
      exact ⟨_, _, hdep ⟨_, a, rfl⟩, harr ⟨_, b, rfl⟩, _, _, h, rfl, rfl⟩
  · rintro _ _ ⟨a, b, rfl, rfl, h⟩
    rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · exact .inl ⟨rfl, b, rfl⟩
    suffices ∃ z, b = arr z ∧ Exc {y | (r ⁻¹' {y}).Nontrivial} T (r a) z by
      obtain ⟨z, rfl, e⟩ := this; rw [harr]; exact .inr e
    clear * - h hdep harr hne
    induction h with
    | single h => obtain ⟨y, z, h, rfl, rfl⟩ := h; exact ⟨z, rfl, z, hdep y ▸ h, .refl⟩
    | tail _ h ih =>
      obtain ⟨w, e, x, hx, hw⟩ := ih
      obtain ⟨y, z, h, rfl, rfl⟩ := h
      obtain rfl : y = w := Subtype.ext ((hdep y).symm.trans ((congrArg r e).trans (harr w)))
      exact ⟨z, rfl, x, hx, hw.tail ⟨hne y e.symm, h⟩⟩

theorem entailed_iff (hT : ∃ R, push r R = T) :
    (∀ R, push r R = T → push r (ReflTransGen R) y z) ↔
      y = z ∧ y ∈ Set.range r ∨ Exc {y | (r ⁻¹' {y}).Nontrivial} T y z :=
  ⟨fun h => let ⟨R, hR, hl⟩ := exists_lower_realization hT; hl y z (h R hR),
    fun h _ hR => push_rtc_of_forced (hR.symm ▸ h)⟩

theorem self_step_without_cycle : ∃ R : Bool → Bool → Prop,
    TransGen (push (fun _ => ()) R) () () ∧ ∀ a, ¬ TransGen R a a := by
  refine ⟨fun a b => a = false ∧ b = true, .single ⟨false, true, rfl, rfl, rfl, rfl⟩, fun a h => ?_⟩
  obtain ⟨_, h1, -⟩ := TransGen.head'_iff.1 h
  obtain ⟨_, -, h2⟩ := TransGen.tail'_iff.1 h
  exact Bool.noConfusion (h1.1.symm.trans h2.2)

end Cascade.Relational.Realizations
