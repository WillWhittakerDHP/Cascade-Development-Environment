import CascadeMemory.Histories.Time.Followers
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# An edit of one part and a change of what it is supplied with, in either order

A pair consists of a source and a receiver.  The value of the receiver has a constitution `β` and a level `ρ`, and in a
formed pair (`Joint`) the level is the one that the source supplies.  An edit leaves the source as it is and changes the
constitution by a relation `W` between the old constitution, the level and the new constitution (`edit`), for example by
a function of the constitution under a guard that reads the constitution and the level.  A change of supply is a step
of the source, at which the receiver takes the new level with its constitution kept (`supply`).  Both are joint steps
of the two parts (`pairStep`), and the receiver may reach every formed value with the constitution and the level
required.  If `Op` leads from formed values to formed values, a change of supply is `followStep` with the receiver as
the follower (`supply_eq_followStep`).  The converse of an edit is an edit, and that of a change of supply is a change
of supply (`flip_edit`, `flip_supply`).

* Between two pairs, the edit can come first exactly when `W` allows it and the new constitution has a formed value,
  both at the old level (`edit_supply_iff`), and the change of supply can come first exactly when `W` allows the edit
  and the old constitution has a formed value, both at the new level (`supply_edit_iff`).
* Every edit followed by a change of supply can be made in the other order exactly when, for all constitutions `b` and
  `b'` and each step of the source, three of the four combinations of these constitutions with the old and the new level
  being possible, and `W` allowing the edit from `b` to `b'` at the old level, give the fourth and the edit at the new
  level (`edit_supply_le_iff_levels`); `supply_edit_le_iff_levels` is the converse exchange.
* The two orders lead between the same pairs if an edit that is allowed at one level at which the old constitution has a
  formed value is allowed at every level and keeps the possible levels (`edit_supply_eq`).
* An edit may be what makes the new level possible (`edit_enables_supply`), and a change of supply may be what makes the
  edited constitution possible (`supply_enables_edit`).
* A guard alone can fix the order, although every constitution is possible at every level (`guard_fixes_order`): there
  the source goes from the level `false` to `true`, and the edit is allowed at the level `false` only.
* If constitution and level determine a formed value of the receiver, a change of supply that leaves the level as it was
  leaves the receiver as it was (`receiver_eq_of_level_eq`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.EditAndSupply

open Relation

variable {U V B R : Type*}

section
variable (Ψ : U → Prop) (Φ : V → Prop) (β : V → B) (ρ : V → R) (sup : U → R)

/-- Both parts are formed, and the receiver has the supplied level. -/
def Joint (x : U × V) : Prop := Ψ x.1 ∧ Φ x.2 ∧ ρ x.2 = sup x.1

/-- The receiver alone is edited: `W b r b'` allows the edit of the constitution `b` to `b'` at the level `r`. -/
abbrev edit (W : B → R → B → Prop) : U × V → U × V → Prop :=
  pairStep (Joint Ψ Φ ρ sup) (fun u u' => u' = u) fun v v' => W (β v) (ρ v) (β v')

/-- The source takes the step `Op`, and the receiver keeps its constitution. -/
abbrev supply (Op : U → U → Prop) : U × V → U × V → Prop := pairStep (Joint Ψ Φ ρ sup) Op fun v v' => β v' = β v

end

variable {Ψ : U → Prop} {Φ : V → Prop} {β : V → B} {ρ : V → R} {sup : U → R} {W : B → R → B → Prop}
  {Op : U → U → Prop} {x y : U × V}

theorem supply_eq_followStep (h : ∀ u u', Op u u' → Ψ u ∧ Ψ u') : supply Ψ Φ β ρ sup Op = followStep Op sup Φ β ρ :=
  (followStep_eq_pairStep h sup Φ β ρ).symm

theorem flip_edit : flip (edit Ψ Φ β ρ sup W) = edit Ψ Φ β ρ sup fun b r b' => W b' r b := by
  funext x y
  refine propext ⟨?_, ?_⟩ <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1.symm, by have := h3.2.2; have := h4.2.2; simp_all, h4, h3⟩

theorem flip_supply : flip (supply Ψ Φ β ρ sup Op) = supply Ψ Φ β ρ sup (flip Op) := by
  funext x y
  exact propext ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2.symm, h4, h3⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2.symm, h4, h3⟩⟩

theorem edit_supply_iff : Comp (edit Ψ Φ β ρ sup W) (supply Ψ Φ β ρ sup Op) x y ↔
    (Joint Ψ Φ ρ sup x ∧ Joint Ψ Φ ρ sup y ∧ Op x.1 y.1) ∧
      W (β x.2) (sup x.1) (β y.2) ∧ Completes Φ β ρ (β y.2) (sup x.1) := by
  constructor
  · rintro ⟨⟨_, v⟩, ⟨rfl, hW, hx, hm⟩, ho, hb, -, hy⟩
    exact ⟨⟨hx, hy, ho⟩, by rw [hb, ← hx.2.2]; exact hW, v, hm.2.1, hb.symm, hm.2.2⟩
  · rintro ⟨⟨hx, hy, ho⟩, hW, v, hv, hvb, hvr⟩
    have hm : Joint Ψ Φ ρ sup (x.1, v) := ⟨hx.1, hv, hvr⟩
    exact ⟨(x.1, v), ⟨rfl, by dsimp only; rwa [hx.2.2, hvb], hx, hm⟩, ho, hvb.symm, hm, hy⟩

theorem supply_edit_iff : Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup W) x y ↔
    (Joint Ψ Φ ρ sup x ∧ Joint Ψ Φ ρ sup y ∧ Op x.1 y.1) ∧
      W (β x.2) (sup y.1) (β y.2) ∧ Completes Φ β ρ (β x.2) (sup y.1) := by
  have := edit_supply_iff (Ψ := Ψ) (Φ := Φ) (β := β) (ρ := ρ) (sup := sup) (W := fun b r b' => W b' r b)
    (Op := flip Op) (x := y) (y := x)
  rw [← flip_edit, ← flip_supply] at this
  refine Iff.trans ⟨fun ⟨m, h, k⟩ => ⟨m, k, h⟩, fun ⟨m, h, k⟩ => ⟨m, k, h⟩⟩ (this.trans ?_)
  exact and_congr_left fun _ => ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

theorem edit_supply_le_iff_levels :
    Comp (edit Ψ Φ β ρ sup W) (supply Ψ Φ β ρ sup Op) ≤ Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup W) ↔
      ∀ u u' b b', Op u u' → Ψ u → Ψ u' → Completes Φ β ρ b (sup u) → Completes Φ β ρ b' (sup u) →
        Completes Φ β ρ b' (sup u') → W b (sup u) b' → W b (sup u') b' ∧ Completes Φ β ρ b (sup u') := by
  constructor
  · rintro H u u' _ _ ho hu hu' ⟨v, hv, rfl, hr⟩ h ⟨w, hw, rfl, hr'⟩ hW
    exact (supply_edit_iff.1 (H (u, v) (u', w) (edit_supply_iff.2 ⟨⟨⟨hu, hv, hr⟩, ⟨hu', hw, hr'⟩, ho⟩, hW, h⟩))).2
  · intro H x y h
    obtain ⟨⟨hx, hy, ho⟩, hW, hc⟩ := edit_supply_iff.1 h
    exact supply_edit_iff.2 ⟨⟨hx, hy, ho⟩,
      H _ _ _ _ ho hx.1 hy.1 ⟨_, hx.2.1, rfl, hx.2.2⟩ hc ⟨_, hy.2.1, rfl, hy.2.2⟩ hW⟩

theorem comp_flip_le {α : Type*} {r s : α → α → Prop} : Comp r s ≤ Comp s r ↔
    Comp (flip s) (flip r) ≤ Comp (flip r) (flip s) :=
  ⟨fun H x y ⟨m, h, k⟩ => let ⟨n, a, b⟩ := H y x ⟨m, k, h⟩; ⟨n, b, a⟩,
    fun H x y ⟨m, h, k⟩ => let ⟨n, a, b⟩ := H y x ⟨m, k, h⟩; ⟨n, b, a⟩⟩

theorem supply_edit_le_iff_levels :
    Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup W) ≤ Comp (edit Ψ Φ β ρ sup W) (supply Ψ Φ β ρ sup Op) ↔
      ∀ u u' b b', Op u u' → Ψ u → Ψ u' → Completes Φ β ρ b (sup u) → Completes Φ β ρ b (sup u') →
        Completes Φ β ρ b' (sup u') → W b (sup u') b' → W b (sup u) b' ∧ Completes Φ β ρ b' (sup u) := by
  rw [comp_flip_le, flip_edit, flip_supply, edit_supply_le_iff_levels]
  exact ⟨fun H u u' b b' ho hu hu' h1 h2 h3 hW => H u' u b' b ho hu' hu h3 h2 h1 hW,
    fun H u u' b b' ho hu hu' h1 h2 h3 hW => H u' u b' b ho hu' hu h3 h2 h1 hW⟩

theorem edit_supply_eq (hW : ∀ b b' r r', Completes Φ β ρ b r → W b r b' → W b r' b')
    (hS : ∀ b b' r r', Completes Φ β ρ b r → W b r b' → (Completes Φ β ρ b r' ↔ Completes Φ β ρ b' r')) :
    Comp (edit Ψ Φ β ρ sup W) (supply Ψ Φ β ρ sup Op) = Comp (supply Ψ Φ β ρ sup Op) (edit Ψ Φ β ρ sup W) :=
  le_antisymm
    (edit_supply_le_iff_levels.2 fun _ _ _ _ _ _ _ k _ h h' => ⟨hW _ _ _ _ k h', (hS _ _ _ _ k h').2 h⟩)
    (supply_edit_le_iff_levels.2 fun _ _ _ _ _ _ _ h k _ h' => ⟨hW _ _ _ _ k h', (hS _ _ _ _ k h').1 h⟩)

theorem receiver_eq_of_level_eq {x y : U × V} (hinj : {v | Φ v}.InjOn fun v => (β v, ρ v))
    (h : supply Ψ Φ β ρ sup Op x y) (e : sup y.1 = sup x.1) : y.2 = x.2 :=
  hinj h.2.2.2.2.1 h.2.2.1.2.1 (Prod.ext h.2.1 (h.2.2.2.2.2.trans (e.trans h.2.2.1.2.2.symm)))

theorem edit_enables_supply :
    let e := edit (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id fun _ _ b' => b' = true
    let s := supply (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id fun u u' => u = false ∧ u' = true
    Comp e s (false, false, false) (true, true, true) ∧ ¬ Comp s e (false, false, false) (true, true, true) := by
  dsimp only
  rw [edit_supply_iff, supply_edit_iff]
  unfold Joint Completes
  decide

theorem supply_enables_edit :
    let e := edit (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id fun _ _ b' => b' = false
    let s := supply (U := Bool) (V := Bool × Bool) (fun _ => True) (fun v => v.2 = true → v.1 = true) Prod.fst Prod.snd
      id fun u u' => u = true ∧ u' = false
    Comp s e (true, true, true) (false, false, false) ∧ ¬ Comp e s (true, true, true) (false, false, false) := by
  dsimp only
  rw [edit_supply_iff, supply_edit_iff]
  unfold Joint Completes
  decide

theorem guard_fixes_order :
    let e := edit (U := Bool) (V := Bool × Bool) (fun _ => True) (fun _ => True) Prod.fst Prod.snd id
      fun _ r b' => r = false ∧ b' = true
    let s := supply (U := Bool) (V := Bool × Bool) (fun _ => True) (fun _ => True) Prod.fst Prod.snd id
      fun u u' => u = false ∧ u' = true
    (∀ b r, Completes (Z := Bool × Bool) (fun _ => True) Prod.fst Prod.snd b r) ∧
      Comp e s (false, false, false) (true, true, true) ∧ ¬ Comp s e (false, false, false) (true, true, true) := by
  dsimp only
  rw [edit_supply_iff, supply_edit_iff]
  unfold Joint Completes
  decide

end Cascade.Histories.Time.EditAndSupply
