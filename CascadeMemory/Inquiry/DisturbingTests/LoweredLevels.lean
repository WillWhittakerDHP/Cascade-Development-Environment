import CascadeMemory.Inquiry.DisturbingTests.AbsorbingTests

/-!
# Tests that lower a level

A test takes the present level down to its meet with a level of its own, and then reads something that may depend on
the level reached and on a state that never changes (`lowering`).  The levels are a meet-semilattice; at the start no
level has been imposed.

* If the levels of any two tests are comparable, one list of the finitely many tests tells apart all that any strategy
  does (`exists_greatest_of_comparable_levels`).
* Conversely, let any two levels have a common upper one.  If two are not comparable, there are three tests and a
  question about the state that a strategy settles and no list does.  So lists settle every question that strategies
  settle, for all finite sets of tests and all readings, exactly when any two levels are comparable
  (`fixed_iff_levels_comparable`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

open Model

variable {L : Type} [SemilatticeInf L]

/-- Test `e` lowers the level to that of `e` and then reads. -/
def lowering {ε X Y : Type} (st : ε → L) (g : ε → WithTop L → X → Y) : Model (WithTop L × X) ε Y where
  read e p := g e (p.1 ⊓ st e) p.2
  effect e p := (p.1 ⊓ st e, p.2)

theorem exists_greatest_of_comparable_levels {ε X Y : Type} [Finite ε] {st : ε → L} (g : ε → WithTop L → X → Y)
    (h : ∀ e e', st e ≤ st e' ∨ st e' ≤ st e) : ∃ w : List ε, ∀ t, (lowering st g).Refines (fun _ =>
      True) (preset w) t := by
  have low {e e' : ε} (h : st e ≤ st e') : (lowering st g).Absorbs Set.univ e e' := fun p _ => by
    have h' : (st e : WithTop L) ≤ st e' := WithTop.coe_le_coe.2 h
    have h1 : (lowering st g).effect e ((lowering st g).effect e' p) = (lowering st g).effect e p :=
      Prod.ext (by simp [lowering, inf_assoc, inf_eq_right.2 h']) rfl
    have h2 : (lowering st g).effect e' ((lowering st g).effect e p) = (lowering st g).effect e p :=
      Prod.ext (by simp [lowering, inf_assoc, inf_eq_left.2 h']) rfl
    exact ⟨fun v => congrArg _ h1, fun v => congrArg _ h2⟩
  exact exists_greatest_of_absorbs (F := Set.univ) (fun _ _ _ => trivial) (fun e p _ => by simp [lowering])
    fun e e' => (h e e').imp low low

theorem fixed_iff_levels_comparable (hI : ∀ i j : L, ∃ u, i ≤ u ∧ j ≤ u) :
    (∀ (ε X Y Z : Type) [Finite ε] (st : ε → L) (g : ε → WithTop L → X → Y) (q : X → Z),
      (lowering st g).adaptive (disagreements (·.1 = ⊤) (q ∘ Prod.snd)) →
        (lowering st g).fixed (disagreements (·.1 = ⊤) (q ∘ Prod.snd))) ↔ ∀ i j : L, i ≤ j ∨ j ≤ i := by
  classical
  constructor
  swap
  · rintro h ε X Y Z _ st g q ⟨t, ht⟩
    obtain ⟨w, hw⟩ := exists_greatest_of_comparable_levels g fun e e' => h (st e) (st e')
    exact ⟨w, fun x y hd hr => ht x y hd (hw t x y trivial trivial hr)⟩
  intro H
  by_contra! hn
  obtain ⟨i, j, hij, hji⟩ := hn
  obtain ⟨u, hi, hj⟩ := hI i j
  let two (b : Bool) : L := if b then j else i
  let st : Option Bool → L := fun e => e.elim u two
  -- `none` reads the mode; `some b` reads the bit in mode `b`, if no other level was imposed
  let g : Option Bool → WithTop L → Bool × Bool → Bool := fun e l x =>
    e.elim x.1 fun b => decide (l = two b ∧ x.1 = b) && x.2
  have hu (b : Bool) : two b ≤ u := by cases b <;> assumption
  have hne (b : Bool) (l : WithTop L) : l ⊓ two (!b) ⊓ two b ≠ two b := fun h => by
    have : (two b : WithTop L) ≤ two (!b) := h ▸ inf_le_left.trans inf_le_right
    have := WithTop.coe_le_coe.1 this
    cases b
    exacts [hij this, hji this]
  obtain ⟨w, hw⟩ := H _ _ _ _ st g Prod.snd ⟨.ask none fun m => .ask (some m) fun _ => .done (), by
    rintro ⟨_, m, v⟩ ⟨_, m', v'⟩ ⟨rfl, rfl, hq⟩ h
    simp only [run, lowering, g, st, Option.elim, List.cons.injEq, top_inf_eq] at h
    obtain ⟨rfl, h, -⟩ := h
    exact hq (by simpa [inf_eq_right.2 (WithTop.coe_le_coe.2 (hu _))] using h)⟩
  -- in the mode whose bit test does not come first the bit is never read
  have dead (w : List (Option Bool)) (b : Bool) : ∀ l : WithTop L, (∀ l' ≤ l, l' ⊓ two b ≠ two b) →
      (lowering st g).run (preset w) (l, b, true) = (lowering st g).run (preset w) (l, b, false) := by
    induction w with
    | nil => exact fun _ _ => rfl
    | cons e w ih =>
      intro l hl
      have next := ih (l ⊓ st e) fun l' h => hl l' (h.trans inf_le_left)
      have hr : (lowering st g).read e (l, b, true) = (lowering st g).read e (l, b, false) := by
        cases e with
        | none => rfl
        | some a =>
          by_cases h : b = a
          · subst h; simp [lowering, g, st, hl l le_rfl]
          · simp [lowering, g, st, h]
      simp only [preset, run, hr]; exact congrArg _ next
  have key : ∃ b, ∀ l, (lowering st g).run (preset w) (l, b, true) = (lowering st g).run (preset w) (l, b, false) := by
    clear hw
    induction w with
    | nil => exact ⟨true, fun _ => rfl⟩
    | cons e w ih =>
      cases e with
      | none => exact ih.imp fun b h l => congrArg (List.cons b) (h _)
      | some a =>
        refine ⟨!a, fun l => ?_⟩
        have hr (v) : (lowering st g).read (some a) (l, !a, v) = false := by simp [lowering, g, st]
        simp only [preset, run, hr]
        refine congrArg _ (dead w (!a) _ fun l' h e => ?_)
        have h2 : (two (!a) : WithTop L) ≤ two a := by
          rw [← e]; exact inf_le_left.trans (h.trans inf_le_right)
        have := WithTop.coe_le_coe.1 h2
        cases a
        exacts [hji this, hij this]
  obtain ⟨b, hb⟩ := key
  exact hw (⊤, b, true) (⊤, b, false) ⟨rfl, rfl, by simp⟩ (hb ⊤)

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
