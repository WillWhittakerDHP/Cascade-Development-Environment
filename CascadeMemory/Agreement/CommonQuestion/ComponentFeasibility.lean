import Mathlib
import CascadeMemory.Language.Identifications.GeneratedEquivalence

/-!
# One question under several descriptions

* An answer assignment that respects every link exists iff, on each connected component of the links, the
  allowed-answer sets have a common member (`exists_compatible_iff`); on a feasible component the possible answers are
  these common members (`compatible_values`).
* Survivors: sets that meet pairwise without a common member (`survivors_pairwise`); nonempty sets at every history of a
  reading need not have a member common to all its histories (`some_not_named`).
* The selector: which functions of the position the pulse count decodes under both wirings (`count_decoder_iff`); the
  count also decodes the second switch, whose state depends on the wiring too (`second_switch_decoded`); and the
  questions that respect equal counts and their images under a press are constant (`report_links_press_closed_const`).
* Reconstruction from marginals can add a case (`reconstruction_adds_00`), and every per-time answer field can be right
  while a sequence through the fields is produced by neither wiring (`fields_right_sequences_wrong`).
-/

namespace Cascade.Agreement.CommonQuestion

/-! ## Component feasibility -/

section Component

variable {X A : Type*} (R : X → X → Prop) (P : X → Set A)

/-- An answer assignment allowed at every case and equal across every link.  `X` holds the cases of every
description, tagged.  A link `R x y` requires only that the answers agree, not that the cases are one.  `A` is one
answer language for all descriptions. -/
def Compatible (f : X → A) : Prop :=
  (∀ x, f x ∈ P x) ∧ ∀ x y, R x y → f x = f y

theorem exists_compatible_iff :
    (∃ f, Compatible R P f) ↔
      ∀ x, ∃ a, ∀ y, Relation.EqvGen R x y → a ∈ P y := by
  constructor
  · rintro ⟨f, hP, hR⟩ x
    exact ⟨f x, fun y hy => (Language.Identifications.eq_of_eqvGen hR hy) ▸ hP y⟩
  · intro h
    classical
    let rep : X → X := fun x => (Quot.mk R x).out
    have hrep : ∀ x, Relation.EqvGen R (rep x) x := fun x =>
      Quot.eqvGen_exact (Quot.out_eq (Quot.mk R x))
    refine ⟨fun x => Classical.choose (h (rep x)), fun x => ?_, fun x y hxy => ?_⟩
    · exact Classical.choose_spec (h (rep x)) x (hrep x)
    · have : rep x = rep y := by
        simp only [rep, Quot.sound hxy]
      simp only [this]

theorem compatible_values (hfeas : ∀ x, ∃ a, ∀ y, Relation.EqvGen R x y → a ∈ P y)
    (x : X) (a : A) :
    (∃ f, Compatible R P f ∧ f x = a) ↔ ∀ y, Relation.EqvGen R x y → a ∈ P y := by
  constructor
  · rintro ⟨f, ⟨hP, hR⟩, rfl⟩ y hy
    exact (Language.Identifications.eq_of_eqvGen hR hy) ▸ hP y
  · intro ha
    classical
    obtain ⟨g, hg⟩ := (exists_compatible_iff R P).2 hfeas
    refine ⟨fun y => if Relation.EqvGen R x y then a else g y, ⟨fun y => ?_, fun y z hyz => ?_⟩, ?_⟩
    · by_cases hy : Relation.EqvGen R x y
      · simp [hy, ha y hy]
      · simp [hy, hg.1 y]
    · have hiff : Relation.EqvGen R x y ↔ Relation.EqvGen R x z :=
        ⟨fun h => h.trans _ _ _ (.rel _ _ hyz),
         fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ hyz))⟩
      by_cases hy : Relation.EqvGen R x y
      · simp [hy, hiff.1 hy]
      · simp [hy, (not_congr hiff).1 hy, hg.2 y z hyz]
    · simp [Relation.EqvGen.refl]

end Component

/-! ## Survivors -/

section Survivors

/-- Components `A B C` as `0 1 2`; readings leave `{A,B}`, `{B,C}`, `{C,A}`. -/
def survivors : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 0}

theorem survivors_pairwise :
    (∀ r, (survivors r).Nonempty) ∧ (∀ r r', (survivors r ∩ survivors r').Nonempty) ∧
      ¬ ∃ c, ∀ r, c ∈ survivors r := by
  decide

theorem some_not_named :
    let S : Unit → Bool → Set (Fin 2) := fun _ h => {if h then 1 else 0}
    (∀ r h, ∃ c, c ∈ S r h) ∧ ¬ ∀ r, ∃ c, ∀ h, c ∈ S r h := by
  refine ⟨fun _ h => ⟨_, rfl⟩, fun hr => ?_⟩
  obtain ⟨c, hc⟩ := hr ()
  have h0 := hc false; have h1 := hc true
  simp only [Set.mem_singleton_iff] at h0 h1
  simp at h0 h1; omega

end Survivors

/-! ## The selector -/

section Selector

inductive Pos | off | one | two
  deriving DecidableEq, Repr

inductive Wiring | A | B
  deriving DecidableEq, Repr

/-- Switch states `(x, y)`; `true` = closed. -/
def switches : Wiring → Pos → Bool × Bool
  | _, .off => (false, false)
  | .A, .one => (true, false)
  | .A, .two => (false, true)
  | .B, .one => (false, true)
  | .B, .two => (true, false)

/-- Output law `n = x + 2y`. -/
def pulses (p : Bool × Bool) : ℕ := p.1.toNat + 2 * p.2.toNat

def count (w : Wiring) (s : Pos) : ℕ := pulses (switches w s)

def press : Pos → Pos
  | .off => .one
  | .one => .two
  | .two => .off

theorem second_switch_decoded (w : Wiring) (s : Pos) :
    (switches w s).2 = decide (count w s = 2) := by
  cases w <;> cases s <;> decide

theorem count_decoder_iff {β : Type*} (g : Pos → β) :
    (∃ d : ℕ → β, ∀ w s, d (count w s) = g s) ↔ g .one = g .two := by
  constructor
  · rintro ⟨d, hd⟩
    have h1 := hd .A .one; have h2 := hd .B .two
    simp only [count, switches, pulses] at h1 h2
    exact h1.symm.trans h2
  · intro h
    refine ⟨fun n => if n = 0 then g .off else g .one, fun w s => ?_⟩
    cases w <;> cases s <;> simp [count, switches, pulses, h]

theorem report_links_press_closed_const (q : Wiring × Pos → Bool)
    (h0 : ∀ a b : Wiring × Pos, count a.1 a.2 = count b.1 b.2 → q a = q b)
    (h1 : ∀ a b : Wiring × Pos, count a.1 a.2 = count b.1 b.2 →
      q (a.1, press a.2) = q (b.1, press b.2)) :
    ∀ a b, q a = q b := by
  have e1 := h0 (.A, .one) (.B, .two) rfl
  have e2 := h0 (.A, .two) (.B, .one) rfl
  have e3 := h0 (.A, .off) (.B, .off) rfl
  have f1 := h1 (.A, .one) (.B, .two) rfl
  have f2 := h1 (.A, .two) (.B, .one) rfl
  have f3 := h1 (.A, .off) (.B, .off) rfl
  simp only [press] at f1 f2 f3
  rintro ⟨w, s⟩ ⟨w', s'⟩
  cases w <;> cases s <;> cases w' <;> cases s' <;> simp_all

end Selector

/-! ## Two losses on erasing structure -/

section Erasure

def admitted : Finset (Bool × Bool) := {(true, false), (false, true)}

/-- The pairs with both marginals admitted, except `(true, true)`. -/
def reconstructed : Finset (Bool × Bool) :=
  ((admitted.image Prod.fst) ×ˢ (admitted.image Prod.snd)).filter
    (fun p => ¬ (p.1 = true ∧ p.2 = true))

theorem reconstruction_adds_00 :
    reconstructed = {(false, false), (true, false), (false, true)} := by decide

theorem exactly_one_settled_then_open :
    (∀ p ∈ admitted, (p.1 != p.2) = true) ∧
      ∃ p ∈ reconstructed, ∃ p' ∈ reconstructed, (p.1 != p.2) ≠ (p'.1 != p'.2) := by
  decide

/-- The count sequence over presses `0, 1, 2` from reset. -/
def countSeq (w : Wiring) : List ℕ :=
  [count w Pos.off, count w (press .off), count w (press (press .off))]

/-- Per-time fields, with tags erased. -/
def fieldAt (i : Fin 3) : Finset ℕ := {(countSeq .A)[i]!, (countSeq .B)[i]!}

theorem fields_right_sequences_wrong :
    (∀ i : Fin 3, ∀ w, (countSeq w)[i]! ∈ fieldAt i) ∧
      (∀ i : Fin 3, [0, 1, 1][i]! ∈ fieldAt i) ∧ ∀ w, countSeq w ≠ [0, 1, 1] := by
  refine ⟨fun i w => ?_, by decide, fun w => ?_⟩
  · cases w <;> simp [fieldAt]
  · cases w <;> decide

end Erasure

end Cascade.Agreement.CommonQuestion
