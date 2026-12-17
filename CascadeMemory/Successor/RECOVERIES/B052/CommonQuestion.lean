import Mathlib

/-!
# One question under several descriptions (B052)

Standalone model. The comparisons (links), operations and the common answer
language are *inputs*; nothing here derives them.

* `exists_compatible_iff`: a single answer assignment that respects every link
  exists iff, on each connected component of the links, the allowed-answer sets
  have a common member.
* Survivors: pairwise common survivors without a global one; the three
  quantifier orders and the vacuity of a reading with no history.
* Selector: the pulse-count decoders, and the closure of report-links under
  presses.
* Two losses on erasing structure: reconstruction from marginals adds a case;
  per-time answer fields can be right while the sequences are wrong.
-/

namespace B052

/-! ## Component feasibility -/

section Component

variable {X A : Type*} (R : X → X → Prop) (P : X → Set A)

/-- An answer assignment allowed at every case and equal across every link. -/
def Compatible (f : X → A) : Prop :=
  (∀ x, f x ∈ P x) ∧ ∀ x y, R x y → f x = f y

omit P in
lemma eq_of_eqvGen {f : X → A} (h : ∀ x y, R x y → f x = f y) {x y : X}
    (hxy : Relation.EqvGen R x y) : f x = f y := by
  induction hxy with
  | rel x y h' => exact h x y h'
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Component test.** A compatible assignment exists exactly when every
connected component of the links (the `EqvGen R`-class of each `x`) has a
common allowed answer. -/
theorem exists_compatible_iff :
    (∃ f, Compatible R P f) ↔
      ∀ x, ∃ a, ∀ y, Relation.EqvGen R x y → a ∈ P y := by
  constructor
  · rintro ⟨f, hP, hR⟩ x
    exact ⟨f x, fun y hy => (eq_of_eqvGen R hR hy) ▸ hP y⟩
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

/-- On a feasible component, the answers a compatible assignment can give at
`x` are exactly the common members of the component's sets: any common member
extends to a compatible assignment. -/
theorem compatible_values (hfeas : ∀ x, ∃ a, ∀ y, Relation.EqvGen R x y → a ∈ P y)
    (x : X) (a : A) :
    (∃ f, Compatible R P f ∧ f x = a) ↔ ∀ y, Relation.EqvGen R x y → a ∈ P y := by
  constructor
  · rintro ⟨f, ⟨hP, hR⟩, rfl⟩ y hy
    exact (eq_of_eqvGen R hR hy) ▸ hP y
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

/-- With all three readings linked in one component, the component test
fails: no single named survivor, though every pair passes. -/
theorem survivors_no_common_answer :
    ¬ ∃ f : Fin 3 → Fin 3, Compatible (fun _ _ => True) (fun r => (survivors r : Set (Fin 3))) f := by
  rintro ⟨f, hP, hR⟩
  have h01 := hR 0 1 trivial
  have h02 := hR 0 2 trivial
  have m0 := hP 0; have m1 := hP 1; have m2 := hP 2
  simp only [survivors, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at m0 m1 m2
  rw [← h01] at m1; rw [← h02] at m2
  omega

variable {Rd C : Type*} {H : Rd → Type*} (S : ∀ r, H r → Set C)

theorem name_outer_imp_name_per_reading :
    (∃ c, ∀ r h, c ∈ S r h) → ∀ r, ∃ c, ∀ h, c ∈ S r h := by
  rintro ⟨c, hc⟩ r; exact ⟨c, hc r⟩

theorem name_per_reading_imp_some :
    (∀ r, ∃ c, ∀ h, c ∈ S r h) → ∀ r h, ∃ c, c ∈ S r h := by
  intro hr r h; obtain ⟨c, hc⟩ := hr r; exact ⟨c, hc h⟩

/-- A reading with no compatible history imposes nothing on any demand
quantified over its histories: every candidate passes it. -/
theorem empty_reading_vacuous (r : Rd) (hr : IsEmpty (H r)) (c : C) :
    ∀ h, c ∈ S r h := fun h => (hr.false h).elim

/-- One reading, two histories with survivors `{0}` and `{1}`: some component
continues in every case, but none can be named even with the reading fixed. -/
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

/-- "Is the second switch closed?" is decoded by "two pulses?" under both
wirings, though it is a different selector position under each. -/
theorem second_switch_decoded (w : Wiring) (s : Pos) :
    (switches w s).2 = decide (count w s = 2) := by
  cases w <;> cases s <;> decide

/-- Permission (a positive count) is wiring-free after any number of presses
from any common position. -/
theorem permission_wiring_free (w : Wiring) (s : Pos) (n : ℕ) :
    0 < count w (press^[n] s) ↔ press^[n] s ≠ .off := by
  generalize press^[n] s = t
  cases w <;> cases t <;> decide

/-- A count decoder for a function `g` of the selector exists under both
wirings exactly when `g one = g two`. -/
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

/-- **Selector theorem.** A selector question answerable from the current
count both now and one press later (by separate decoders) is constant. -/
theorem decodable_now_and_next_const (p : Pos → Bool)
    (h0 : ∃ d : ℕ → Bool, ∀ w s, d (count w s) = p s)
    (h1 : ∃ d : ℕ → Bool, ∀ w s, d (count w s) = p (press s)) :
    ∀ s t, p s = p t := by
  have a := (count_decoder_iff p).1 h0
  have b := (count_decoder_iff (p ∘ press)).1 h1
  simp only [Function.comp, press] at b
  intro s t; cases s <;> cases t <;> simp_all

/-- Report links, closed under one common press, already connect every tagged
case: only constant tagged questions respect them. -/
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

/-- Reconstruct from the two marginals under the original restriction
against `11`. -/
def reconstructed : Finset (Bool × Bool) :=
  ((admitted.image Prod.fst) ×ˢ (admitted.image Prod.snd)).filter
    (fun p => ¬ (p.1 = true ∧ p.2 = true))

theorem reconstruction_adds_00 :
    reconstructed = {(false, false), (true, false), (false, true)} := by decide

/-- "Exactly one switch closed?" is settled on the admitted pairs and open on
the reconstruction. -/
theorem exactly_one_settled_then_open :
    (∀ p ∈ admitted, (p.1 != p.2) = true) ∧
      ∃ p ∈ reconstructed, ∃ p' ∈ reconstructed, (p.1 != p.2) ≠ (p'.1 != p'.2) := by
  decide

/-- The count sequence over presses `0, 1, 2` from reset. -/
def countSeq (w : Wiring) : List ℕ :=
  [count w Pos.off, count w (press .off), count w (press (press .off))]

/-- Per-time fields, with tags erased. -/
def fieldAt (i : Fin 3) : Finset ℕ := {(countSeq .A)[i]!, (countSeq .B)[i]!}

/-- Every per-time field is right, yet `[0,1,1]` lies in the product of the
fields and is produced by neither wiring. -/
theorem fields_right_sequences_wrong :
    (∀ i : Fin 3, ∀ w, (countSeq w)[i]! ∈ fieldAt i) ∧
      (∀ i : Fin 3, [0, 1, 1][i]! ∈ fieldAt i) ∧ ∀ w, countSeq w ≠ [0, 1, 1] := by
  refine ⟨fun i w => ?_, by decide, fun w => ?_⟩
  · cases w <;> simp [fieldAt]
  · cases w <;> decide

end Erasure

end B052
