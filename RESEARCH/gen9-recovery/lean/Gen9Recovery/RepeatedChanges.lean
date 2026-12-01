import Cascade.Agreement
import Cascade.Sufficiency

/-!
# Gen9Recovery.RepeatedChanges — the record needed to keep answering across repeated changes

Recovered lead (Gen 9 `FUTURE_PLANNING.md` §2, "Repeated changes"; inherited from the Gen 8 plan): *the record
needed to preserve answers across finite command sequences, including the empty sequence.  In the four-state
cycle, states 1 and 2 can agree now and after one advance but separate after two.*

Version N states sufficiency of a view for one question now, and under restriction and revision
(`Cascade.Sufficiency`), and when one operation descends to views (`Cascade.Agreement.respects_iff_descends`).
It does not state sufficiency across *sequences* of operations.  This module does, over N's definitions:

* `run` — the effect of a finite sequence of commands; `Indist` — two situations no command sequence tells
  apart by the question (the empty sequence included).
* `SuffAlong` — a key that keeps answering after every command sequence.
* `suffAlong_iff_refines` — a key suffices along sequences iff it refines `Indist`: `Indist` is the coarsest
  record that suffices (`indist_equivalence`, `indist_step`, `indist_now`).
* `suffAlong_of_respects` — N's own condition suffices: a view the question factors through, respected by every
  command (`Cascade.Agreement.Respects`), keeps answering after every sequence; and the answer after a sequence
  is computed on views (`answer_descends`).
* `Cycle.agree_now_and_once_not_twice` — the recorded four-state example: sufficiency now and after one step
  does not give sufficiency after two.
* `Cycle.not_suffAlong`, `Cycle.id_suffAlong` — on the cycle the only sufficient record of that question keeps
  every state apart.

The situations here are single situations, not families: what a *family* retains under commands is the image
law `Cascade.Agreement.image_of_descends`, iterated in `image_run`.
-/

namespace Gen9Recovery.RepeatedChanges
open Cascade.Agreement

section General
variable {M C K A ι α : Type}

/-- The effect of a finite sequence of commands, first command first. -/
def run (δ : C → M → M) : List C → M → M
  | [], m => m
  | c :: w, m => run δ w (δ c m)

@[simp] theorem run_nil (δ : C → M → M) (m : M) : run δ [] m = m := rfl
@[simp] theorem run_cons (δ : C → M → M) (c : C) (w : List C) (m : M) :
    run δ (c :: w) m = run δ w (δ c m) := rfl

theorem run_append (δ : C → M → M) (w w' : List C) (m : M) :
    run δ (w ++ w') m = run δ w' (run δ w m) := by
  induction w generalizing m with
  | nil => rfl
  | cons c w ih => exact ih (δ c m)

/-- No command sequence tells the two situations apart by `q` — the empty sequence included. -/
def Indist (δ : C → M → M) (q : M → A) (m m' : M) : Prop := ∀ w, q (run δ w m) = q (run δ w m')

theorem indist_equivalence (δ : C → M → M) (q : M → A) : Equivalence (Indist δ q) :=
  ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h h' w => (h w).trans (h' w)⟩

/-- Indistinguishable situations answer alike now (the empty sequence). -/
theorem indist_now {δ : C → M → M} {q : M → A} {m m' : M} (h : Indist δ q m m') : q m = q m' := h []

/-- Indistinguishability is kept by every command. -/
theorem indist_step {δ : C → M → M} {q : M → A} {m m' : M} (h : Indist δ q m m') (c : C) :
    Indist δ q (δ c m) (δ c m') := fun w => h (c :: w)

/-- The key `κ` keeps answering `q` after every finite sequence of commands. -/
def SuffAlong (δ : C → M → M) (κ : M → K) (q : M → A) : Prop :=
  ∀ m m', κ m = κ m' → ∀ w, q (run δ w m) = q (run δ w m')

/-- **A key suffices along command sequences iff it refines indistinguishability**; so `Indist` is the
coarsest sufficient record, and it is itself kept by commands (`indist_step`). -/
theorem suffAlong_iff_refines {δ : C → M → M} {κ : M → K} {q : M → A} :
    SuffAlong δ κ q ↔ ∀ m m', κ m = κ m' → Indist δ q m m' := Iff.rfl

/-- The answer after each command sequence is then a function of the key. -/
theorem suffAlong_iff_factor [Nonempty A] {δ : C → M → M} {κ : M → K} {q : M → A} :
    SuffAlong δ κ q ↔ ∃ g : List C → K → A, ∀ w m, q (run δ w m) = g w (κ m) := by
  classical
  constructor
  · intro h
    refine ⟨fun w k => if hk : ∃ m, κ m = k then q (run δ w hk.choose) else Classical.arbitrary A, ?_⟩
    intro w m
    have hk : ∃ m', κ m' = κ m := ⟨m, rfl⟩
    simp only [hk, dite_true]
    exact (h _ _ hk.choose_spec w).symm
  · rintro ⟨g, hg⟩ m m' he w
    rw [hg w m, hg w m', he]

/-- **Version N's condition suffices.**  If `q` is constant on agreement classes of the question language and
every command respects agreement, the joint view keeps answering after every command sequence. -/
theorem suffAlong_of_respects {obs : ι → M → α} {δ : C → M → M} {q : M → A}
    (hq : ∀ m m', Agree obs m m' → q m = q m') (hδ : ∀ c, Respects obs (δ c)) :
    SuffAlong δ (view obs) q := by
  intro m m' he w
  have ha : Agree obs m m' := agree_iff_view.2 he
  clear he
  induction w generalizing m m' with
  | nil => exact hq m m' ha
  | cons c w ih => exact ih _ _ (hδ c m m' ha)

/-- A sequence of respecting commands respects. -/
theorem respects_run {obs : ι → M → α} {δ : C → M → M} (hδ : ∀ c, Respects obs (δ c)) (w : List C) :
    Respects obs (run δ w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons c w ih => exact fun m m' h => ih _ _ (hδ c m m' h)

/-- Under respecting commands the view after a sequence is a function of the view before it. -/
theorem answer_descends {obs : ι → M → α} {δ : C → M → M} (hδ : ∀ c, Respects obs (δ c)) (w : List C) :
    ∃ F : (ι → α) → (ι → α), ∀ m, view obs (run δ w m) = F (view obs m) :=
  (respects_iff_descends obs (run δ w)).1 (respects_run hδ w)

/-- What a family retains: the image of the family after a sequence is computed from its image before. -/
theorem image_run {obs : ι → M → α} {δ : C → M → M} (hδ : ∀ c, Respects obs (δ c)) (w : List C) (Γ : Set M) :
    ∃ F : (ι → α) → (ι → α), view obs '' (run δ w '' Γ) = F '' (view obs '' Γ) := by
  obtain ⟨F, hF⟩ := answer_descends hδ w
  exact ⟨F, image_of_descends obs hF Γ⟩

/-- Respecting is not necessary for sufficiency along sequences: a constant question is kept by every key. -/
theorem suffAlong_const (δ : C → M → M) (κ : M → K) (a : A) : SuffAlong δ κ (fun _ => a) :=
  fun _ _ _ _ => rfl

end General

/-! ## The four-state cycle -/

namespace Cycle

/-- One command: advance around a cycle of four states. -/
def adv : Unit → Fin 4 → Fin 4 := fun _ s => s + 1

/-- "Is the state 0?" -/
def q : Fin 4 → Bool := fun s => s == 0

/-- **States 1 and 2 agree now and after one advance, and separate after two.** -/
theorem agree_now_and_once_not_twice :
    q (run adv [] 1) = q (run adv [] 2) ∧ q (run adv [()] 1) = q (run adv [()] 2) ∧
      q (run adv [(), ()] 1) ≠ q (run adv [(), ()] 2) := by decide

/-- The key that merges states 1 and 2 answers now and after one advance, yet does not suffice. -/
def κ : Fin 4 → Fin 4 := fun s => if s = 2 then 1 else s

theorem κ_now : ∀ s s', κ s = κ s' → q s = q s' := by decide
theorem κ_once : ∀ s s', κ s = κ s' → q (run adv [()] s) = q (run adv [()] s') := by decide

theorem not_suffAlong : ¬ SuffAlong adv κ q := fun h =>
  agree_now_and_once_not_twice.2.2 (h 1 2 (by decide) [(), ()])

/-- On the cycle no two distinct states are indistinguishable: the only sufficient records are injective. -/
theorem indist_iff_eq : ∀ s s' : Fin 4, Indist adv q s s' ↔ s = s' := by
  intro s s'
  constructor
  · intro h
    have h0 := h []
    have h1 := h [()]
    have h2 := h [(), ()]
    have h3 := h [(), (), ()]
    clear h
    revert h0 h1 h2 h3
    revert s s'
    decide
  · rintro rfl; exact fun _ => rfl

theorem suffAlong_iff_injective {K : Type} (k : Fin 4 → K) :
    SuffAlong adv k q ↔ Function.Injective k := by
  rw [suffAlong_iff_refines]
  exact ⟨fun h s s' he => (indist_iff_eq s s').1 (h s s' he),
         fun h s s' he => (indist_iff_eq s s').2 (h he)⟩

end Cycle

end Gen9Recovery.RepeatedChanges
