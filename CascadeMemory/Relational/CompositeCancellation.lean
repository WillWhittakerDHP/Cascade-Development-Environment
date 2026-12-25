import Mathlib.Logic.Relator
import Mathlib.Logic.Relation
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-!
# What a composite of relations says about its factors

A relation `P` can be cancelled on the left, `Relation.Comp P Q = Relation.Comp P Q'` giving `Q = Q'`, exactly when
every `l` is the only value of some `e` (`comp_left_injective_iff`); on the right the condition is the same for the
converse (`comp_right_injective_iff`).  A right unique and right total `P` has this property
(`exists_only_of_rightUnique_of_rightTotal`), and then the second factor is recovered by composing with the converse
of `P` (`comp_swap_comp`).

Under this condition the second factor inherits left totality and left uniqueness from the composite; for right
uniqueness it suffices that `P` is right total.  Uniqueness of either kind passes from the factors to the composite,
totality is `Relator.LeftTotal.trans` and `Relator.RightTotal.trans`.
-/

set_option autoImplicit false

namespace Cascade.Relational

open Relation Relator

variable {E L M : Type*} {P : E → L → Prop} {Q Q' : L → M → Prop}

theorem leftUnique_comp (hP : LeftUnique P) (hQ : LeftUnique Q) : LeftUnique (Comp P Q) := by
  rintro a b c ⟨l, h1, h2⟩ ⟨l', h1', h2'⟩
  obtain rfl := hQ h2 h2'
  exact hP h1 h1'

theorem rightUnique_comp (hP : RightUnique P) (hQ : RightUnique Q) : RightUnique (Comp P Q) := by
  rintro a b c ⟨l, h1, h2⟩ ⟨l', h1', h2'⟩
  obtain rfl := hP h1 h1'
  exact hQ h2 h2'

theorem leftTotal_of_comp (h : LeftTotal (Comp P Q)) : LeftTotal P := fun e =>
  let ⟨_, l, h, _⟩ := h e
  ⟨l, h⟩

theorem rightTotal_of_comp (h : RightTotal (Comp P Q)) : RightTotal Q := fun m =>
  let ⟨_, l, _, h⟩ := h m
  ⟨l, h⟩

theorem exists_only_of_rightUnique_of_rightTotal (hu : RightUnique P) (ht : RightTotal P) (l : L) :
    ∃ e, ∀ l', P e l' ↔ l' = l :=
  let ⟨e, he⟩ := ht l
  ⟨e, fun _ => ⟨fun h => hu h he, fun h => h ▸ he⟩⟩

theorem comp_of_only {e : E} {l : L} (h : ∀ l', P e l' ↔ l' = l) (m : M) : Comp P Q e m ↔ Q l m :=
  ⟨fun ⟨_, h1, h2⟩ => (h _).1 h1 ▸ h2, fun hQ => ⟨l, (h l).2 rfl, hQ⟩⟩

theorem comp_left_cancel (hP : ∀ l, ∃ e, ∀ l', P e l' ↔ l' = l) (h : Comp P Q = Comp P Q') : Q = Q' := by
  ext l m
  obtain ⟨e, he⟩ := hP l
  exact (comp_of_only he m).symm.trans ((iff_of_eq (congrFun (congrFun h e) m)).trans (comp_of_only he m))

theorem comp_left_injective_iff :
    (Function.Injective fun Q : L → Unit → Prop => Comp P Q) ↔ ∀ l, ∃ e, ∀ l', P e l' ↔ l' = l := by
  refine ⟨fun h l => ?_, fun hP _ _ h => comp_left_cancel hP h⟩
  by_contra! hc
  have : (fun l' (_ : Unit) => l' ≠ l) = fun _ _ => True := h (by
    ext e m
    refine ⟨fun ⟨l', h, _⟩ => ⟨l', h, trivial⟩, fun ⟨l', h, _⟩ => ?_⟩
    by_cases hl : l' = l
    · subst hl
      obtain ⟨k, hk | hk⟩ := hc e
      · exact ⟨k, hk⟩
      · exact absurd (hk.2 ▸ h) hk.1
    · exact ⟨l', h, hl⟩)
  exact (iff_of_eq (congrFun (congrFun this l) ())).2 trivial rfl

theorem comp_right_injective_iff :
    (Function.Injective fun P : Unit → L → Prop => Comp P Q) ↔ ∀ l, ∃ m, ∀ l', Q l' m ↔ l' = l := by
  rw [← comp_left_injective_iff (P := Function.swap Q)]
  constructor
  · intro h P P' e
    exact congrArg Function.swap (@h (Function.swap P) (Function.swap P') (congrArg Function.swap
      ((flip_comp (r := Function.swap P)).trans (e.trans (flip_comp (r := Function.swap P')).symm))))
  · intro h P P' e
    exact congrArg Function.swap (@h (Function.swap P) (Function.swap P')
      (flip_comp.symm.trans ((congrArg Function.swap e).trans flip_comp)))

theorem comp_swap_comp (hu : RightUnique P) (ht : RightTotal P) : Comp (Function.swap P) (Comp P Q) = Q := by
  ext l m
  constructor
  · rintro ⟨e, h1, l', h2, h3⟩
    exact hu h1 h2 ▸ h3
  · intro h
    obtain ⟨e, he⟩ := ht l
    exact ⟨e, he, l, he, h⟩

theorem rightUnique_right_of_comp (hP : RightTotal P) (h : RightUnique (Comp P Q)) : RightUnique Q := fun l _ _ h1 h2 =>
  let ⟨_, he⟩ := hP l
  h ⟨l, he, h1⟩ ⟨l, he, h2⟩

theorem leftUnique_left_of_comp (hQ : LeftTotal Q) (h : LeftUnique (Comp P Q)) : LeftUnique P := fun _ _ l h1 h2 =>
  let ⟨_, hm⟩ := hQ l
  h ⟨l, h1, hm⟩ ⟨l, h2, hm⟩

theorem leftTotal_right_of_comp (hP : ∀ l, ∃ e, ∀ l', P e l' ↔ l' = l) (h : LeftTotal (Comp P Q)) : LeftTotal Q :=
  fun l =>
    let ⟨e, he⟩ := hP l
    let ⟨m, hm⟩ := h e
    ⟨m, (comp_of_only he m).1 hm⟩

theorem leftUnique_right_of_comp (hP : ∀ l, ∃ e, ∀ l', P e l' ↔ l' = l) (h : LeftUnique (Comp P Q)) :
    LeftUnique Q := by
  intro l l' m h1 h2
  obtain ⟨e, he⟩ := hP l
  obtain ⟨e', he'⟩ := hP l'
  obtain rfl := h ((comp_of_only he m).2 h1) ((comp_of_only he' m).2 h2)
  exact (he' l).1 ((he l).2 rfl)

theorem rightTotal_left_of_comp (hQ : ∀ l, ∃ m, ∀ l', Q l' m ↔ l' = l) (h : RightTotal (Comp P Q)) :
    RightTotal P :=
  leftTotal_right_of_comp (P := Function.swap Q) (Q := Function.swap P) hQ
    (flip_comp (r := P) (p := Q) ▸ h)

theorem rightUnique_left_of_comp (hQ : ∀ l, ∃ m, ∀ l', Q l' m ↔ l' = l) (h : RightUnique (Comp P Q)) :
    RightUnique P := by
  have : LeftUnique (Comp (Function.swap Q) (Function.swap P)) :=
    flip_comp (r := P) (p := Q) ▸ fun _ _ _ h1 h2 => h h1 h2
  exact fun _ _ _ h1 h2 => leftUnique_right_of_comp hQ this h1 h2

end Cascade.Relational
