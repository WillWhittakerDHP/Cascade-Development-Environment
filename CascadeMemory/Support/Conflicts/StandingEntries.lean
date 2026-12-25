import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Entries that stand unless a standing entry objects to them

Of the entries in `A`, one stands exactly when no standing entry objects to it (`Stands A obj K`, with `K` the standing
entries; `K` is a kernel of the relation of objection on `A`).  An entry withdrawn outright is one left out of `A`.

* If objection is well-founded, so that no entry starts an endless chain of objections to objections, there is exactly
  one such `K` (`existsUnique_stands`).  With `A` everything, it consists of the entries that are `Judged` to stand
  (`Inquiry.Revision.Justification.stands_iff_judged`).
* If the entries form a cycle of length `n`, each objected to by the next, a `K` exists exactly when `n` is even
  (`exists_stands_cycle_iff`), and its complement then serves as well (`Stands.compl_of_cycle`).  Here `n = 0` is the
  chain of all integers.
* Along a chain in which each entry objects to the one before it, an entry stands exactly when the number of entries
  after it is even (`stands_chain_iff`), so each entry added at the end reverses the standing of all before it.
* With no objections in `A`, all of `A` stands (`stands_iff_of_no_objection`).  With objections, what the standing
  entries say together does not determine what they say together after an entry is added
  (`Examples.equal_readings_part`).
-/

set_option autoImplicit false

namespace Cascade.Support.Conflicts

variable {E : Type*}

/-- `K` consists of the entries in `A` to which no entry in `K` objects.  `obj e' e` says that `e'` objects to `e`. -/
def Stands (A : Set E) (obj : E → E → Prop) (K : Set E) : Prop := ∀ e, e ∈ K ↔ e ∈ A ∧ ∀ e', obj e' e → e' ∉ K

theorem existsUnique_stands {obj : E → E → Prop} (h : WellFounded obj) (A : Set E) : ∃! K, Stands A obj K := by
  refine ⟨{e | h.fix (C := fun _ => Prop) (fun e rec => e ∈ A ∧ ∀ e' he, ¬ rec e' he) e}, fun e => ?_, fun K hK => ?_⟩
  · exact iff_of_eq (h.fix_eq (C := fun _ => Prop) _ e)
  · ext e
    induction e using h.induction with
    | _ e ih =>
      rw [hK e]
      exact (and_congr_right fun _ => forall₂_congr fun e' he => not_congr (ih e' he)).trans
        (iff_of_eq (h.fix_eq (C := fun _ => Prop) (fun e rec => e ∈ A ∧ ∀ e' he, ¬ rec e' he) e)).symm

theorem stands_iff_of_no_objection {A K : Set E} {obj : E → E → Prop} (h : ∀ e ∈ A, ∀ e' ∈ A, ¬ obj e' e) :
    Stands A obj K ↔ K = A := by
  constructor
  · intro hK
    ext e
    exact (hK e).trans (and_iff_left_of_imp fun he e' ho he' => h e he e' ((hK e').1 he').1 ho)
  · rintro rfl e
    exact (and_iff_left_of_imp fun he e' ho he' => h e he e' he' ho).symm

theorem stands_cycle_iff {n : ℕ} {K : Set (ZMod n)} :
    Stands Set.univ (fun a b => a = b + 1) K ↔ ∀ e, e ∈ K ↔ e + 1 ∉ K := by simp [Stands]

theorem Stands.compl_of_cycle {n : ℕ} {K : Set (ZMod n)} (h : Stands Set.univ (fun a b => a = b + 1) K) :
    Stands Set.univ (fun a b => a = b + 1) Kᶜ := by
  rw [stands_cycle_iff] at h ⊢
  exact fun e => not_congr (h e)

theorem exists_stands_cycle_iff (n : ℕ) :
    (∃ K : Set (ZMod n), Stands Set.univ (fun a b => a = b + 1) K) ↔ Even n := by
  simp only [stands_cycle_iff]
  constructor
  · rintro ⟨K, h⟩
    have key (k : ℕ) : (0 : ZMod n) ∈ K ↔ ((k : ZMod n) ∈ K ↔ Even k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [ih, h k, Nat.even_add_one, Nat.cast_succ]
        tauto
    have := key n
    rw [ZMod.natCast_self] at this
    tauto
  · intro hn
    refine ⟨{e | ZMod.castHom hn.two_dvd (ZMod 2) e = 0}, fun e => ?_⟩
    simp only [Set.mem_ofPred_eq, map_add, map_one]
    generalize ZMod.castHom hn.two_dvd (ZMod 2) e = z
    revert z
    decide

theorem stands_chain_iff {m : ℕ} {K : Set ℕ} :
    Stands (Set.Iic m) (fun a b => a = b + 1) K ↔ K = {k | k ≤ m ∧ Even (m - k)} := by
  simp only [Stands, forall_eq, Set.mem_Iic]
  constructor
  · intro h
    have key (d : ℕ) : ∀ k, k + d = m → (k ∈ K ↔ Even d) := by
      induction d with
      | zero =>
        rintro k rfl
        simp [h k, h (k + 1)]
      | succ d ih =>
        intro k hk
        rw [h k, ih (k + 1) (by omega), Nat.even_add_one]
        exact and_iff_right (by omega)
    ext k
    constructor
    · exact fun hk => ⟨((h k).1 hk).1, (key (m - k) k (by have := ((h k).1 hk).1; omega)).1 hk⟩
    · exact fun ⟨hk, he⟩ => (key (m - k) k (by omega)).2 he
  · rintro rfl k
    simp only [Set.mem_ofPred_eq, Nat.even_iff]
    omega

theorem Examples.equal_readings_part : ∃ (obj : Fin 3 → Fin 3 → Prop) (c : Fin 3 → Set Bool), WellFounded obj ∧
    (Stands {0} obj {0} ∧ Stands {1} obj {1} ∧ ⋂ e ∈ ({0} : Set (Fin 3)), c e = ⋂ e ∈ ({1} : Set (Fin 3)), c e) ∧
      Stands {0, 2} obj {2} ∧ Stands {1, 2} obj {1, 2} ∧
        ⋂ e ∈ ({2} : Set (Fin 3)), c e ≠ ⋂ e ∈ ({1, 2} : Set (Fin 3)), c e := by
  refine ⟨fun a b => a = 2 ∧ b = 0, ![{true}, {true}, Set.univ], ⟨fun b => ⟨b, fun a ha => ⟨a, fun d hd => ?_⟩⟩⟩,
    ⟨?_, ?_, by simp⟩, ?_, ?_, fun h => ?_⟩
  · exact absurd (ha.1.symm.trans hd.2) (by decide)
  · intro e; fin_cases e <;> simp
  · intro e; fin_cases e <;> simp
  · intro e; fin_cases e <;> simp
  · intro e; fin_cases e <;> simp
  · have := congrArg (false ∈ ·) h
    simp at this

end Cascade.Support.Conflicts
