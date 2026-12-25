import CascadeMemory.Excursion.Confinement.ConfinedRoutes
import Cascade.Language.ImplicationTable
import Mathlib.Data.Fintype.Prod

/-!
# Confinement under changes of the steps and of the region

`ExcClosed U R` says that every excursion from `U` that ends in `U` is matched by a route inside `U`; by
`reach_iff_confined_iff` this is when reach between points of `U` can be computed inside `U`.

* If no step leaves `U`, two step relations with the same steps from `U` have the same reach from `U`
  (`reach_congr_of_noExit`); so what is reached from a point depends only on the steps from the points reached
  (`reach_congr_of_reached`).  `ExcClosed` does not give this, even for targets in `U`, and is itself not
  decided by the steps from `U` (`Examples.excClosed_outside_matters`).
* `ExcClosed` is not preserved by unions or intersections of regions (`Examples.excClosed_not_union`,
  `Examples.excClosed_not_inter`).
* For a fixed context, the condition of `fixed_context_iff` splits into `ExcClosed` for the bearers in the context and
  the same condition for excursions that end in another context (`fixed_context_iff_split`).  Neither part implies the
  other (`Examples.split_independent`).  The steps between bearers that a context allows, with the context reached left
  out, do not determine which changes of bearer are reachable (`Examples.image_not_determining`).
* On a finite type, reach, `ExcClosed` and the condition for a fixed context are decidable (`decidableReach`,
  `decidableExcClosed`, `decidableFixedContext`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Confinement

open Relation

variable {X C : Type*} {U : Set X} {R R' : X → X → Prop}

/-! ## Changing the steps -/

theorem reach_congr_of_noExit (hU : NoExit U R) (h : ∀ a ∈ U, ∀ b, R a b ↔ R' a b) {a : X} (ha : a ∈ U) (b : X) :
    ReflTransGen R a b ↔ ReflTransGen R' a b := by
  have hU' : NoExit U R' := fun x y hx hxy => hU x y hx ((h x hx y).2 hxy)
  rw [reach_iff_confined_all_iff.2 hU a ha b, reach_iff_confined_all_iff.2 hU' a ha b]
  have e : Within U R = Within U R' := by
    ext x y
    exact and_congr_right fun hx => and_congr_right fun _ => h x hx y
  rw [e]

theorem reach_congr_of_reached {a : X} (h : ∀ x, ReflTransGen R a x → ∀ y, R x y ↔ R' x y) (b : X) :
    ReflTransGen R a b ↔ ReflTransGen R' a b :=
  reach_congr_of_noExit (U := {x | ReflTransGen R a x}) (fun _ _ hx hxy => hx.tail hxy) h .refl b

/-! ## Excursions from a fixed context, by where they end -/

theorem reach_within_context_iff {S : X × C → X × C → Prop} {c : C} {x y : X} :
    ReflTransGen (Within {p | p.2 = c} S) (x, c) (y, c) ↔ ReflTransGen (InContext S c) x y := by
  refine ⟨fun h => ?_, fun h => h.lift (fun x => (x, c)) fun _ _ h => ⟨rfl, rfl, h⟩⟩
  have : ReflTransGen (InContext S c) (x, c).1 (y, c).1 := by
    refine h.lift Prod.fst ?_
    rintro ⟨a, _⟩ ⟨b, _⟩ ⟨rfl, h, h'⟩
    obtain rfl := h
    exact h'
  exact this

theorem fixed_context_iff_split (S : X × C → X × C → Prop) (c : C) :
    (∀ x y, Reachable S c x y ↔ ReflTransGen (InContext S c) x y) ↔
      ExcClosed {p | p.2 = c} S ∧
        ∀ x q, q.2 ≠ c → Exc {p | p.2 = c} S (x, c) q → ReflTransGen (InContext S c) x q.1 := by
  rw [fixed_context_iff]
  constructor
  · refine fun h => ⟨?_, fun x q _ => h x q⟩
    rintro ⟨x, _⟩ rfl ⟨y, _⟩ hy e
    obtain rfl := hy
    exact reach_within_context_iff.2 (h x _ e)
  · rintro ⟨h1, h2⟩ x ⟨y, d⟩ e
    by_cases hd : d = c
    · subst hd
      exact reach_within_context_iff.1 (h1 _ rfl _ rfl e)
    · exact h2 x _ hd e

/-! ## Deciding on a finite type -/

section Decide
open Cascade.Language.Reach

variable {X C : Type} {R : X → X → Prop}

theorem mem_reach_table_iff [DecidableEq X] [DecidableRel R] {l : List (X × X)} (hl : ∀ p, p ∈ l) (a b : X) :
    b ∈ reach (l.filter fun p => R p.1 p.2) [a] ↔ ReflTransGen R a b := by
  rw [mem_reach_iff]
  constructor
  · exact fun h => h (ReflTransGen R a) (fun p hp h => h.tail (by simpa using (List.mem_filter.1 hp).2))
      (by simp [ReflTransGen.refl])
  · intro h P hP ha
    induction h with
    | refl => exact ha a (by simp)
    | @tail b c _ hs ih => exact hP (b, c) (List.mem_filter.2 ⟨hl _, by simpa using hs⟩) ih

/-- Reach in a finite type, decided by closing `[a]` under the listed steps. -/
@[instance_reducible]
def decidableReach [Fintype X] [DecidableEq X] (R : X → X → Prop) [DecidableRel R] : DecidableRel (ReflTransGen R) :=
  fun a b => Quotient.recOnSubsingleton (motive := fun s : Multiset (X × X) => (∀ p, p ∈ s) →
    Decidable (ReflTransGen R a b)) (Finset.univ : Finset (X × X)).val
    (fun _ hl => decidable_of_iff _ (mem_reach_table_iff hl a b)) Finset.mem_univ

variable [Fintype X] [DecidableEq X]

/-- One excursion, decided by its first step. -/
@[instance_reducible]
def decidableExc (U : Set X) [DecidablePred (· ∈ U)] (R : X → X → Prop) [DecidableRel R] : DecidableRel (Exc U R) :=
  have := decidableReach fun x y => x ∉ U ∧ R x y
  fun a b => inferInstanceAs (Decidable (∃ z, R a z ∧ ReflTransGen (fun x y => x ∉ U ∧ R x y) z b))

/-- `ExcClosed` in a finite type. -/
@[instance_reducible]
def decidableExcClosed (U : Set X) [DecidablePred (· ∈ U)] (R : X → X → Prop) [DecidableRel R] :
    Decidable (ExcClosed U R) :=
  have := decidableExc U R
  have : DecidableRel (Within U R) := fun a b => inferInstanceAs (Decidable (a ∈ U ∧ b ∈ U ∧ R a b))
  have := decidableReach (Within U R)
  inferInstanceAs (Decidable (∀ a ∈ U, ∀ b ∈ U, Exc U R a b → ReflTransGen (Within U R) a b))

/-- Whether the changes of bearer reachable from `c` are those made in `c`, for finitely many bearers and contexts. -/
@[instance_reducible]
def decidableFixedContext [Fintype C] [DecidableEq C] (S : X × C → X × C → Prop) [DecidableRel S] (c : C) :
    Decidable (∀ x y, Reachable S c x y ↔ ReflTransGen (InContext S c) x y) :=
  have : DecidablePred (· ∈ {p : X × C | p.2 = c}) := fun p => inferInstanceAs (Decidable (p.2 = c))
  have := decidableExc {p : X × C | p.2 = c} S
  have : DecidableRel (InContext S c) := fun x y => inferInstanceAs (Decidable (S (x, c) (y, c)))
  have := decidableReach (InContext S c)
  decidable_of_iff _ (fixed_context_iff S c).symm

end Decide

/-! ## Limits -/

namespace Examples

theorem excClosed_outside_matters :
    let U : Set (Fin 3) := {0, 1}
    let R : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 2
    let R' : Fin 3 → Fin 3 → Prop := fun x y => R x y ∨ (x = 2 ∧ y = 1)
    (∀ a ∈ U, ∀ b, R a b ↔ R' a b) ∧ ExcClosed U R ∧ ¬ ExcClosed U R' ∧
      ¬ ReflTransGen R 0 1 ∧ ReflTransGen R' 0 1 := by
  intro U R R'
  have h01 : ReflTransGen R' 0 1 := .head (b := 2) (.inl ⟨rfl, rfl⟩) (.single (.inr ⟨rfl, rfl⟩))
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, h01⟩
  · rintro a (rfl | rfl) b <;> simp [R, R']
  · rintro a ha b hb ⟨z, ⟨rfl, rfl⟩, h⟩
    have : b = 2 := NoExit.mem (U := {2}) (by rintro _ _ rfl ⟨-, h, -⟩; simp at h) rfl h
    subst this
    simp [U] at hb
  · have := (reach_iff_confined_iff.2 h 0 (.inl rfl) 1 (.inr rfl)).1 h01
    obtain h | ⟨c, ⟨-, hc, h⟩, -⟩ := this.cases_head
    · simp at h
    · rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
      · simp [U] at hc
      · simp at h
  · have : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
      NoExit.mem (by rintro _ _ - ⟨-, rfl⟩; exact .inr rfl) (.inl rfl) h
    simp at this

theorem excClosed_singleton {X : Type*} (R : X → X → Prop) (a : X) : ExcClosed {a} R := by
  rintro _ rfl _ rfl _
  exact .refl

theorem excClosed_not_union :
    let R : Fin 3 → Fin 3 → Prop := fun x y => y = x + 1
    ExcClosed {0} R ∧ ExcClosed {2} R ∧ ¬ NoExit {0} R ∧ ¬ NoExit {2} R ∧ ¬ ExcClosed ({0} ∪ {2}) R := by
  refine ⟨excClosed_singleton _ _, excClosed_singleton _ _, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h 0 1 rfl rfl) (by simp)
  · exact absurd (h 2 0 rfl rfl) (by simp)
  · have := h 0 (.inl rfl) 2 (.inr rfl) ⟨1, rfl, .single ⟨by simp, rfl⟩⟩
    obtain h | ⟨c, ⟨-, hc, rfl⟩, -⟩ := this.cases_head
    · simp at h
    · simp at hc

theorem excClosed_not_inter :
    let R : Fin 4 → Fin 4 → Prop := fun x y => (x = 0 ∧ (y = 2 ∨ y = 3)) ∨ ((x = 2 ∨ x = 3) ∧ y = 1)
    ExcClosed {0, 1, 2} R ∧ ExcClosed {0, 1, 3} R ∧ ¬ ExcClosed ({0, 1, 2} ∩ {0, 1, 3}) R := by
  intro R
  have fact : ∀ m : Fin 4, m = 2 ∨ m = 3 → ∀ a z c, R a z → R z c → (¬ z = 0 ∧ ¬ z = 1 ∧ ¬ z = m) → a = 0 ∧ c = 1 := by
    decide
  have key : ∀ m : Fin 4, m = 2 ∨ m = 3 → ExcClosed {0, 1, m} R := by
    rintro m hm a ha b hb ⟨z, hz, h⟩
    have direct : ∀ a b, a ∈ ({0, 1, m} : Set (Fin 4)) → b ∈ ({0, 1, m} : Set (Fin 4)) → R a b →
        ReflTransGen (Within {0, 1, m} R) a b := fun a b ha hb h => .single ⟨ha, hb, h⟩
    by_cases hzU : z ∈ ({0, 1, m} : Set (Fin 4))
    · obtain rfl | ⟨_, h, -⟩ := h.cases_head
      · exact direct _ _ ha hb hz
      · exact absurd hzU h.1
    · obtain rfl | ⟨c, ⟨-, hc⟩, h⟩ := h.cases_head
      · exact absurd hb hzU
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ c = 1 := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hzU
        exact fact m hm a z c hz hc hzU
      obtain rfl : b = 1 := by
        obtain h | ⟨_, h, -⟩ := h.cases_head
        · exact h.symm
        · exact absurd (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) h.1
      exact .head (b := m) ⟨ha, by simp, .inl ⟨rfl, hm⟩⟩ (.single ⟨by simp, hb, .inr ⟨hm, rfl⟩⟩)
  refine ⟨key 2 (.inl rfl), key 3 (.inr rfl), fun h => ?_⟩
  have := h 0 (by simp) 1 (by simp) ⟨2, .inl ⟨rfl, .inl rfl⟩, .single ⟨by simp, .inr ⟨.inl rfl, rfl⟩⟩⟩
  obtain h | ⟨c, ⟨-, hc, h⟩, -⟩ := this.cases_head
  · simp at h
  · rcases h with ⟨-, rfl | rfl⟩ | ⟨h, -⟩
    · simp at hc
    · simp at hc
    · simp at h

theorem split_independent :
    let S : Bool → Bool × Bool → Bool × Bool → Prop := fun d p q =>
      (p = (false, true) ∧ q = (false, false)) ∨ (p = (false, false) ∧ q = (true, d))
    let Off : Bool → Prop := fun d => ∀ x q, q.2 ≠ true → Exc {p | p.2 = true} (S d) (x, true) q →
      ReflTransGen (InContext (S d) true) x q.1
    (ExcClosed {p | p.2 = true} (S false) ∧ ¬ Off false) ∧ (¬ ExcClosed {p | p.2 = true} (S true) ∧ Off true) := by
  intro S Off
  have no : ∀ d x y, ¬ InContext (S d) true x y := by
    rintro d x y (⟨-, h⟩ | ⟨h, -⟩) <;> simp at h
  have stuck : ∀ d x y, ReflTransGen (InContext (S d) true) x y → x = y := fun d x y h =>
    h.cases_head.elim id fun ⟨_, h, _⟩ => (no _ _ _ h).elim
  have e : ∀ d, Exc {p | p.2 = true} (S d) (false, true) (true, d) := fun d =>
    ⟨(false, false), .inl ⟨rfl, rfl⟩, .single ⟨by simp, .inr ⟨rfl, rfl⟩⟩⟩
  refine ⟨⟨?_, fun h => Bool.false_ne_true (stuck _ _ _ (h false _ (by simp) (e false)))⟩, fun h => ?_, ?_⟩
  · rintro ⟨x, _⟩ rfl ⟨y, _⟩ hy ⟨z, hz, h⟩
    have hz' : z.2 = false := by rcases hz with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    have := NoExit.mem (U := {p : Bool × Bool | p.2 = false})
      (by rintro _ _ - ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> rfl) hz' h
    exact (Bool.false_ne_true (Eq.trans (Eq.symm this) hy)).elim
  · exact Bool.false_ne_true (stuck _ _ _ (reach_within_context_iff.1 (h _ rfl _ rfl (e true))))
  · rintro x ⟨y, d⟩ hd ⟨z, hz, h⟩
    obtain ⟨rfl, rfl⟩ : x = false ∧ z = (false, false) := by
      rcases hz with ⟨h', rfl⟩ | ⟨h', -⟩ <;> simp at h'
      exact ⟨h', rfl⟩
    obtain h | ⟨c, ⟨-, hc⟩, h⟩ := h.cases_head
    · rw [← h]
    · obtain rfl : c = (true, true) := by rcases hc with ⟨h, -⟩ | ⟨-, h⟩ <;> simp_all
      obtain h | ⟨_, h, -⟩ := h.cases_head
      · exact absurd (congrArg Prod.snd h).symm hd
      · exact absurd rfl h.1

theorem image_not_determining :
    let S : Bool → Bool × Bool → Bool × Bool → Prop := fun d p q =>
      (p = (false, true) ∧ q = (false, d)) ∨ (p = (false, false) ∧ q = (true, false))
    (∀ c x y, (∃ c', S true (x, c) (y, c')) ↔ ∃ c', S false (x, c) (y, c')) ∧
      ¬ Reachable (S true) true false true ∧ Reachable (S false) true false true := by
  intro S
  refine ⟨fun c x y => by cases c <;> cases x <;> cases y <;> simp [S], ?_,
    false, .head (b := (false, false)) (.inl ⟨rfl, rfl⟩) (.single (.inr ⟨rfl, rfl⟩))⟩
  rintro ⟨c, h⟩
  have := NoExit.mem (U := {(false, true)}) (by rintro _ _ rfl (⟨-, rfl⟩ | ⟨h, -⟩); exacts [rfl, by simp at h]) rfl h
  simp at this

end Examples

end Cascade.Excursion.Confinement
