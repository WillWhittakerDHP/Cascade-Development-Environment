import CascadeMemory.Language.Preservation.DepthAndVariables
import Mathlib.Logic.Equiv.Nat

/-!
# Polarized formulas with any variables and quantifiers

`BackForth Set.univ Set.univ A B` is a back-and-forth system in which every variable may be given a value of every sort.
When the domains of two interpretations are finite, whatever the signature and the supply of names, the formulas of
`Polarized A B` are carried from one to the other exactly by such systems (`carries_polarized_iff`).  With all symbols
on both sides the formulas are all formulas, and agreement on them is a back-and-forth system (`agree_iff_backForth`).
Without sorts there are no quantifiers, and atoms are enough (`carries_polarized_iff_atoms`).

Finite domains are needed: two assignments with infinitely many values agree on every formula although no system relates
them (`InfiniteDomains.agree`, `InfiniteDomains.no_backForth`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function DisjointUnion

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {A B : Set σ.rel}
  {ρ : Assign E} {ρ' : Assign E'}

theorem carries_polarized_swap (h : Carries (Polarized A B) I ρ J ρ') : Carries (Polarized B A) J ρ' I ρ :=
  h.symm fun _ => not_mem_polarized.2

theorem carries_polarized_iff (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) :
    Carries (Polarized A B) I ρ J ρ' ↔ ∃ Z, BackForth Set.univ Set.univ A B I J Z ∧ Z ρ ρ' := by
  rw [← withinVars_univ, carries_within_iff hI hJ]

theorem agree_iff_backForth (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) :
    (∀ φ : Formula σ, sat I ρ φ ↔ sat J ρ' φ) ↔
      ∃ Z, BackForth Set.univ Set.univ Set.univ Set.univ I J Z ∧ Z ρ ρ' := by
  rw [← carries_polarized_iff hI hJ]
  exact ⟨fun h φ _ => (h φ).1, fun h φ => ⟨h φ ⟨fun _ _ => trivial, fun _ _ => trivial⟩,
    carries_polarized_swap h φ ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩⟩

theorem carries_polarized_iff_atoms [IsEmpty σ.sort] :
    Carries (Polarized A B) I ρ J ρ' ↔ AtomsPass Set.univ A B I J ρ ρ' := by
  rw [carries_polarized_iff isEmptyElim isEmptyElim]
  exact ⟨fun ⟨_, hZ, h⟩ => hZ.atoms h, fun h => ⟨fun τ τ' => τ = ρ ∧ τ' = ρ',
    ⟨by rintro _ _ ⟨rfl, rfl⟩; exact h, fun _ _ _ s => isEmptyElim s, fun _ _ _ s => isEmptyElim s⟩, rfl, rfl⟩⟩

/-! ## Infinite domains -/

namespace InfiniteDomains

/-- The elements of `F`, all in the one domain, without names or relations. -/
def bare (F : Type) : Interp bareSig F := ⟨fun _ => Set.univ, fun _ => none, fun _ _ => False⟩

/-- Every number is the value of two variables. -/
def all : Assign ℕ := fun x => some (x / 2)

/-- Every number is the value of two variables, and one element is the value of none. -/
def allButOne : Assign (Option ℕ) := fun x => some (some (x / 2))

theorem exists_free_lt {τ : Signature} (φ : Formula τ) : ∃ N, ∀ x, free x φ → x < N := by
  have ht (t : Term) : ∃ N, ∀ x, freeT x t → x < N := by
    cases t with
    | var y => exact ⟨y + 1, fun x h => by cases h; omega⟩
    | const c => exact ⟨0, fun _ h => h.elim⟩
  have two {p q : ℕ → Prop} : (∃ N, ∀ x, p x → x < N) → (∃ N, ∀ x, q x → x < N) → ∃ N, ∀ x, p x ∨ q x → x < N :=
    fun ⟨M, h⟩ ⟨N, h'⟩ => ⟨max M N, fun x hx => hx.elim (fun hx => lt_max_of_lt_left (h x hx))
      fun hx => lt_max_of_lt_right (h' x hx)⟩
  induction φ with
  | tt | ff => exact ⟨0, fun _ h => h.elim⟩
  | not φ ih => exact ih
  | and φ ψ ih ih' | or φ ψ ih ih' => exact two ih ih'
  | rel r ts =>
    induction ts with
    | nil => exact ⟨0, fun _ ⟨_, h, _⟩ => by simp at h⟩
    | cons t ts ih =>
      obtain ⟨N, h⟩ := two (ht t) ih
      refine ⟨N, fun x ⟨u, hu, hx⟩ => h x ?_⟩
      rcases List.mem_cons.1 hu with rfl | hu
      exacts [.inl hx, .inr ⟨u, hu, hx⟩]
  | eq t u => exact two (ht t) (ht u)
  | ex y s φ ih | all y s φ ih => exact ih.imp fun N h x hx => h x hx.2

theorem agree (φ : Formula bareSig) : sat (bare ℕ) all φ ↔ sat (bare (Option ℕ)) allButOne φ := by
  obtain ⟨N, hN⟩ := exists_free_lt φ
  let f : ℕ → Option ℕ := fun n => if n < N then some n else if n = N then none else some (n - 1)
  let g : Option ℕ → ℕ := fun o => o.elim N fun n => if n < N then n else n + 1
  have hgf : LeftInverse g f := fun n => by
    rcases lt_trichotomy n N with h | rfl | h
    · simp [f, g, h]
    · simp [f, g]
    · simp [f, g, show ¬ n < N by omega, show n ≠ N by omega, show ¬ n - 1 < N by omega]; omega
  have hfg : RightInverse g f := fun o => by
    cases o with
    | none => simp [f, g]
    | some n =>
      by_cases h : n < N
      · simp [f, g, h]
      · simp [f, g, h, show ¬ n + 1 < N by omega, show n + 1 ≠ N by omega]
  let i : Iso (bare ℕ) (bare (Option ℕ)) :=
    ⟨⟨f, g, hgf, hfg⟩, fun _ _ => Iff.rfl, fun _ => rfl, fun r => r.elim⟩
  rw [← i.sat_iff φ all]
  refine sat_congr_free φ _ _ fun x hx => ?_
  have : x / 2 < N := (Nat.div_le_self _ _).trans_lt (hN x hx)
  change some (f (x / 2)) = _
  simp only [f, if_pos this, allButOne]

theorem no_backForth (A B : Set bareSig.rel) : ¬ ∃ Z,
    BackForth Set.univ Set.univ A B (bare ℕ) (bare (Option ℕ)) Z ∧ Z all allButOne := by
  rintro ⟨Z, hZ, h⟩
  obtain ⟨e, -, h'⟩ := hZ.back h 0 trivial () trivial none trivial
  have := ((hZ.atoms h').eq (.var 0) (.var (2 * e + 1)) trivial trivial).1
    ⟨e, by simp [Term.eval], by simp [Term.eval, all]; omega⟩
  simp [sat, Term.eval, allButOne] at this

end InfiniteDomains

end Cascade.Language
