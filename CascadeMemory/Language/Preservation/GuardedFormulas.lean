import CascadeMemory.Language.Preservation.FiniteConverses
import CascadeMemory.Language.DisjointUnion.PositiveExistential

/-!
# Guarded formulas and guarded bisimulation

In a guarded formula every quantified tuple is confined by one atom, a relation or an equality, that contains the free
variables of what is said about the tuple.  Between finite interpretations two assignments agree on the guarded formulas
over a set of variables if and only if a guarded bisimulation relates them there (`agree_iff_bisimilar`).  Names may
fail to denote, sorts may overlap, and neither the starting tuple nor an element need be guarded or reachable.
-/

set_option autoImplicit false

namespace Cascade.Language.GuardedFormulas

open Function DisjointUnion

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'}

/-- Relation atoms and equalities. -/
def Atom : Formula σ → Prop
  | .rel _ _ | .eq _ _ => True
  | _ => False

/-- **The guarded fragment.**  `∀ y (α → φ)` is `¬ ∃ y (α ∧ ¬ φ)`; the guard `x = x` admits a single variable. -/
inductive Guarded : Formula σ → Prop
  | tt : Guarded .tt
  | atom {α} : Atom α → Guarded α
  | not {φ} : Guarded φ → Guarded (.not φ)
  | and {φ ψ} : Guarded φ → Guarded ψ → Guarded (.and φ ψ)
  | or {φ ψ} : Guarded φ → Guarded ψ → Guarded (.or φ ψ)
  | exs (Q) {α φ} : Atom α → Guarded φ → (∀ x, free x φ → free x α) → Guarded (.exs Q (.and α φ))

/-- `ρ₁` comes from `ρ` by giving the variables of `Q`, in turn, values in the domains of their sorts. -/
def Ext (I : Interp σ E) : List (ℕ × σ.sort) → Assign E → Assign E → Prop
  | [], ρ, ρ₁ => ρ₁ = ρ
  | (x, s) :: Q, ρ, ρ₁ => ∃ e ∈ I.dom s, Ext I Q (update ρ x (some e)) ρ₁

theorem sat_exs {φ : Formula σ} : ∀ (Q : List (ℕ × σ.sort)) (ρ : Assign E),
    sat I ρ (.exs Q φ) ↔ ∃ ρ₁, Ext I Q ρ ρ₁ ∧ sat I ρ₁ φ
  | [], _ => by simp [Ext, Formula.exs]
  | _ :: Q, _ => by
    simp only [Formula.exs, sat, sat_exs Q, Ext]
    exact ⟨fun ⟨e, he, ρ₁, h, h'⟩ => ⟨ρ₁, ⟨e, he, h⟩, h'⟩, fun ⟨ρ₁, ⟨e, he, h⟩, h'⟩ => ⟨e, he, ρ₁, h, h'⟩⟩

theorem ext_finite [Finite E] : ∀ (Q : List (ℕ × σ.sort)) (ρ : Assign E), {ρ₁ | Ext I Q ρ ρ₁}.Finite
  | [], ρ => Set.finite_singleton ρ
  | (_, s) :: Q, _ => ((I.dom s).toFinite.biUnion fun _ _ => ext_finite Q _).subset
      fun _ ⟨_, he, h⟩ => Set.mem_biUnion he h

/-- The variables free in `α`. -/
def vars (α : Formula σ) : Set ℕ := {x | free x α}

/-- Every free variable of `∃ Q, α` lies in `V`. -/
def Within (V : Set ℕ) (Q : List (ℕ × σ.sort)) (α : Formula σ) : Prop := ∀ x, free x (.exs Q α) → x ∈ V

/-- One direction of a guarded bisimulation.  `Z V ρ ρ'` relates the tuples `ρ` and `ρ'` indexed by the variables `V`:
atoms over `V` pass from the first to the second, and every guarded tuple reached from the first is matched from the
second, the matched tuples being related on the variables of the guard. -/
structure Forth (I : Interp σ E) (J : Interp σ E') (Z : Set ℕ → Assign E → Assign E' → Prop) : Prop where
  atom {V ρ ρ'} : Z V ρ ρ' → ∀ α : Formula σ, Atom α → vars α ⊆ V → sat I ρ α → sat J ρ' α
  move {V ρ ρ'} : Z V ρ ρ' → ∀ Q (α : Formula σ), Atom α → Within V Q α → ∀ ρ₁, Ext I Q ρ ρ₁ → sat I ρ₁ α →
    ∃ ρ₁', Ext J Q ρ' ρ₁' ∧ sat J ρ₁' α ∧ Z (vars α) ρ₁ ρ₁'

/-- **A guarded bisimulation**: a family of partial isomorphisms between tuples, with back and forth along guards. -/
def Bisim (I : Interp σ E) (J : Interp σ E') (Z : Set ℕ → Assign E → Assign E' → Prop) : Prop :=
  Forth I J Z ∧ Forth J I fun V ρ' ρ => Z V ρ ρ'

theorem free_exs {x : ℕ} {φ ψ : Formula σ} (h : free x φ → free x ψ) :
    ∀ Q : List (ℕ × σ.sort), free x (.exs Q φ) → free x (.exs Q ψ)
  | [] => h
  | _ :: Q => And.imp_right (free_exs h Q)

theorem Bisim.sat_iff {Z : Set ℕ → Assign E → Assign E' → Prop} (hZ : Bisim I J Z) {φ : Formula σ} (hφ : Guarded φ) :
    ∀ {V ρ ρ'}, Z V ρ ρ' → vars φ ⊆ V → (sat I ρ φ ↔ sat J ρ' φ) := by
  induction hφ with
  | tt => exact fun _ _ => Iff.rfl
  | atom h => exact fun hz hv => ⟨hZ.1.atom hz _ h hv, hZ.2.atom hz _ h hv⟩
  | not _ ih => exact fun hz hv => not_congr (ih hz hv)
  | and _ _ ih ih' => exact fun hz hv => and_congr (ih hz fun _ h => hv (.inl h)) (ih' hz fun _ h => hv (.inr h))
  | or _ _ ih ih' => exact fun hz hv => or_congr (ih hz fun _ h => hv (.inl h)) (ih' hz fun _ h => hv (.inr h))
  | exs Q hα _ hf ih =>
    intro V ρ ρ' hz hv
    have hw : Within V Q _ := fun x h => hv (free_exs (ψ := .and _ _) .inl Q h)
    rw [sat_exs, sat_exs]
    constructor
    · rintro ⟨ρ₁, h, h1, h2⟩
      obtain ⟨ρ₁', h', h1', hz'⟩ := hZ.1.move hz Q _ hα hw ρ₁ h h1
      exact ⟨ρ₁', h', h1', (ih hz' hf).1 h2⟩
    · rintro ⟨ρ₁, h, h1, h2⟩
      obtain ⟨ρ₁', h', h1', hz'⟩ := hZ.2.move hz Q _ hα hw ρ₁ h h1
      exact ⟨ρ₁', h', h1', (ih hz' hf).2 h2⟩

/-- The guarded formulas over `V`. -/
def over (V : Set ℕ) : Set (Formula σ) := {φ | Guarded φ ∧ vars φ ⊆ V}

theorem forth_carries [Finite E'] : Forth I J fun V ρ ρ' => Carries (over V) I ρ J ρ' where
  atom h α hα hv := h α ⟨.atom hα, hv⟩
  move {V ρ ρ'} h Q α hα hw ρ₁ h₁ hs := by
    by_contra hn
    push Not at hn
    obtain ⟨φ, hφ, ht, hf⟩ := exists_separating (C := over (vars α)) (I := I) (J := J) (ρ := ρ₁)
      ⟨.tt, fun _ h => h.elim⟩
      (fun φ h ψ h' => ⟨h.1.and h'.1, fun _ hx => Or.elim hx (fun hx => h.2 hx) fun hx => h'.2 hx⟩)
      ((ext_finite (I := J) Q ρ').subset (Set.sep_subset _ fun ρ₁' => sat J ρ₁' α)) fun ρ₁' h' => hn ρ₁' h'.1 h'.2
    obtain ⟨ρ₁', h', ha, hs'⟩ := (sat_exs Q ρ').1 (h (.exs Q (.and α φ))
      ⟨.exs Q hα hφ.1 fun _ hx => hφ.2 hx,
        fun x hx => hw x (free_exs (φ := .and _ _) (fun hx => Or.elim hx id fun hx => hφ.2 hx) Q hx)⟩
      ((sat_exs Q ρ).2 ⟨ρ₁, h₁, hs, ht⟩))
    exact hf ρ₁' ⟨h', ha⟩ hs'

theorem agree_iff_bisimilar [Finite E] [Finite E'] {V : Set ℕ} {ρ : Assign E} {ρ' : Assign E'} :
    (∀ φ : Formula σ, Guarded φ → vars φ ⊆ V → (sat I ρ φ ↔ sat J ρ' φ)) ↔ ∃ Z, Bisim I J Z ∧ Z V ρ ρ' := by
  constructor
  · intro h
    refine ⟨fun V ρ ρ' => Carries (over V) I ρ J ρ', ⟨forth_carries, ?_⟩, fun φ hφ => (h φ hφ.1 hφ.2).1⟩
    have hs : (fun V ρ' ρ => Carries (over V) I ρ J ρ') = fun V ρ' ρ => Carries (over V) J ρ' I ρ := by
      funext V ρ' ρ; exact propext ⟨.symm fun _ h => ⟨h.1.not, h.2⟩, .symm fun _ h => ⟨h.1.not, h.2⟩⟩
    rw [hs]; exact forth_carries
  · rintro ⟨Z, hZ, hz⟩ φ hφ hv
    exact hZ.sat_iff hφ hz hv

end Cascade.Language.GuardedFormulas
