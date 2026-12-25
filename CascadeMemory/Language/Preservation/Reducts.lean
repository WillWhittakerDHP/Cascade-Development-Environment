import Cascade.Language.Preservation
import Mathlib.Data.Set.Finite.Lattice

/-!
# Reducts and renamed symbols

Renaming the sorts and relation symbols of a formula is dual to taking reducts of interpretations (`sat_map`), and every
formula is a renamed formula over the signature of finitely many of its own symbols (`Formula.exists_map_eq`).
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ τ : Signature} {E : Type} {s : τ.sort → σ.sort} {r : τ.rel → σ.rel}

/-- The interpretation of `τ` that reads each symbol as its image in `σ`.  Names are kept. -/
def Interp.reduct (s : τ.sort → σ.sort) (r : τ.rel → σ.rel) (J : Interp σ E) : Interp τ E :=
  ⟨J.dom ∘ s, J.const, J.holds ∘ r⟩

/-- The formula with every sort and relation symbol replaced by its image. -/
def Formula.map (s : τ.sort → σ.sort) (r : τ.rel → σ.rel) : Formula τ → Formula σ
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (φ.map s r)
  | .and φ ψ => .and (φ.map s r) (ψ.map s r)
  | .or φ ψ => .or (φ.map s r) (ψ.map s r)
  | .rel q ts => .rel (r q) ts
  | .eq t u => .eq t u
  | .ex x a φ => .ex x (s a) (φ.map s r)
  | .all x a φ => .all x (s a) (φ.map s r)

theorem Formula.posEx_map : ∀ {φ : Formula τ}, (φ.map s r).PosEx ↔ φ.PosEx
  | .tt | .ff | .rel _ _ | .eq _ _ | .not _ | .all _ _ _ => Iff.rfl
  | .and _ _ | .or _ _ => and_congr posEx_map posEx_map
  | .ex _ _ φ => posEx_map (φ := φ)

theorem sat_map {J : Interp σ E} : ∀ {φ : Formula τ} {ρ : Assign E}, sat J ρ (φ.map s r) ↔ sat (J.reduct s r) ρ φ := by
  have ev (ρ : Assign E) (t : Term) : t.eval (J.reduct s r) ρ = t.eval J ρ := by cases t <;> rfl
  have evs (ρ : Assign E) (ts : List Term) : Term.evalList (J.reduct s r) ρ ts = Term.evalList J ρ ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [Term.evalList, ih, ev]
  intro φ
  induction φ with
  | tt | ff => exact Iff.rfl
  | not φ ih => exact not_congr ih
  | and φ ψ ih ih' => exact and_congr ih ih'
  | or φ ψ ih ih' => exact or_congr ih ih'
  | rel q ts => intro ρ; simp only [Formula.map, sat, evs]; rfl
  | eq t u => intro ρ; simp only [Formula.map, sat, ev]
  | ex x a φ ih => exact exists_congr fun _ => and_congr_right fun _ => ih
  | all x a φ ih => exact forall_congr' fun _ => forall_congr' fun _ => ih

theorem Formula.exists_map_eq (ψ : Formula σ) : ∃ (S : Set σ.sort) (R : Set σ.rel), S.Finite ∧ R.Finite ∧
    ∀ S' R', S ⊆ S' → R ⊆ R' → ∃ φ : Formula ⟨S', R', fun _ => []⟩, φ.map Subtype.val Subtype.val = ψ := by
  have two {φ ψ : Formula σ} {S S₂ : Set σ.sort} {R R₂ : Set σ.rel}
      (op : ∀ {τ : Signature}, Formula τ → Formula τ → Formula τ)
      (hop : ∀ {τ : Signature} (s : τ.sort → σ.sort) (r : τ.rel → σ.rel) a b,
        (op a b).map s r = op (a.map s r) (b.map s r))
      (hS : S.Finite) (hR : R.Finite) (h : ∀ S' R', S ⊆ S' → R ⊆ R' →
        ∃ x : Formula ⟨S', R', fun _ => []⟩, x.map Subtype.val Subtype.val = φ)
      (hS₂ : S₂.Finite) (hR₂ : R₂.Finite) (h₂ : ∀ S' R', S₂ ⊆ S' → R₂ ⊆ R' →
        ∃ x : Formula ⟨S', R', fun _ => []⟩, x.map Subtype.val Subtype.val = ψ) :
      ∃ (S : Set σ.sort) (R : Set σ.rel), S.Finite ∧ R.Finite ∧ ∀ S' R', S ⊆ S' → R ⊆ R' →
        ∃ x : Formula ⟨S', R', fun _ => []⟩, x.map Subtype.val Subtype.val = op φ ψ := by
    refine ⟨S ∪ S₂, R ∪ R₂, hS.union hS₂, hR.union hR₂, fun S' R' a b => ?_⟩
    obtain ⟨x, rfl⟩ := h S' R' (Set.subset_union_left.trans a) (Set.subset_union_left.trans b)
    obtain ⟨y, rfl⟩ := h₂ S' R' (Set.subset_union_right.trans a) (Set.subset_union_right.trans b)
    exact ⟨op x y, hop _ _ x y⟩
  have fin0 {α : Type} : (∅ : Set α).Finite := Set.finite_empty
  induction ψ with
  | tt => exact ⟨∅, ∅, fin0, fin0, fun _ _ _ _ => ⟨.tt, rfl⟩⟩
  | ff => exact ⟨∅, ∅, fin0, fin0, fun _ _ _ _ => ⟨.ff, rfl⟩⟩
  | eq t u => exact ⟨∅, ∅, fin0, fin0, fun _ _ _ _ => ⟨.eq t u, rfl⟩⟩
  | rel q ts => exact ⟨∅, {q}, fin0, Set.finite_singleton q, fun _ R' _ h => ⟨.rel (⟨q, h rfl⟩ : R') ts, rfl⟩⟩
  | not φ ih =>
    obtain ⟨S, R, a, b, h⟩ := ih
    exact ⟨S, R, a, b, fun S' R' h1 h2 => (h S' R' h1 h2).imp' .not fun _ h => congrArg Formula.not h⟩
  | and φ ψ ih ih' =>
    obtain ⟨S, R, a, b, h⟩ := ih; obtain ⟨S₂, R₂, a₂, b₂, h₂⟩ := ih'
    exact two .and (fun _ _ _ _ => rfl) a b h a₂ b₂ h₂
  | or φ ψ ih ih' =>
    obtain ⟨S, R, a, b, h⟩ := ih; obtain ⟨S₂, R₂, a₂, b₂, h₂⟩ := ih'
    exact two .or (fun _ _ _ _ => rfl) a b h a₂ b₂ h₂
  | ex x s φ ih =>
    obtain ⟨S, R, a, b, h⟩ := ih
    refine ⟨insert s S, R, a.insert s, b, fun S' R' h1 h2 => ?_⟩
    obtain ⟨y, rfl⟩ := h S' R' ((Set.subset_insert ..).trans h1) h2
    exact ⟨.ex x (⟨s, h1 (.inl rfl)⟩ : S') y, rfl⟩
  | all x s φ ih =>
    obtain ⟨S, R, a, b, h⟩ := ih
    refine ⟨insert s S, R, a.insert s, b, fun S' R' h1 h2 => ?_⟩
    obtain ⟨y, rfl⟩ := h S' R' ((Set.subset_insert ..).trans h1) h2
    exact ⟨.all x (⟨s, h1 (.inl rfl)⟩ : S') y, rfl⟩

end Cascade.Language
