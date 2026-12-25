import Cascade.Assembly
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Setoid.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import CascadeMemory.Form.Splits.Closure.Basic

open Cascade.Form.Splits (RelSplits Splits SplitsS splits_iff_conj glue relSplits_iff_of_splits splits_meet
  splits_of_ker splits_trivial)


/-!
# Groupings along which a criterion splits, and their meets

A **whole criterion** is a set `C` of joint configurations `x : ∀ i, X i` of heterogeneous coordinates.
A **grouping** of the coordinates is a map `blk : ι → κ` (its fibres are the groups).  The vocabulary (`glue`, `Splits`,
`SplitsS`, `Agree`, `Local`, `RelSplits`) and its first lemmas are in `Form/Splits/Closure/Basic.lean`; there `C` splits
along `blk` iff it is a conjunction of conditions each reading only one group (`splits_iff_conj`).

* `splits_two_iff_rect`: for two groups splitting is rectangularity (`Assembly.Rect`).
* `splits_coarsen`: coarser groupings preserve splitting.  `splits_meet`: if `C` splits along two groupings it splits
  along their common refinement.
* `Examples.RouteIsolation`: the criterion `(¬trap ∨ ¬valve) ∧ ¬plug` (passing = `true`) splits along
  `{trap, valve} | {plug}` (`plug_separable`) and along no grouping separating trap from valve
  (`not_splits_of_separates`).  The block `{trap, valve}` carries a disjunction of unary conditions (`route_disj`), so
  the criterion is a tree of a conjunction and a disjunction with single coordinates at its leaves (`isolates_tree`).
* `relSplits_meet`: relative to an admitted family `Γ` that splits along two groupings, relative splitting along both
  gives relative splitting along their common refinement.
* `Examples.CorrelatedFamily.no_meet`: without that hypothesis this fails.  With `Γ = {x | x₀ = x₁}` and
  `C = {x | x₀ ≠ x₂}`, `C` splits relative to `Γ` along `{0,2}|{1}` and along `{1,2}|{0}`, but not along the discrete
  grouping.  `Γ` itself splits along no grouping that separates `0` from `1` (`Γ_not_splits`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.Assembly

section General

variable {ι : Type} {X : ι → Type}


theorem splits_coarsen {κ κ' : Type} (blk : ι → κ) (f : κ → κ') {C : Set (∀ i, X i)}
    (h : Splits blk C) : Splits (f ∘ blk) C := fun y hy => h (fun k => y (f k)) (fun k => hy (f k))


end General

/-! ## Finitely many coordinates -/

section Finest

variable {ι : Type} {X : ι → Type}


instance [Finite ι] : Finite (Setoid ι) :=
  Finite.of_injective (fun r : Setoid ι => (r : ι → ι → Prop))
    (fun r s h => Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b))

end Finest

/-! ## Two groups: rectangles -/

section Two

variable {A B : Type}

/-- Product coordinates as a dependent family on `Bool`. -/
def pr (A B : Type) : Bool → Type := fun b => if b then A else B

def toPi (p : A × B) : ∀ b, pr A B b
  | true => (p.1 : A)
  | false => (p.2 : B)

def ofPi (x : ∀ b, pr A B b) : A × B := (x true, x false)

theorem ofPi_toPi (p : A × B) : ofPi (toPi p) = p := rfl

theorem toPi_ofPi (x : ∀ b, pr A B b) : toPi (ofPi x) = x := by
  funext b; cases b <;> rfl

theorem splits_two_iff_rect (Γ : Set (A × B)) :
    Splits (id : Bool → Bool) (ofPi ⁻¹' Γ) ↔ Rect Γ := by
  constructor
  · intro h p hp p' hp'
    have := h (fun b => if b then toPi p else toPi p') (by
      intro b; cases b
      · simpa [ofPi_toPi] using hp'
      · simpa [ofPi_toPi] using hp)
    simpa [glue, ofPi, toPi] using this
  · intro h y hy
    have := h _ (hy true) _ (hy false)
    simpa [glue, ofPi] using this

end Two

/-! ## A route-shaped criterion -/

namespace Examples.RouteIsolation

/-- Coordinates: `0` trap, `1` valve, `2` plug; `true` means the member passes gas. -/
abbrev Cfg := Fin 3 → Bool

/-- Isolation: the series route `trap–valve` is interrupted, and the plug does not pass. -/
def isolates : Set Cfg := {x | (x 0 = false ∨ x 1 = false) ∧ x 2 = false}


/-- The route grouping: `{trap, valve} | {plug}`. -/
def route : Fin 3 → Bool := fun i => decide (i = 2)

theorem splits_route : Splits RouteIsolation.route isolates := by
  intro y hy
  have h0 := hy false
  have h1 := hy true
  simp only [isolates, Set.mem_setOf_eq] at h0 h1 ⊢
  simp only [glue, RouteIsolation.route]
  exact ⟨h0.1, h1.2⟩

theorem not_splits_of_separates {κ : Type} (blk : Fin 3 → κ) (hsep : blk 0 ≠ blk 1) :
    ¬ Splits blk isolates := by
  classical
  intro h
  let a : Cfg := ![false, true, false]
  let b : Cfg := ![true, false, false]
  have ha : a ∈ isolates := by simp [isolates, a]
  have hb : b ∈ isolates := by simp [isolates, b]
  have := h (fun k => if k = blk 0 then b else a) (fun k => by split_ifs <;> assumption)
  simp only [isolates, Set.mem_setOf_eq, glue] at this
  rcases this.1 with h0 | h1
  · simp [b] at h0
  · rw [if_neg (Ne.symm hsep)] at h1
    simp [a] at h1

theorem plug_separable : ∃ r : Setoid (Fin 3), SplitsS r isolates ∧ ¬ r.r 0 2 := by
  refine ⟨Setoid.ker RouteIsolation.route, ?_, by simp [Setoid.ker, RouteIsolation.route]⟩
  refine splits_of_ker RouteIsolation.route _ ⟨![false, false, false], by simp [isolates]⟩ ?_ splits_route
  intro i j e
  exact Quotient.sound e

/-- The series route is interrupted. -/
def routeOpen : Set Cfg := {x | x 0 = false ∨ x 1 = false}

theorem route_disj : Splits (id : Fin 3 → Fin 3) routeOpenᶜ := by
  intro y hy
  have h0 := hy 0
  have h1 := hy 1
  simp only [routeOpen, Set.mem_compl_iff, Set.mem_setOf_eq, not_or] at h0 h1 ⊢
  exact ⟨h0.1, h1.2⟩

theorem isolates_tree : isolates = routeOpen ∩ {x | x 2 = false} := by
  ext x; simp [isolates, routeOpen]

end Examples.RouteIsolation

/-! ## Relative to a correlated admitted family, no canonical splitting -/

section Relative

variable {ι : Type} {X : ι → Type}


theorem relSplits_univ_iff {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) :
    RelSplits blk Set.univ C ↔ Splits blk C := by
  rw [splits_iff_conj]
  exact ⟨fun ⟨P, hl, h⟩ => ⟨P, hl, fun x => h x trivial⟩, fun ⟨P, hl, h⟩ => ⟨P, hl, fun x _ => h x⟩⟩


theorem relSplits_meet {κ₁ κ₂ : Type} (b₁ : ι → κ₁) (b₂ : ι → κ₂) {Γ C : Set (∀ i, X i)}
    (hΓ₁ : Splits b₁ Γ) (hΓ₂ : Splits b₂ Γ) (h₁ : RelSplits b₁ Γ C) (h₂ : RelSplits b₂ Γ C) :
    RelSplits (fun i => (b₁ i, b₂ i)) Γ C :=
  (relSplits_iff_of_splits _ (splits_meet b₁ b₂ hΓ₁ hΓ₂) C).2
    (splits_meet b₁ b₂ ((relSplits_iff_of_splits b₁ hΓ₁ C).1 h₁) ((relSplits_iff_of_splits b₂ hΓ₂ C).1 h₂))

end Relative

namespace Examples.CorrelatedFamily

abbrev Cfg := Fin 3 → Bool

/-- Admitted family: coordinates `0` and `1` are correlated (equal). -/
def Γ : Set Cfg := {x | x 0 = x 1}

/-- Whole criterion: coordinates `0` and `2` differ. -/
def C : Set Cfg := {x | x 0 ≠ x 2}


def g₁ : Fin 3 → Bool := fun i => decide (i = 1)   -- {0,2} | {1}
def g₂ : Fin 3 → Bool := fun i => decide (i = 0)   -- {1,2} | {0}

theorem rel_g₁ : RelSplits g₁ Γ C := by
  refine ⟨fun k x => if k then True else x 0 ≠ x 2, ?_, ?_⟩
  · intro k x y hxy
    cases k
    · have e0 := hxy 0 (by decide); have e2 := hxy 2 (by decide)
      simp [e0, e2]
    · simp
  · intro x _
    simp [C]

theorem rel_g₂ : RelSplits g₂ Γ C := by
  refine ⟨fun k x => if k then True else x 1 ≠ x 2, ?_, ?_⟩
  · intro k x y hxy
    cases k
    · have e1 := hxy 1 (by decide); have e2 := hxy 2 (by decide)
      simp [e1, e2]
    · simp
  · intro x hx
    simp only [Γ, Set.mem_setOf_eq] at hx
    simp [C, hx]

theorem not_rel_of_sep {κ : Type} (blk : Fin 3 → κ) (h02 : blk 0 ≠ blk 2) (h12 : blk 1 ≠ blk 2) :
    ¬ RelSplits blk Γ C := by
  classical
  rintro ⟨P, hl, h⟩
  let a : Cfg := ![false, false, true]
  let b : Cfg := ![true, true, false]
  let c : Cfg := ![false, false, false]
  have ha := (h a (by simp [Γ, a])).1 (by simp [C, a])
  have hb := (h b (by simp [Γ, b])).1 (by simp [C, b])
  have hc : c ∈ C := by
    refine (h c (by simp [Γ, c])).2 fun k => ?_
    by_cases hk : k = blk 2
    · refine (hl k c b fun i hi => ?_).2 (hb k)
      subst hk
      fin_cases i
      · exact absurd hi h02
      · exact absurd hi h12
      · rfl
    · refine (hl k c a fun i hi => ?_).2 (ha k)
      fin_cases i
      · rfl
      · rfl
      · exact absurd hi.symm hk
  simp [C, c] at hc

theorem Γ_not_splits {κ : Type} (blk : Fin 3 → κ) (h : blk 0 ≠ blk 1) : ¬ Splits blk Γ := by
  classical
  intro hs
  have := hs (fun k _ => decide (k = blk 0)) fun k => rfl
  simp [Γ, glue, h.symm] at this

theorem no_meet : RelSplits g₁ Γ C ∧ RelSplits g₂ Γ C ∧ ¬ RelSplits (fun i => (g₁ i, g₂ i)) Γ C :=
  ⟨rel_g₁, rel_g₂, not_rel_of_sep _ (by decide) (by decide)⟩

theorem minimal_g₁_g₂ {κ : Type} (blk : Fin 3 → κ) (h : RelSplits blk Γ C) :
    ((∀ i j, blk i = blk j → g₁ i = g₁ j) → ∀ i j, g₁ i = g₁ j → blk i = blk j) ∧
      ((∀ i j, blk i = blk j → g₂ i = g₂ j) → ∀ i j, g₂ i = g₂ j → blk i = blk j) := by
  constructor <;> intro hf
  · have h02 : blk 0 = blk 2 := by_contra fun h' => not_rel_of_sep blk h' (fun e => by simpa [g₁] using hf _ _ e) h
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [g₁]
  · have h12 : blk 1 = blk 2 := by_contra fun h' => not_rel_of_sep blk (fun e => by simpa [g₂] using hf _ _ e) h' h
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [g₂]

end Examples.CorrelatedFamily

end Cascade.Form.Splits.Closure
