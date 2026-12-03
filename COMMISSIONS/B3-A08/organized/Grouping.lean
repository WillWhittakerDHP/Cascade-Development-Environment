import Cascade.Assembly
import Mathlib.Order.Minimal
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFounded
import Mathlib.Order.Setoid.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

/-!
# How far does a whole criterion distribute?  Groupings, splittings and their meets (B3-A08, on N-r2)

Nothing here is adopted.  Books I–II are imported, not changed.

A **whole criterion** is a set `C` of joint configurations `x : ∀ i, X i` of heterogeneous coordinates.
A **grouping** of the coordinates is a map `blk : ι → κ` (its fibres are the groups).  B3-A05 proved
that one particular criterion — `(trap sealed ∨ valve closes) ∧ plug seated` — is not a conjunction of
unary predicates on the original coordinates, and noted that grouping trap and valve changes the
answer.  This file asks the general question: *relative to which groupings is a criterion a conjunction
of group-local conditions, and is there a canonical answer?*

## Results

* `conj_iff_splits`: `C` is a conjunction of conditions each reading only one group (`Conj`) iff `C` is
  closed under **gluing** — taking each group's coordinates from a possibly different member of `C`
  (`Splits`).  On the free product of coordinates this is the product decomposition of `C` along the
  grouping; for two groups it is N-r2's `Assembly.Rect` (`splits_two_iff_rect`).
* `splits_coarsen`, `splits_trivial`: coarser groupings preserve splitting; the one-group grouping always
  splits.  So "not partwise" is always relative to a grouping.
* `splits_meet` (**the meet theorem**): if `C` splits along two groupings it splits along their common
  refinement.  No nonemptiness or finiteness is needed.
* `exists_finest` (**finest conjunctive splitting**): for finitely many coordinates and nonempty `C`
  there is a unique finest grouping along which `C` splits, and every splitting grouping is coarser.
  This is the semantic (configuration-set) form of Parikh's finite splitting theorem; Schlechta calls it
  factorization, and it is the prime product decomposition of a relation over a partition of its
  attributes.  **Finiteness is essential**: the independent critic's `CriticProbe.Infinite.no_finest`
  shows a set of configurations on infinitely many coordinates with no finest splitting (Kourousias and
  Makinson's infinite theorem relies on logical closure).
* `Route.*`: the A05-shaped criterion `(¬trap ∨ ¬valve) ∧ ¬plug` (passing = `true`) splits along
  `{trap, valve} | {plug}` and along no grouping separating trap from valve: the series route is a
  block of its finest *conjunctive* splitting.  That block is not "irreducible interaction": the route is
  itself a *disjunction* of unary conditions (`Route.route_disj`, its complement splits), so the whole
  criterion is read-once — every member a leaf of an ∧/∨ tree (`Route.isolates_tree`).  A parity or
  balance coupling would be a conjunctive block that is not disjunctive either
  (`CriticProbe.Atoms.parity_compl_not_splits`).  The canonical object for "what a whole criterion
  concerns" is therefore a decomposition *tree* with ∧, ∨ and prime nodes (Ashenhurst–Curtis /
  read-once decomposition), not a single partition — a correction due to the critic (finding 3).
* **On a correlated admitted family the canonical answer is lost.**  Relative splitting
  (`RelSplits Γ`) asks for group-local conditions agreeing with `C` only on the admitted family `Γ`.
  `Correlated.no_meet`: with `Γ = {x | x₀ = x₁}` and `C = {x | x₀ ≠ x₂}`, `C` splits relative to
  `Γ` along `{0,2}|{1}` and along `{1,2}|{0}`, but not along their meet, the discrete grouping.
  Both are minimal and both *cut the correlation that defines `Γ`*.
* **Canonical among groupings that respect `Γ`.**  `relSplits_iff_of_splits`: if `Γ` splits along
  `blk`, relative splitting of `C` is splitting of `C ∩ Γ`; `relSplits_meet`: the meet theorem returns
  for groupings along which `Γ` also splits, so a finest relative splitting exists in that class.  For
  groupings that cut `Γ`'s correlation, the critic's hull test (`CriticProbe.relSplits_iff_hull`) still
  *decides* relative splitting canonically, but minimal answers may be several.  A grouping that
  separates coordinates the admitted family couples is no longer a grouping of independent
  participants; restricting to an acceptable or correlated family before asking the distribution
  question can therefore change its answer.
-/

set_option autoImplicit false

namespace B3A08.Grouping

open Cascade.Assembly

section General

variable {ι : Type} {X : ι → Type}

/-- Glue a family of configurations along a grouping: coordinate `i` is read from the member chosen
for `i`'s group. -/
def glue {κ : Type} (blk : ι → κ) (y : κ → ∀ i, X i) : ∀ i, X i := fun i => y (blk i) i

/-- `C` **splits along** `blk`: gluing members of `C` group by group stays in `C`. -/
def Splits {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) : Prop :=
  ∀ y : κ → ∀ i, X i, (∀ k, y k ∈ C) → glue blk y ∈ C

/-- Two configurations agree on group `k`. -/
def Agree {κ : Type} (blk : ι → κ) (k : κ) (x y : ∀ i, X i) : Prop := ∀ i, blk i = k → x i = y i

/-- A condition reads only group `k`. -/
def Local {κ : Type} (blk : ι → κ) (k : κ) (P : (∀ i, X i) → Prop) : Prop :=
  ∀ x y, Agree blk k x y → (P x ↔ P y)

/-- `C` is a **conjunction of group-local conditions**. -/
def Conj {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) : Prop :=
  ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x, x ∈ C ↔ ∀ k, P k x

theorem glue_agree {κ : Type} (blk : ι → κ) (y : κ → ∀ i, X i) (k : κ) :
    Agree blk k (glue blk y) (y k) := fun i hi => by simp [glue, hi]

/-- **Conjunction of group-local conditions is exactly closure under gluing.** -/
theorem conj_iff_splits {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) :
    Conj blk C ↔ Splits blk C := by
  constructor
  · rintro ⟨P, hloc, hC⟩ y hy
    refine (hC _).2 fun k => ?_
    exact ((hloc k) _ _ (glue_agree blk y k)).2 (((hC (y k)).1 (hy k)) k)
  · intro h
    refine ⟨fun k x => ∃ z ∈ C, Agree blk k x z, ?_, fun x => ⟨fun hx k => ⟨x, hx, fun _ _ => rfl⟩, ?_⟩⟩
    · intro k x y hxy
      constructor
      · rintro ⟨z, hz, hxz⟩
        exact ⟨z, hz, fun i hi => (hxy i hi).symm.trans (hxz i hi)⟩
      · rintro ⟨z, hz, hyz⟩
        exact ⟨z, hz, fun i hi => (hxy i hi).trans (hyz i hi)⟩
    · intro hx
      choose z hz hxz using hx
      have e : glue blk z = x := funext fun i => ((hxz (blk i)) i rfl).symm
      exact e ▸ h z hz

/-- The one-group grouping always splits: every criterion is "a whole-level condition". -/
theorem splits_trivial (C : Set (∀ i, X i)) : Splits (fun _ : ι => ()) C := fun y hy => hy ()

/-- **Coarsening preserves splitting.** -/
theorem splits_coarsen {κ κ' : Type} (blk : ι → κ) (f : κ → κ') {C : Set (∀ i, X i)}
    (h : Splits blk C) : Splits (f ∘ blk) C := fun y hy => h (fun k => y (f k)) (fun k => hy (f k))

/-- **The meet theorem.**  Splitting along two groupings gives splitting along their common
refinement. -/
theorem splits_meet {κ₁ κ₂ : Type} (b₁ : ι → κ₁) (b₂ : ι → κ₂) {C : Set (∀ i, X i)}
    (h₁ : Splits b₁ C) (h₂ : Splits b₂ C) : Splits (fun i => (b₁ i, b₂ i)) C := by
  intro y hy
  have hw : ∀ k₁, glue b₂ (fun k₂ => y (k₁, k₂)) ∈ C := fun k₁ => h₂ _ fun k₂ => hy (k₁, k₂)
  exact h₁ _ hw

/-- Splitting is invariant under any grouping with a finer kernel, for nonempty criteria. -/
theorem splits_of_ker {κ κ' : Type} (b : ι → κ) (b' : ι → κ') {C : Set (∀ i, X i)} (hne : C.Nonempty)
    (hker : ∀ i j, b i = b j → b' i = b' j) (h : Splits b C) : Splits b' C := by
  classical
  intro y hy
  obtain ⟨c, hc⟩ := hne
  let z : κ → ∀ i, X i := fun k => if hk : ∃ i, b i = k then y (b' hk.choose) else c
  have hz : ∀ k, z k ∈ C := by
    intro k
    by_cases hk : ∃ i, b i = k
    · simp only [z, dif_pos hk]; exact hy _
    · simp only [z, dif_neg hk]; exact hc
  have e : glue b z = glue b' y := by
    funext i
    have hk : ∃ j, b j = b i := ⟨i, rfl⟩
    simp only [glue, z, dif_pos hk]
    rw [hker _ _ hk.choose_spec]
  exact e ▸ h z hz

/-- Two configurations agree on a set of coordinates. -/
def AgreeOn (s : Set ι) (x y : ∀ i, X i) : Prop := ∀ i ∈ s, x i = y i

end General

/-! ## Finest splitting -/

section Finest

variable {ι : Type} {X : ι → Type}

/-- Splitting along a partition presented as a setoid. -/
def SplitsS (r : Setoid ι) (C : Set (∀ i, X i)) : Prop := Splits (Quotient.mk r) C

theorem splitsS_inf {r s : Setoid ι} {C : Set (∀ i, X i)} (hne : C.Nonempty)
    (hr : SplitsS r C) (hs : SplitsS s C) : SplitsS (r ⊓ s) C := by
  have hm := splits_meet (Quotient.mk r) (Quotient.mk s) hr hs
  refine splits_of_ker _ _ hne ?_ hm
  intro i j e
  simp only [Prod.mk.injEq] at e
  exact Quotient.sound ⟨Quotient.exact e.1, Quotient.exact e.2⟩

theorem splitsS_top (C : Set (∀ i, X i)) (hne : C.Nonempty) : SplitsS (⊤ : Setoid ι) C :=
  splits_of_ker (fun _ => ()) _ hne (fun i j _ => Quotient.sound trivial) (splits_trivial C)

instance [Finite ι] : Finite (Setoid ι) :=
  Finite.of_injective (fun r : Setoid ι => (r : ι → ι → Prop))
    (fun r s h => Setoid.ext fun a b => Iff.of_eq (congrFun (congrFun h a) b))

/-- **Finest splitting.**  With finitely many coordinates, a nonempty criterion has a finest grouping
along which it splits; every splitting grouping is coarser. -/
theorem exists_finest [Finite ι] (C : Set (∀ i, X i)) (hne : C.Nonempty) :
    ∃ r : Setoid ι, SplitsS r C ∧ ∀ s : Setoid ι, SplitsS s C → r ≤ s := by
  obtain ⟨r, -, hr⟩ := exists_minimal_le_of_wellFoundedLT (fun r : Setoid ι => SplitsS r C) ⊤
    (splitsS_top C hne)
  refine ⟨r, hr.prop, fun s hs => ?_⟩
  have hrs := splitsS_inf hne hr.prop hs
  have := hr.eq_of_le hrs inf_le_left
  exact this ▸ inf_le_right

/-- The finest splitting is unique. -/
theorem finest_unique [Finite ι] {C : Set (∀ i, X i)} {r r' : Setoid ι}
    (hr : SplitsS r C ∧ ∀ s : Setoid ι, SplitsS s C → r ≤ s)
    (hr' : SplitsS r' C ∧ ∀ s : Setoid ι, SplitsS s C → r' ≤ s) : r = r' :=
  le_antisymm (hr.2 _ hr'.1) (hr'.2 _ hr.1)

end Finest

/-! ## Two groups: N-r2's rectangles -/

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

/-- **For two groups, splitting is N-r2's rectangularity** (`Assembly.Rect`, equivalently
`Assembly.rect_iff_product`). -/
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

/-! ## A route-shaped criterion (the A05 shape, made general) -/

namespace Route

/-- Coordinates: `0` trap, `1` valve, `2` plug; `true` means the member passes gas. -/
abbrev Cfg := Fin 3 → Bool

/-- Isolation: the series route `trap–valve` is interrupted, and the plug does not pass. -/
def isolates : Set Cfg := {x | (x 0 = false ∨ x 1 = false) ∧ x 2 = false}

/-- The route grouping: `{trap, valve} | {plug}`. -/
def route : Fin 3 → Bool := fun i => decide (i = 2)

theorem splits_route : Splits route isolates := by
  intro y hy
  have h0 := hy false
  have h1 := hy true
  simp only [isolates, Set.mem_setOf_eq] at h0 h1 ⊢
  simp only [glue, route]
  exact ⟨h0.1, h1.2⟩

/-- **No grouping separating trap from valve splits isolation.** -/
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

/-- **The series route is an atom of the finest splitting**: the finest splitting grouping of
isolation identifies trap and valve. -/
theorem finest_joins_route (r : Setoid (Fin 3)) (hr : SplitsS r isolates) : r.r 0 1 := by
  by_contra hn
  exact not_splits_of_separates (Quotient.mk r) (fun e => hn (Quotient.exact e)) hr

/-- The plug is separable: isolation splits along `{trap, valve} | {plug}`. -/
theorem plug_separable : ∃ r : Setoid (Fin 3), SplitsS r isolates ∧ ¬ r.r 0 2 := by
  refine ⟨Setoid.ker route, ?_, by simp [Setoid.ker, route]⟩
  refine splits_of_ker route _ ⟨![false, false, false], by simp [isolates]⟩ ?_ splits_route
  intro i j e
  exact Quotient.sound e

/-- The series route is interrupted. -/
def routeOpen : Set Cfg := {x | x 0 = false ∨ x 1 = false}

/-- **The route is a disjunction of unary conditions**: its complement splits along singletons. -/
theorem route_disj : Splits (id : Fin 3 → Fin 3) routeOpenᶜ := by
  intro y hy
  have h0 := hy 0
  have h1 := hy 1
  simp only [routeOpen, Set.mem_compl_iff, Set.mem_setOf_eq, not_or] at h0 h1 ⊢
  exact ⟨h0.1, h1.2⟩

/-- **Isolation is read-once**: a conjunction of the route block and the plug, the route block a
disjunction of single members. -/
theorem isolates_tree : isolates = routeOpen ∩ {x | x 2 = false} := by
  ext x; simp [isolates, routeOpen]

end Route

/-! ## Relative to a correlated admitted family, no canonical splitting -/

section Relative

variable {ι : Type} {X : ι → Type}

/-- `C` agrees **on the admitted family** `Γ` with a conjunction of group-local conditions. -/
def RelSplits {κ : Type} (blk : ι → κ) (Γ C : Set (∀ i, X i)) : Prop :=
  ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ k, P k x

/-- On the free family, relative splitting is splitting. -/
theorem relSplits_univ_iff {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) :
    RelSplits blk Set.univ C ↔ Splits blk C := by
  rw [← conj_iff_splits]
  exact ⟨fun ⟨P, hl, h⟩ => ⟨P, hl, fun x => h x trivial⟩, fun ⟨P, hl, h⟩ => ⟨P, hl, fun x _ => h x⟩⟩

/-- **When the admitted family itself splits along the grouping, relative splitting is splitting of
the admitted part of the criterion.** -/
theorem relSplits_iff_of_splits {κ : Type} (blk : ι → κ) {Γ : Set (∀ i, X i)} (hΓ : Splits blk Γ)
    (C : Set (∀ i, X i)) : RelSplits blk Γ C ↔ Splits blk (C ∩ Γ) := by
  constructor
  · rintro ⟨P, hl, h⟩ y hy
    have hg : glue blk y ∈ Γ := hΓ y fun k => (hy k).2
    refine ⟨(h _ hg).2 fun k => ?_, hg⟩
    exact ((hl k) _ _ (glue_agree blk y k)).2 ((h (y k) (hy k).2).1 (hy k).1 k)
  · intro hs
    obtain ⟨P, hl, h⟩ := (conj_iff_splits blk _).2 hs
    exact ⟨P, hl, fun x hx => ⟨fun hc => (h x).1 ⟨hc, hx⟩, fun hp => ((h x).2 hp).1⟩⟩

/-- **The meet theorem relative to a family that splits along both groupings.** -/
theorem relSplits_meet {κ₁ κ₂ : Type} (b₁ : ι → κ₁) (b₂ : ι → κ₂) {Γ C : Set (∀ i, X i)}
    (hΓ₁ : Splits b₁ Γ) (hΓ₂ : Splits b₂ Γ) (h₁ : RelSplits b₁ Γ C) (h₂ : RelSplits b₂ Γ C) :
    RelSplits (fun i => (b₁ i, b₂ i)) Γ C :=
  (relSplits_iff_of_splits _ (splits_meet b₁ b₂ hΓ₁ hΓ₂) C).2
    (splits_meet b₁ b₂ ((relSplits_iff_of_splits b₁ hΓ₁ C).1 h₁) ((relSplits_iff_of_splits b₂ hΓ₂ C).1 h₂))

end Relative

namespace Correlated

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

/-- **A grouping separating coordinate `2` from both `0` and `1` cannot split `C` relative to `Γ`.** -/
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

/-- **The common refinement fails**: relative to `Γ`, `C` is not a conjunction of unary conditions. -/
theorem not_rel_discrete : ¬ RelSplits (id : Fin 3 → Fin 3) Γ C :=
  not_rel_of_sep id (by decide) (by decide)

/-- **Two incomparable minimal answers**: relative splitting along both groupings, not along their
meet. -/
theorem no_meet : RelSplits g₁ Γ C ∧ RelSplits g₂ Γ C ∧ ¬ RelSplits (fun i => (g₁ i, g₂ i)) Γ C :=
  ⟨rel_g₁, rel_g₂, not_rel_of_sep _ (by decide) (by decide)⟩

end Correlated

end B3A08.Grouping
