import Cascade.Excursion

/-!
# Cascade.Excursion.Seal — sealing a split by enlarging its interface; extremal summaries

## Sealing by enlargement

The excursion theorem (`Cascade.Excursion.steps_iff_summary`) needs a **sealed** split: no step
joins the inside to the outside.  Any split can be sealed without changing its inner vertices
(inside or interface): move to the interface every inside vertex that has a step to or from an
outside vertex (`Touches`).  The **enlarged split** (`sealIn`, `sealFace`) is sealed
(`sealed_enlarge`), has the same inner vertices (`inner_enlarge`), and is the least such
enlargement: a sealed split with the same inner vertices whose interface contains the original
interface has every vertex of the enlarged interface on its interface (`enlarge_least`).  So for **every** split, a route between inner vertices is read off
the in-steps and the excursions of the enlarged split (`route_iff_summary_enlarge`).  On the
unsealed countermodel `Unsealed`, the walk the original split cannot see is one excursion of the
enlarged split (`Unsealed.enlarged_excursion`).

## Extremal members of a family of summaries

Route questions through summaries are monotone in the excursion relation
(`RouteW.mono_summary`) and are carried along maps of weighted walks (`WSteps.map`).  For a
**family** of excursion relations (with one inside step relation):

* if the family has a **greatest member**, the question "is a route possible?" is answered by that
  member alone, and the union of the family's excursions is then exact (`possible_iff_top`,
  `union_exact_of_top`);
* if the family has a **least member**, "is the absence of a route possible?" is answered by that
  member alone (`absent_iff_bot`).

Without such a member neither combination is exact: the union of two excursion relations can
allow a route that no member allows (`Correlated.union_not_exact`), and that family has no
greatest member (`Correlated.no_top`); dually, the intersection of two excursion relations can
refuse a route that every member allows (`Disjunctive.inter_not_exact`), and that family has no
least member (`Disjunctive.no_bot`).  The extremal members are what keep correlation: one member
supplies all the excursions used.
-/

namespace Cascade.Excursion

variable {V : Type}

/-! ## Maps of walks -/

/-- Walks are carried along a map of their steps. -/
theorem Steps.map {E E' : V → V → Prop} (φ : V → V) (h : ∀ x y, E x y → E' (φ x) (φ y))
    {k : Nat} {a b : V} (w : Steps E k a b) : Steps E' k (φ a) (φ b) := by
  induction w with
  | nil a => exact .nil _
  | cons he _ ih => exact .cons (h _ _ he) ih

/-- Weighted walks are carried along a map of their weighted steps. -/
theorem WSteps.map {F F' : Nat → V → V → Prop} (φ : V → V)
    (h : ∀ j x y, F j x y → F' j (φ x) (φ y)) {k : Nat} {a b : V} (w : WSteps F k a b) :
    WSteps F' k (φ a) (φ b) := by
  induction w with
  | nil a => exact .nil _
  | cons hf _ ih => exact .cons (h _ _ _ hf) ih

/-- Route questions through summaries are carried along maps of their steps and endpoints. -/
theorem RouteW.map {F F' : Nat → V → V → Prop} {S T S' T' : V → Prop} {ℓ : Nat} (φ : V → V)
    (h : ∀ j x y, F j x y → F' j (φ x) (φ y)) (hS : ∀ a, S a → S' (φ a)) (hT : ∀ c, T c → T' (φ c)) :
    RouteW F S T ℓ → RouteW F' S' T' ℓ := by
  rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
  exact ⟨φ a, φ c, k, hS a ha, hT c hc, h1, h2, w.map φ h⟩

/-- Route questions through summaries are monotone in the inside steps and the excursions. -/
theorem RouteW.mono_summary {Ein Ein' : V → V → Prop} {σ σ' : Nat → V → V → Prop}
    {S T : V → Prop} {ℓ : Nat} (hin : ∀ x y, Ein x y → Ein' x y) (hσ : ∀ j x y, σ j x y → σ' j x y) :
    RouteW (Summary Ein σ) S T ℓ → RouteW (Summary Ein' σ') S T ℓ :=
  RouteW.map id (fun j x y h => by
    rcases h with ⟨rfl, h⟩ | h
    · exact Or.inl ⟨rfl, hin x y h⟩
    · exact Or.inr (hσ j x y h)) (fun _ h => h) (fun _ h => h)

/-! ## Sealing by enlargement -/

section Enlarge
variable (E : V → V → Prop) (In Face : V → Prop)

/-- An inside vertex **touches the outside**: it has a step to or from a vertex that is neither
inside nor on the interface. -/
def Touches (x : V) : Prop := ∃ y, (E x y ∨ E y x) ∧ ¬ In y ∧ ¬ Face y

/-- The inside of the enlarged split: inside vertices touching no outside vertex. -/
def sealIn (x : V) : Prop := In x ∧ ¬ Touches E In Face x

/-- The interface of the enlarged split: the interface and the inside vertices touching the
outside. -/
def sealFace (x : V) : Prop := Face x ∨ (In x ∧ Touches E In Face x)

/-- **The enlarged split is sealed.** -/
theorem sealed_enlarge : Sealed E (sealIn E In Face) (sealFace E In Face) := by
  constructor
  · rintro x y he ⟨hx, hnt⟩
    by_cases hy : In y
    · by_cases ht : Touches E In Face y
      · exact Or.inr (Or.inr ⟨hy, ht⟩)
      · exact Or.inl ⟨hy, ht⟩
    · by_cases hf : Face y
      · exact Or.inr (Or.inl hf)
      · exact absurd ⟨y, Or.inl he, hy, hf⟩ hnt
  · rintro x y he ⟨hy, hnt⟩
    by_cases hx : In x
    · by_cases ht : Touches E In Face x
      · exact Or.inr (Or.inr ⟨hx, ht⟩)
      · exact Or.inl ⟨hx, ht⟩
    · by_cases hf : Face x
      · exact Or.inr (Or.inl hf)
      · exact absurd ⟨x, Or.inr he, hx, hf⟩ hnt

/-- **The enlarged split has the same inner vertices.** -/
theorem inner_enlarge (x : V) :
    (sealIn E In Face x ∨ sealFace E In Face x) ↔ (In x ∨ Face x) := by
  unfold sealIn sealFace
  constructor
  · rintro (⟨h, -⟩ | h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · by_cases ht : Touches E In Face x
      · exact Or.inr (Or.inr ⟨h, ht⟩)
      · exact Or.inl ⟨h, ht⟩
    · exact Or.inr (Or.inl h)

/-- **The enlargement is the least sealing enlargement.**  A sealed split with the same inner
vertices whose interface contains the original interface has every vertex of the enlarged
interface on its interface. -/
theorem enlarge_least {In' Face' : V → Prop} (hs : Sealed E In' Face')
    (hinner : ∀ x, (In' x ∨ Face' x) ↔ (In x ∨ Face x))
    (hface : ∀ x, Face x → Face' x) (x : V) (hx : sealFace E In Face x) : Face' x := by
  rcases hx with hf | ⟨hx, y, hxy, hy, hfy⟩
  · exact hface x hf
  · have hy' : ¬ (In' y ∨ Face' y) := fun h => by
      rcases (hinner y).1 h with h | h
      · exact hy h
      · exact hfy h
    rcases (hinner x).2 (Or.inl hx) with h | h
    · rcases hxy with he | he
      · exact absurd (hs.fwd x y he h) hy'
      · exact absurd (hs.bwd y x he h) hy'
    · exact h

/-- **Every split, enlarged, reads its inner routes off in-steps and excursions**: no sealing is
assumed of the original split. -/
theorem route_iff_summary_enlarge {S T : V → Prop} (hS : ∀ a, S a → In a ∨ Face a)
    (hT : ∀ c, T c → In c ∨ Face c) (ℓ : Nat) :
    Route E S T ℓ ↔
      RouteW (Summary (InStep E (sealIn E In Face)) (Exc E (sealIn E In Face) (sealFace E In Face)))
        S T ℓ :=
  route_iff_summary (sealed_enlarge E In Face) (fun a h => (inner_enlarge E In Face a).2 (hS a h))
    (fun c h => (inner_enlarge E In Face c).2 (hT c h)) ℓ

end Enlarge

/-! ## Extremal members of a family of excursion relations -/

section Extremal
variable {Ein : V → V → Prop} {Fm : Set (Nat → V → V → Prop)} {S T : V → Prop} {ℓ : Nat}

/-- **A greatest member answers possibility.**  If `σ⊤` belongs to the family and contains every
member, a route through some member's excursions exists iff one exists through `σ⊤`'s. -/
theorem possible_iff_top {σt : Nat → V → V → Prop} (ht : σt ∈ Fm)
    (hmax : ∀ σ ∈ Fm, ∀ j x y, σ j x y → σt j x y) :
    (∃ σ ∈ Fm, RouteW (Summary Ein σ) S T ℓ) ↔ RouteW (Summary Ein σt) S T ℓ :=
  ⟨fun ⟨σ, hσ, h⟩ => RouteW.mono_summary (fun _ _ h => h) (hmax σ hσ) h, fun h => ⟨σt, ht, h⟩⟩

/-- **With a greatest member, the union of the family's excursions is exact.** -/
theorem union_exact_of_top {σt : Nat → V → V → Prop} (ht : σt ∈ Fm)
    (hmax : ∀ σ ∈ Fm, ∀ j x y, σ j x y → σt j x y) :
    RouteW (Summary Ein (fun j x y => ∃ σ ∈ Fm, σ j x y)) S T ℓ ↔
      ∃ σ ∈ Fm, RouteW (Summary Ein σ) S T ℓ := by
  rw [possible_iff_top ht hmax]
  constructor
  · exact RouteW.mono_summary (fun _ _ h => h) (fun j x y ⟨σ, hσ, h⟩ => hmax σ hσ j x y h)
  · exact RouteW.mono_summary (fun _ _ h => h) (fun j x y h => ⟨σt, ht, h⟩)

/-- **A least member answers the possibility of absence.** -/
theorem absent_iff_bot {σb : Nat → V → V → Prop} (hb : σb ∈ Fm)
    (hmin : ∀ σ ∈ Fm, ∀ j x y, σb j x y → σ j x y) :
    (∃ σ ∈ Fm, ¬ RouteW (Summary Ein σ) S T ℓ) ↔ ¬ RouteW (Summary Ein σb) S T ℓ :=
  ⟨fun ⟨σ, hσ, h⟩ hb' => h (RouteW.mono_summary (fun _ _ h => h) (hmin σ hσ) hb'),
   fun h => ⟨σb, hb, h⟩⟩

end Extremal

/-! ## The correlated family has no greatest member -/

namespace Correlated

/-- **The family `{σ₁, σ₂}` of `union_not_exact` has no greatest member**: no member contains
both excursions. -/
theorem no_top : ¬ ∃ σ, (σ = σ₁ ∨ σ = σ₂) ∧ (∀ j x y, σ₁ j x y → σ j x y) ∧
    (∀ j x y, σ₂ j x y → σ j x y) := by
  rintro ⟨σ, rfl | rfl, h1, h2⟩
  · have := h2 1 3 4 ⟨rfl, rfl, rfl⟩; simp [σ₁] at this
  · have := h1 1 1 2 ⟨rfl, rfl, rfl⟩; simp [σ₂] at this

end Correlated

/-! ## The intersection of possible excursions is not exact either -/

namespace Disjunctive

/-- Inside `0`, `5`; interface `1`, `2`, `3`: `0 → 1`, `2 → 5`, `3 → 5`. -/
def Ein : Fin 6 → Fin 6 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 2 ∧ y = 5) ∨ (x = 3 ∧ y = 5)

/-- Outside part one: the excursion `1 ⇝ 2`. -/
def τ₁ : Nat → Fin 6 → Fin 6 → Prop := fun j x y => j = 1 ∧ x = 1 ∧ y = 2
/-- Outside part two: the excursion `1 ⇝ 3`. -/
def τ₂ : Nat → Fin 6 → Fin 6 → Prop := fun j x y => j = 1 ∧ x = 1 ∧ y = 3
/-- The excursions common to both. -/
def τi : Nat → Fin 6 → Fin 6 → Prop := fun j x y => τ₁ j x y ∧ τ₂ j x y

theorem route₁ : RouteW (Summary Ein τ₁) (· = 0) (· = 5) 3 :=
  ⟨0, 5, 3, rfl, rfl, by omega, Nat.le_refl _,
    .cons (j := 1) (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (.cons (j := 1) (Or.inr ⟨rfl, rfl, rfl⟩)
      (.cons (j := 1) (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) (.nil 5)))⟩

theorem route₂ : RouteW (Summary Ein τ₂) (· = 0) (· = 5) 3 :=
  ⟨0, 5, 3, rfl, rfl, by omega, Nat.le_refl _,
    .cons (j := 1) (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) (.cons (j := 1) (Or.inr ⟨rfl, rfl, rfl⟩)
      (.cons (j := 1) (Or.inl ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩) (.nil 5)))⟩

theorem no_route_inter : ¬ RouteW (Summary Ein τi) (· = 0) (· = 5) 10 := by
  rintro ⟨a, c, k, rfl, rfl, -, -, w⟩
  have := Correlated.closed (F := Summary Ein τi) (fun x => x = 0 ∨ x = 1)
    (by intro j x y h hx; simp only [Summary, Ein, τi, τ₁, τ₂] at h; omega) w (Or.inl rfl)
  omega

/-- **The intersection of possible excursions is not an exact summary of a family**: each outside
part answers "does `0` reach `5`?" positively, while their common excursions answer negatively. -/
theorem inter_not_exact :
    RouteW (Summary Ein τ₁) (· = 0) (· = 5) 3 ∧ RouteW (Summary Ein τ₂) (· = 0) (· = 5) 3 ∧
      ¬ RouteW (Summary Ein τi) (· = 0) (· = 5) 3 :=
  ⟨route₁, route₂, fun h => no_route_inter (by
    obtain ⟨a, c, k, ha, hc, h1, h2, w⟩ := h; exact ⟨a, c, k, ha, hc, h1, by omega, w⟩)⟩

/-- The family `{τ₁, τ₂}` has no least member. -/
theorem no_bot : ¬ ∃ τ, (τ = τ₁ ∨ τ = τ₂) ∧ (∀ j x y, τ j x y → τ₁ j x y) ∧
    (∀ j x y, τ j x y → τ₂ j x y) := by
  rintro ⟨τ, rfl | rfl, h1, h2⟩
  · have := h2 1 1 2 ⟨rfl, rfl, rfl⟩; simp [τ₂] at this
  · have := h1 1 1 3 ⟨rfl, rfl, rfl⟩; simp [τ₁] at this

end Disjunctive

/-! ## The unsealed countermodel, enlarged -/

namespace Unsealed

/-- In the enlarged split, the inside vertex `0` touches the outside vertex `1` and moves to the
interface. -/
theorem zero_enlarged : sealFace E In Face 0 :=
  Or.inr ⟨rfl, 1, Or.inl (Or.inl ⟨rfl, rfl⟩), by simp [In], by simp [Face]⟩

/-- **The walk the unsealed split cannot see is one excursion of the enlarged split**: `0 ⇝ 2` of
length `2`. -/
theorem enlarged_excursion : Exc E (sealIn E In Face) (sealFace E In Face) 2 0 2 := by
  refine ⟨zero_enlarged, Or.inl rfl, by omega, ?_⟩
  refine .cons (m := 1) ⟨Or.inl ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
    (.cons ⟨Or.inr ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩ (.nil 2))
  · exact h.2 ⟨1, Or.inl (Or.inl ⟨rfl, rfl⟩), by simp [In], by simp [Face]⟩
  · exact absurd h.1 (by simp [In])
  · exact absurd h.1 (by simp [In])
  · exact absurd h.1 (by simp [In])

/-- …so the route `0 → 2` is read off the enlarged split's summary. -/
theorem enlarged_route : RouteW (Summary (InStep E (sealIn E In Face))
    (Exc E (sealIn E In Face) (sealFace E In Face))) (· = 0) (· = 2) 2 :=
  ⟨0, 2, 2, rfl, rfl, by omega, Nat.le_refl _, by
    have := WSteps.cons (F := Summary (InStep E (sealIn E In Face))
      (Exc E (sealIn E In Face) (sealFace E In Face))) (Or.inr enlarged_excursion) (.nil 2)
    simpa using this⟩

end Unsealed

end Cascade.Excursion
