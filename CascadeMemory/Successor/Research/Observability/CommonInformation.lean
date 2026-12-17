import Mathlib
import COMMISSIONS.«B3-A09».inquiry.InformationStates
import Research.RelativeSplitThreeCoords

/-!
# Realized incidence components classify the information readable from both sides of an interface

Card qey48awx (B3-A06).  Cases `c` have an inside value `inside c : A` and an outside value
`outside c : B`.  The bipartite incidence graph on `A ⊕ B` has an edge `inl (inside c) — inr (outside c)`
for every case.  `K c` is the connected component of the edge of `c`.

* `common_factors`: a label jointly readable as `f (inside c) = g (outside c)` is constant along every
  zigzag, i.e. factors through the component quotient (`f = φ ∘ mk ∘ inl`, `g = φ ∘ mk ∘ inr`).
* `comp_readable`: conversely every function of `K` is readable from each side.
* `retains_all_iff`: an interface value `I` retains every common label iff `I` determines `K`;
  `retains_all_iff'`: equivalently `I` and `K` determine one another on cases.
* `ThreeCorner`: on the relation `{(0,0),(0,1),(1,0)}` all cases have one component though the pair
  `(1,1)` is not realized.

"Determines" is stated pointwise (`I c = I c' → λ c = λ c'`), which is factorization through `I` on
realized values without requiring an inhabited label type.
-/

set_option autoImplicit false

namespace RR18.CommonInformation

variable {Case A B : Type} (inside : Case → A) (outside : Case → B)

/-- The realized incidence relation on `A ⊕ B`. -/
inductive Edge : A ⊕ B → A ⊕ B → Prop
  | mk (c : Case) : Edge (Sum.inl (inside c)) (Sum.inr (outside c))

/-- Components of the realized incidence graph (the quotient by the generated equivalence). -/
def Comp : Type := Quot (Edge inside outside)

/-- The component of a case's edge. -/
def K (c : Case) : Comp inside outside := Quot.mk _ (Sum.inl (inside c))

theorem K_eq_outside (c : Case) :
    K inside outside c = (Quot.mk _ (Sum.inr (outside c)) : Comp inside outside) :=
  Quot.sound (Edge.mk c)

/-- `D` determines `λ` on cases. -/
def Determines {J L : Type} (D : Case → J) (l : Case → L) : Prop :=
  ∀ c c', D c = D c' → l c = l c'

/-- **Common labels factor through components.**  If `f (inside c) = g (outside c)` on every case, there is
a function on components restricting to `f` on inside vertices and to `g` on outside vertices. -/
theorem common_factors {L : Type} (f : A → L) (g : B → L)
    (h : ∀ c, f (inside c) = g (outside c)) :
    ∃ φ : Comp inside outside → L,
      (∀ a, φ (Quot.mk _ (Sum.inl a)) = f a) ∧ (∀ b, φ (Quot.mk _ (Sum.inr b)) = g b) := by
  refine ⟨Quot.lift (Sum.elim f g) ?_, fun a => rfl, fun b => rfl⟩
  rintro _ _ ⟨c⟩
  exact h c

/-- A common label is determined by the component of the case. -/
theorem common_determined {L : Type} (f : A → L) (g : B → L)
    (h : ∀ c, f (inside c) = g (outside c)) :
    Determines (K inside outside) (fun c => f (inside c)) := by
  obtain ⟨φ, hf, -⟩ := common_factors inside outside f g h
  intro c c' e
  simp only
  rw [← hf, ← hf]
  exact congrArg φ e

/-- **Every function of the component is readable from each side.** -/
theorem comp_readable {L : Type} (φ : Comp inside outside → L) :
    ∃ f : A → L, ∃ g : B → L, ∀ c, φ (K inside outside c) = f (inside c) ∧
      φ (K inside outside c) = g (outside c) :=
  ⟨fun a => φ (Quot.mk _ (Sum.inl a)), fun b => φ (Quot.mk _ (Sum.inr b)),
    fun c => ⟨rfl, by rw [K_eq_outside]⟩⟩

/-- A label on cases readable from both sides. -/
def CommonLabel {L : Type} (l : Case → L) : Prop :=
  ∃ f : A → L, ∃ g : B → L, ∀ c, l c = f (inside c) ∧ l c = g (outside c)

theorem commonLabel_K : CommonLabel inside outside (K inside outside) := by
  obtain ⟨f, g, h⟩ := comp_readable inside outside id
  exact ⟨f, g, h⟩

/-- A compatible interface value (itself a common label) is determined by the component. -/
theorem interface_determined_by_K {J : Type} (I : Case → J) (hI : CommonLabel inside outside I) :
    Determines (K inside outside) I := by
  obtain ⟨f, g, h⟩ := hI
  intro c c' e
  have := common_determined inside outside f g (fun c => (h c).1.symm.trans (h c).2) c c' e
  rw [(h c).1, (h c').1]; exact this

/-- **Retention criterion.**  An interface value `I` retains every common label (each is determined
by `I`) iff `I` determines the component `K`. -/
theorem retains_all_iff {J : Type} (I : Case → J) :
    (∀ (L : Type) (l : Case → L), CommonLabel inside outside l → Determines I l) ↔
      Determines I (K inside outside) := by
  constructor
  · intro h
    exact h _ _ (commonLabel_K inside outside)
  · rintro hK L l ⟨f, g, hl⟩ c c' e
    have := common_determined inside outside f g (fun c => (hl c).1.symm.trans (hl c).2) c c'
      (hK c c' e)
    rw [(hl c).1, (hl c').1]; exact this

/-- **Equivalent form.**  For a compatible interface value, retaining every common label is the same
as `I` and `K` determining one another on cases. -/
theorem retains_all_iff' {J : Type} (I : Case → J) (hI : CommonLabel inside outside I) :
    (∀ (L : Type) (l : Case → L), CommonLabel inside outside l → Determines I l) ↔
      ∀ c c', I c = I c' ↔ K inside outside c = K inside outside c' := by
  rw [retains_all_iff]
  constructor
  · exact fun h c c' => ⟨h c c', interface_determined_by_K inside outside I hI c c'⟩
  · exact fun h c c' => (h c c').1

/-! ## The three-corner relation -/

namespace ThreeCorner


/-- **One component**: all three cases have the same component. -/
theorem one_component (c c' : Fin 3) : K B3A09.InformationStates.rα RelativeSplit.Ternary.P3 c = K B3A09.InformationStates.rα RelativeSplit.Ternary.P3 c' := by
  have h01 : K B3A09.InformationStates.rα RelativeSplit.Ternary.P3 0 = K B3A09.InformationStates.rα RelativeSplit.Ternary.P3 1 := rfl
  have h02 : K B3A09.InformationStates.rα RelativeSplit.Ternary.P3 0 = K B3A09.InformationStates.rα RelativeSplit.Ternary.P3 2 := by
    -- inl false — inr false — inl true
    rw [K_eq_outside B3A09.InformationStates.rα RelativeSplit.Ternary.P3 0]
    show (Quot.mk _ (Sum.inr (RelativeSplit.Ternary.P3 0)) : Comp B3A09.InformationStates.rα RelativeSplit.Ternary.P3) = Quot.mk _ (Sum.inl (B3A09.InformationStates.rα 2))
    have : (Quot.mk _ (Sum.inl (B3A09.InformationStates.rα 2)) : Comp B3A09.InformationStates.rα RelativeSplit.Ternary.P3) = Quot.mk _ (Sum.inr (RelativeSplit.Ternary.P3 2)) :=
      Quot.sound (Edge.mk 2)
    rw [this]; rfl
  fin_cases c <;> fin_cases c' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first | rfl | exact h01 | exact h01.symm | exact h02 | exact h02.symm |
      exact h01.symm.trans h02 | exact h02.symm.trans h01

/-- The incidence misses the pair `(1,1)`: the component is not complete bipartite. -/
theorem missing_corner : ¬ ∃ c, B3A09.InformationStates.rα c = true ∧ RelativeSplit.Ternary.P3 c = true := by
  rintro ⟨c, h1, h2⟩
  fin_cases c <;> simp [B3A09.InformationStates.rα, RelativeSplit.Ternary.P3] at h1 h2

/-- Consequently every common label is constant on the three cases. -/
theorem common_constant {L : Type} (l : Fin 3 → L) (hl : CommonLabel B3A09.InformationStates.rα RelativeSplit.Ternary.P3 l) (c c' : Fin 3) :
    l c = l c' := by
  obtain ⟨f, g, h⟩ := hl
  have := common_determined B3A09.InformationStates.rα RelativeSplit.Ternary.P3 f g (fun c => (h c).1.symm.trans (h c).2) c c'
    (one_component c c')
  rw [(h c).1, (h c').1]; exact this

end ThreeCorner

end RR18.CommonInformation
