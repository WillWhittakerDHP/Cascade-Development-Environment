import Research.A004.ElementField
import Research.A004.SeparableLaws
import Organization.PerspectiveCells

/-!
# Critic checks for A004 (critic-1)

1. `field_local_needs_new_nonempty`: locality (A5) fails when the changed set `A' y` is empty:
   changing one bearer's admissible set to `∅` changes the field at every other bearer.
2. `exLaw_not_separable_general`: the existential law is not separable on any bearer type with two
   distinct bearers (any `P`, `C`); and `exLaw_separable_unique`: with one bearer it is separable.
3. `combination_iff_reach`: `Organization.PerspectiveCells.CombinationFact` is exactly the
   per-bearer statement "the joint record value is realized only on the joint reach set".
4. `rect_B_indispensable`: in a general rectangular element family, deleting perspective B
   entirely (its admissible sets and its record) and adding any fact about A's assignment that the
   full family entails leaves the answer open whenever `Lic ∩ F₁` has two points, one of them in
   `F₂`.  (The general form of the reading "two non-singleton reach sets".)
-/

namespace Organization.ElementField.Critic
open Cascade.Answer Organization.ElementField

/-! ## 1. Locality needs the new admissible set to be nonempty -/

theorem field_local_needs_new_nonempty :
    let A : Bool → Set Bool := fun _ => Set.univ
    let A' : Bool → Set Bool := fun x => if x then ∅ else Set.univ
    (∀ x, x ≠ true → A x = A' x) ∧
    false ∈ Field (elementFamily A (fun _ => True) (· = true)) Prod.fst ∧
    false ∉ Field (elementFamily A' (fun _ => True) (· = true)) Prod.fst := by
  intro A A'
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · cases x
    · simp [A, A']
    · exact absurd rfl hx
  · exact ⟨(false, fun _ => true), ⟨trivial, rfl, fun _ => Set.mem_univ _⟩, rfl⟩
  · rw [elementFamily_empty_of_empty A' _ _ (y := true) (by simp [A'])]
    rintro ⟨_, h, -⟩; exact h

/-! ## 2. The existential law: two bearers are needed and suffice -/

open Organization.Laws Organization.SeparableLaws Organization.Perspectives in
theorem exLaw_not_separable_general {β P C : Type} {b₁ b₂ : β} (hne : b₁ ≠ b₂) (p : P) (x : C) :
    ¬ Separable (ExLaw (β := β) p x) := by
  classical
  intro hS
  let c₁ : Classif β P C := fun q b y => q = p ∧ b = b₁ ∧ y = x
  let c₂ : Classif β P C := fun q b y => q = p ∧ b = b₂ ∧ y = x
  let none' : Classif β P C := fun _ _ _ => False
  have h := (separable_iff_mixing _).1 hS none' fun b => by
    by_cases hb : b = b₁
    · subst hb
      refine ⟨c₂, ⟨b₂, rfl, rfl, rfl⟩, ?_⟩
      funext q; ext y; simp [sigC, sig, c₂, none', hne]
    · refine ⟨c₁, ⟨b₁, rfl, rfl, rfl⟩, ?_⟩
      funext q; ext y; simp [sigC, sig, c₁, none', hb]
  obtain ⟨b, hb⟩ := h
  exact hb

open Organization.Laws Organization.SeparableLaws in
theorem exLaw_separable_unique {P C : Type} (p : P) (x : C) :
    Separable (ExLaw (β := Unit) p x) :=
  ⟨fun _ => {s | x ∈ s p}, fun c => ⟨fun ⟨b, hb⟩ b' => by cases b; cases b'; exact hb,
    fun h => ⟨(), h ()⟩⟩⟩

/-! ## 3. The combination fact is the joint reach set, as a per-bearer law -/

section Comb
open Organization.Indispensable Organization.PerspectiveCells

theorem joint_reach :
    reachSet (fun x => ElementField.Indispensable.A₁ x ×ˢ ElementField.Indispensable.A₂ x)
      (fun a => ElementField.Indispensable.R₁ a.1 ∧ ElementField.Indispensable.R₂ a.2) = {1, 3} := by
  ext x
  simp only [reachSet, ElementField.Indispensable.A₁, ElementField.Indispensable.A₂,
    ElementField.Indispensable.R₁, ElementField.Indispensable.R₂, Set.mem_prod,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨h2, hn⟩, h0⟩, ha, hb⟩
    simp only at ha hb h2 hn h0; subst ha; subst hb
    have hN : Named x := by_contra fun h => absurd (hn h) (by decide)
    rcases hN with h | h | h | h
    · exact absurd (h0 h) (by decide)
    · exact Or.inl h
    · exact absurd (h2 h) (by decide)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨(true, true), ⟨⟨by decide, fun h => absurd (Or.inr (Or.inl rfl)) h⟩, by decide⟩, rfl, rfl⟩
    · exact ⟨(true, true), ⟨⟨by decide, fun h => absurd (Or.inr (Or.inr (Or.inr rfl))) h⟩, by decide⟩,
        rfl, rfl⟩

/-- `CombinationFact` says: wherever the joint record value `(true, true)` is realized, the bearer
is in the joint reach set. -/
theorem combination_iff_reach (s : Sit) :
    CombinationFact s ↔ ∀ n, (s.inS n = true ∧ s.body n = true) →
      n ∈ reachSet (fun x => ElementField.Indispensable.A₁ x ×ˢ ElementField.Indispensable.A₂ x)
        (fun a => ElementField.Indispensable.R₁ a.1 ∧ ElementField.Indispensable.R₂ a.2) := by
  rw [joint_reach]
  constructor
  · rintro h n ⟨ha, hb⟩
    exact h n ((constA_iff s n).2 ha) ((constB_iff s n).2 hb)
  · intro h n ha hb
    exact h n ⟨(constA_iff s n).1 ha, (constB_iff s n).1 hb⟩

end Comb

/-- General form: the weakest per-bearer constraint with a given reach set. Any admissible family
with the same reach set lies inside it. -/
theorem reach_law_weakest {X V : Type} (A A' : X → Set V) (R : V → Prop)
    (h : reachSet A' R ⊆ reachSet A R) (x : X) :
    A' x ⊆ {a | R a → x ∈ reachSet A R} :=
  fun a ha hr => h ⟨a, ha, hr⟩

/-! ## 4. "Two perspectives needed" in a general rectangular element family -/

section Rect
variable {X V₁ V₂ : Type}

/-- The full rectangular family, with both assignments kept separate. -/
def full (A₁ : X → Set V₁) (A₂ : X → Set V₂) (Lic : X → Prop) (R₁ : V₁ → Prop) (R₂ : V₂ → Prop) :
    Set (X × (X → V₁) × (X → V₂)) :=
  {p | Lic p.1 ∧ R₁ (p.2.1 p.1) ∧ R₂ (p.2.2 p.1) ∧ ∀ x, p.2.1 x ∈ A₁ x ∧ p.2.2 x ∈ A₂ x}

/-- Perspective B deleted entirely: its admissible sets and its record. -/
def restB (A₁ : X → Set V₁) (Lic : X → Prop) (R₁ : V₁ → Prop) : Set (X × (X → V₁) × (X → V₂)) :=
  {p | Lic p.1 ∧ R₁ (p.2.1 p.1) ∧ ∀ x, p.2.1 x ∈ A₁ x}

/-- **B is indispensable over A's assignment** as soon as `Lic ∩ F₁` has a point `l₂` besides a
point `l₁ ∈ Lic ∩ F₁ ∩ F₂`: every fact `φ` about A's assignment entailed by the full family leaves
the answer open. -/
theorem rect_B_indispensable (A₁ : X → Set V₁) (A₂ : X → Set V₂) (Lic : X → Prop)
    (R₁ : V₁ → Prop) (R₂ : V₂ → Prop) (h₁ : ∀ x, (A₁ x).Nonempty) (h₂ : ∀ x, (A₂ x).Nonempty)
    {l₁ l₂ : X} (hne : l₁ ≠ l₂) (hl₁ : Lic l₁) (hl₂ : Lic l₂)
    (a₁ : V₁) (ha₁ : a₁ ∈ A₁ l₁) (hr₁ : R₁ a₁) (b₁ : V₂) (hb₁ : b₁ ∈ A₂ l₁) (hs₁ : R₂ b₁)
    (a₂ : V₁) (ha₂ : a₂ ∈ A₁ l₂) (hr₂ : R₁ a₂)
    (φ : (X → V₁) → Prop) (hφ : ∀ p ∈ full A₁ A₂ Lic R₁ R₂, φ p.2.1) :
    ∃ p ∈ {p ∈ restB (V₂ := V₂) A₁ Lic R₁ | φ p.2.1}, ∃ q ∈ {p ∈ restB (V₂ := V₂) A₁ Lic R₁ | φ p.2.1},
      p.1 ≠ q.1 := by
  classical
  let v₁ : X → V₁ := fun x => if x = l₁ then a₁ else if x = l₂ then a₂ else (h₁ x).some
  let v₂ : X → V₂ := fun x => if x = l₁ then b₁ else (h₂ x).some
  have hv₁ : ∀ x, v₁ x ∈ A₁ x := by
    intro x
    by_cases e1 : x = l₁
    · subst e1; simp [v₁, ha₁]
    · by_cases e2 : x = l₂
      · subst e2; simp [v₁, e1, ha₂]
      · simp [v₁, e1, e2]; exact (h₁ x).some_mem
  have hv₂ : ∀ x, v₂ x ∈ A₂ x := by
    intro x
    by_cases e1 : x = l₁
    · subst e1; simp [v₂, hb₁]
    · simp [v₂, e1]; exact (h₂ x).some_mem
  have hfull : (l₁, v₁, v₂) ∈ full A₁ A₂ Lic R₁ R₂ :=
    ⟨hl₁, by simp [v₁, hr₁], by simp [v₂, hs₁], fun x => ⟨hv₁ x, hv₂ x⟩⟩
  have hφv : φ v₁ := hφ _ hfull
  refine ⟨(l₁, v₁, v₂), ⟨⟨hl₁, by simp [v₁, hr₁], hv₁⟩, hφv⟩,
    (l₂, v₁, v₂), ⟨⟨hl₂, by simp [v₁, Ne.symm hne, hr₂], hv₁⟩, hφv⟩, hne⟩

end Rect

end Organization.ElementField.Critic
