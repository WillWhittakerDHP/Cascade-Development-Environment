import CascadeMemory.FutureTests.Calculus.Basic
import Mathlib.Data.Set.Prod

/-!
# The test calculus: points and families, the hull, and parts

1. Points and families. On single points the tests met decide `B` exactly when `B` is saturated
   (`point_iff_saturated`); on all families `B` must be a union of tests (`hit_iff_covered`), which
   implies saturation (`covered_saturated`). On the Boolean square `{11}` is saturated and not covered
   by the local cells (`square_saturated`, `square_not_covered`), and agreement `{00,11}` and
   disagreement `{01,10}` meet the same cells (`agree_disagree_same_reports`).
2. The hull. Among the subfamilies of `B`, a property of families depends only on the tests of `S` met
   exactly when it cannot tell a family `D` from `B ∩ hull S D` (`preserved_iff_hull`).
3. Universal tests. "Every member of `D` lies in `U`" is decided on all families exactly when `Uᶜ` is
   covered (`all_iff_covered`); the local cells decide "all are 11" (`square_all_covered`).
4. Parts. With letters acting on one part, pullbacks of rectangles are rectangles of local pullbacks
   (`pull_prod`), and the future record of rectangle answers is the record on the rectangles of the
   parts' pulled-back tests (`future_rect`). A nonempty rectangle is covered by the local cylinders
   exactly when one side is the whole part and the other is covered by its tests (`rect_covered_iff`), so
   never if both sides are proper (`rect_not_covered`). The records after words of one part's letters
   determine those after all words exactly when each rectangle of the parts' pulled-back tests is a union
   of rectangles with one side not pulled back (`pure_compose_iff`).
-/

namespace Cascade.FutureTests.Calculus

variable {X : Type*}

/-! ## 1. Points and families -/

def Saturated (S : Set (Set X)) (B : Set X) : Prop :=
  ∀ x y, (∀ T ∈ S, x ∈ T ↔ y ∈ T) → x ∈ B → y ∈ B

theorem same_singleton (S : Set (Set X)) (x y : X) :
    Same S {x} {y} ↔ ∀ T ∈ S, x ∈ T ↔ y ∈ T := by
  simp [Same, Hit]

theorem point_iff_saturated (S : Set (Set X)) (B : Set X) :
    (∀ x y, Same S {x} {y} → (x ∈ B ↔ y ∈ B)) ↔ Saturated S B := by
  constructor
  · intro h x y hxy hx
    exact (h x y ((same_singleton S x y).mpr hxy)).mp hx
  · intro h x y hxy
    have h1 := (same_singleton S x y).mp hxy
    exact ⟨h x y h1, h y x (fun T hT => (h1 T hT).symm)⟩

theorem covered_saturated (S : Set (Set X)) (B : Set X) (hc : Covered S B) :
    Saturated S B := by
  intro x y hxy hx
  obtain ⟨T, hT, hxT, sub⟩ := hc x hx
  exact sub ((hxy T hT).mp hxT)

/-- The local cells of the Boolean square: each coordinate read by itself. -/
def squareTests : Set (Set (Bool × Bool)) :=
  {{p | p.1 = true}, {p | p.1 = false}, {p | p.2 = true}, {p | p.2 = false}}

theorem square_saturated : Saturated squareTests {((true : Bool), (true : Bool))} := by
  intro x y hxy hx
  have hx' : x = (true, true) := hx
  subst hx'
  have h1 := (hxy {p | p.1 = true} (by simp [squareTests])).mp rfl
  have h2 := (hxy {p | p.2 = true} (by simp [squareTests])).mp rfl
  show y = (true, true)
  exact Prod.ext h1 h2

theorem square_not_covered : ¬ Covered squareTests {((true : Bool), (true : Bool))} := by
  intro hc
  obtain ⟨T, hT, hxT, sub⟩ := hc (true, true) rfl
  simp only [squareTests, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · have := sub (show ((true, false) : Bool × Bool) ∈ {p : Bool × Bool | p.1 = true} from rfl)
    simp at this
  · exact absurd hxT (by simp)
  · have := sub (show ((false, true) : Bool × Bool) ∈ {p : Bool × Bool | p.2 = true} from rfl)
    simp at this
  · exact absurd hxT (by simp)

theorem agree_disagree_same_reports :
    Same squareTests {(false,false),(true,true)} {(false,true),(true,false)} := by
  intro T hT
  simp only [squareTests, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl | rfl | rfl <;> simp [Hit]

theorem agree_disagree_differ :
    Hit ({(false,false),(true,true)} : Set (Bool × Bool)) {(true,true)} ∧
    ¬ Hit ({(false,true),(true,false)} : Set (Bool × Bool)) {(true,true)} := by
  simp [Hit]

/-! ## 2. The hull -/

theorem preserved_iff_hull {X : Type*} (S : Set (Set X)) (B : Set X) (Q : Set X → Prop) :
    (∀ D E, D ⊆ B → E ⊆ B → Same S D E → (Q D ↔ Q E)) ↔ ∀ D ⊆ B, (Q D ↔ Q (B ∩ hull S D)) := by
  constructor
  · intro h D hD
    refine h _ _ hD Set.inter_subset_left fun T hT => ⟨fun ⟨x, hx, hxT⟩ => ?_, fun ⟨x, hx, hxT⟩ => hx.2 T hT hxT⟩
    exact ⟨x, ⟨hD hx, fun _ _ hxU => ⟨x, hx, hxU⟩⟩, hxT⟩
  · intro h D E hD hE hs
    rw [h D hD, h E hE, same_iff_hull_eq.1 hs]

/-! ## 3. Universal tests -/

theorem all_iff_covered (S : Set (Set X)) (U : Set X) :
    (∀ D E, Same S D E → (D ⊆ U ↔ E ⊆ U)) ↔ Covered S Uᶜ := by
  have h (D : Set X) : Hit D Uᶜ ↔ ¬ D ⊆ U := Set.not_subset.symm
  simp only [← hit_iff_covered, h, not_iff_not]

theorem square_all_covered :
    Covered squareTests ({((true : Bool), (true : Bool))}ᶜ) := by
  rintro ⟨a, b⟩ hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_and] at hx
  cases a
  · refine ⟨{p | p.1 = false}, by simp [squareTests], rfl, ?_⟩
    rintro ⟨c, d⟩ (h : c = false)
    simp [h]
  · have hb : b = «false» := by simpa using hx rfl
    refine ⟨{p | p.2 = false}, by simp [squareTests], hb, ?_⟩
    rintro ⟨c, d⟩ (h : d = false)
    simp [h]

/-! ## 4. Parts: rectangles and cylinders -/

section Parts

variable {X₁ X₂ O₁ O₂ : Type*}

/-- Letters of the left part act on the left coordinate and leave the right alone, and dually. -/
def Lift (R₁ : O₁ → X₁ → X₁ → Prop) (R₂ : O₂ → X₂ → X₂ → Prop) :
    O₁ ⊕ O₂ → X₁ × X₂ → X₁ × X₂ → Prop
  | Sum.inl o, p, q => R₁ o p.1 q.1 ∧ q.2 = p.2
  | Sum.inr o, p, q => q.1 = p.1 ∧ R₂ o p.2 q.2

variable (R₁ : O₁ → X₁ → X₁ → Prop) (R₂ : O₂ → X₂ → X₂ → Prop)

theorem pre_inl (o : O₁) (A : Set X₁) (B : Set X₂) :
    pre (Lift R₁ R₂) (Sum.inl o) (A ×ˢ B) = pre R₁ o A ×ˢ B := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hr, he⟩
    have he' : y₂ = b := he
    subst he'
    exact ⟨⟨y₁, hy₁, hr⟩, hy₂⟩
  · rintro ⟨⟨y₁, hy₁, hr⟩, hb⟩
    exact ⟨(y₁, b), ⟨hy₁, hb⟩, hr, rfl⟩

theorem pre_inr (o : O₂) (A : Set X₁) (B : Set X₂) :
    pre (Lift R₁ R₂) (Sum.inr o) (A ×ˢ B) = A ×ˢ pre R₂ o B := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, he, hr⟩
    have he' : y₁ = a := he
    subst he'
    exact ⟨hy₁, ⟨y₂, hy₂, hr⟩⟩
  · rintro ⟨ha, ⟨y₂, hy₂, hr⟩⟩
    exact ⟨(a, y₂), ⟨ha, hy₂⟩, rfl, hr⟩

theorem pull_prod (A : Set X₁) (B : Set X₂) (w : List (O₁ ⊕ O₂)) :
    pull (Lift R₁ R₂) (A ×ˢ B) w =
      pull R₁ A (w.filterMap Sum.getLeft?) ×ˢ pull R₂ B (w.filterMap Sum.getRight?) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l with
    | inl o =>
      simp only [pull, ih, List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl]
      exact pre_inl R₁ R₂ o _ _
    | inr o =>
      simp only [pull, ih, List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr]
      exact pre_inr R₁ R₂ o _ _

omit R₁ R₂ in
theorem filterMap_left_inl (w : List O₁) :
    w.filterMap (Sum.getLeft? ∘ (Sum.inl : O₁ → O₁ ⊕ O₂)) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

omit R₁ R₂ in
theorem filterMap_left_inr (w : List O₂) :
    w.filterMap (Sum.getLeft? ∘ (Sum.inr : O₂ → O₁ ⊕ O₂)) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.filterMap_cons, ih]

omit R₁ R₂ in
theorem filterMap_right_inl (w : List O₁) :
    w.filterMap (Sum.getRight? ∘ (Sum.inl : O₁ → O₁ ⊕ O₂)) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.filterMap_cons, ih]

omit R₁ R₂ in
theorem filterMap_right_inr (w : List O₂) :
    w.filterMap (Sum.getRight? ∘ (Sum.inr : O₂ → O₁ ⊕ O₂)) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [List.filterMap_cons, ih]

/-- Rectangles from two local test families. -/
def Rect (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) : Set (Set (X₁ × X₂)) :=
  {C | ∃ A ∈ S₁, ∃ B ∈ S₂, C = A ×ˢ B}

theorem tests_rect (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) :
    Tests (Lift R₁ R₂) (Rect Q₁ Q₂) Set.univ =
      Rect (Tests R₁ Q₁ Set.univ) (Tests R₂ Q₂ Set.univ) := by
  ext C
  constructor
  · rintro ⟨w, -, T, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, trivial, A, hA, rfl⟩, _, ⟨_, trivial, B, hB, rfl⟩, pull_prod R₁ R₂ A B w⟩
  · rintro ⟨_, ⟨w₁, -, A, hA, rfl⟩, _, ⟨w₂, -, B, hB, rfl⟩, rfl⟩
    refine ⟨w₁.map Sum.inl ++ w₂.map Sum.inr, trivial, A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, ?_⟩
    rw [pull_prod]
    simp only [List.filterMap_append, List.filterMap_map]
    rw [filterMap_left_inl, filterMap_left_inr, filterMap_right_inl, filterMap_right_inr]
    simp

theorem future_rect (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) (D E : Set (X₁ × X₂)) :
    (∀ w, Same (Rect Q₁ Q₂) (run (Lift R₁ R₂) D w) (run (Lift R₁ R₂) E w)) ↔
      Same (Rect (Tests R₁ Q₁ Set.univ) (Tests R₂ Q₂ Set.univ)) D E := by
  rw [← tests_rect, same_tests]
  simp

/-- Cylinders over each part's tests. -/
def Cyl (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) : Set (Set (X₁ × X₂)) :=
  {C | (∃ A ∈ S₁, C = A ×ˢ Set.univ) ∨ (∃ B ∈ S₂, C = Set.univ ×ˢ B)}

theorem rect_not_covered (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) (A : Set X₁) (B : Set X₂)
    (hne : (A ×ˢ B).Nonempty) (hA : A ≠ Set.univ) (hB : B ≠ Set.univ) :
    ¬ Covered (Cyl S₁ S₂) (A ×ˢ B) := by
  intro hc
  obtain ⟨⟨a, b⟩, ha, hb⟩ := hne
  obtain ⟨a', ha'⟩ := (Set.ne_univ_iff_exists_notMem A).mp hA
  obtain ⟨b', hb'⟩ := (Set.ne_univ_iff_exists_notMem B).mp hB
  obtain ⟨T, hT, hxT, sub⟩ := hc (a, b) ⟨ha, hb⟩
  rcases hT with ⟨A₀, -, rfl⟩ | ⟨B₀, -, rfl⟩
  · exact hb' (sub (show (a, b') ∈ A₀ ×ˢ (Set.univ : Set X₂) from ⟨hxT.1, trivial⟩)).2
  · exact ha' (sub (show (a', b) ∈ (Set.univ : Set X₁) ×ˢ B₀ from ⟨trivial, hxT.2⟩)).1

theorem cyl_covered_left (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) (A : Set X₁)
    (hA : Covered S₁ A) : Covered (Cyl S₁ S₂) (A ×ˢ Set.univ) := by
  rintro ⟨a, b⟩ ⟨ha, -⟩
  obtain ⟨T, hT, haT, sub⟩ := hA a ha
  exact ⟨T ×ˢ Set.univ, Or.inl ⟨T, hT, rfl⟩, ⟨haT, trivial⟩,
    fun p hp => ⟨sub hp.1, trivial⟩⟩

theorem cyl_covered_right (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) (B : Set X₂)
    (hB : Covered S₂ B) : Covered (Cyl S₁ S₂) (Set.univ ×ˢ B) := by
  rintro ⟨a, b⟩ ⟨-, hb⟩
  obtain ⟨T, hT, hbT, sub⟩ := hB b hb
  exact ⟨Set.univ ×ˢ T, Or.inr ⟨T, hT, rfl⟩, ⟨trivial, hbT⟩,
    fun p hp => ⟨trivial, sub hp.2⟩⟩

theorem rect_covered_iff (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) (A : Set X₁) (B : Set X₂)
    (hne : (A ×ˢ B).Nonempty) :
    Covered (Cyl S₁ S₂) (A ×ˢ B) ↔
      (B = Set.univ ∧ Covered S₁ A) ∨ (A = Set.univ ∧ Covered S₂ B) := by
  constructor
  · intro hc
    by_cases hA : A = Set.univ
    · by_cases hB : B = Set.univ
      · subst hA
        subst hB
        by_cases h1 : Covered S₁ (Set.univ : Set X₁)
        · exact Or.inl ⟨rfl, h1⟩
        · right
          refine ⟨rfl, ?_⟩
          have hex : ∃ a : X₁, ∀ T ∈ S₁, a ∉ T := by
            by_contra hn
            push_neg at hn
            apply h1
            intro a _
            obtain ⟨T, hT, haT⟩ := hn a
            exact ⟨T, hT, haT, Set.subset_univ _⟩
          obtain ⟨a, ha⟩ := hex
          intro b _
          obtain ⟨T, hT, hxT, _⟩ := hc (a, b) ⟨trivial, trivial⟩
          rcases hT with ⟨A₀, hA₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
          · exact absurd hxT.1 (ha A₀ hA₀)
          · exact ⟨B₀, hB₀, hxT.2, Set.subset_univ _⟩
      · right
        refine ⟨hA, ?_⟩
        subst hA
        obtain ⟨b', hb'⟩ := (Set.ne_univ_iff_exists_notMem B).mp hB
        obtain ⟨⟨a, _⟩, -, -⟩ := hne
        intro b hb
        obtain ⟨T, hT, hxT, sub⟩ := hc (a, b) ⟨trivial, hb⟩
        rcases hT with ⟨A₀, hA₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
        · exact absurd
            (sub (show (a, b') ∈ A₀ ×ˢ (Set.univ : Set X₂) from ⟨hxT.1, trivial⟩)).2 hb'
        · exact ⟨B₀, hB₀, hxT.2, fun y hy =>
            (sub (show (a, y) ∈ (Set.univ : Set X₁) ×ˢ B₀ from ⟨trivial, hy⟩)).2⟩
    · by_cases hB : B = Set.univ
      · left
        refine ⟨hB, ?_⟩
        subst hB
        obtain ⟨a', ha'⟩ := (Set.ne_univ_iff_exists_notMem A).mp hA
        obtain ⟨⟨_, b⟩, -, -⟩ := hne
        intro a ha
        obtain ⟨T, hT, hxT, sub⟩ := hc (a, b) ⟨ha, trivial⟩
        rcases hT with ⟨A₀, hA₀, rfl⟩ | ⟨B₀, hB₀, rfl⟩
        · exact ⟨A₀, hA₀, hxT.1, fun y hy =>
            (sub (show (y, b) ∈ A₀ ×ˢ (Set.univ : Set X₂) from ⟨hy, trivial⟩)).1⟩
        · exact absurd
            (sub (show (a', b) ∈ (Set.univ : Set X₁) ×ˢ B₀ from ⟨trivial, hxT.2⟩)).1 ha'
      · exact absurd hc (rect_not_covered S₁ S₂ A B hne hA hB)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact cyl_covered_left S₁ S₂ A h
    · exact cyl_covered_right S₁ S₂ B h

/-- Words drawn entirely from one part's letters. -/
def PureWords : Set (List (O₁ ⊕ O₂)) :=
  {w | ∃ w₁ : List O₁, w = w₁.map Sum.inl} ∪ {w | ∃ w₂ : List O₂, w = w₂.map Sum.inr}

theorem tests_pure (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) :
    Tests (Lift R₁ R₂) (Rect Q₁ Q₂) PureWords =
      Rect (Tests R₁ Q₁ Set.univ) Q₂ ∪ Rect Q₁ (Tests R₂ Q₂ Set.univ) := by
  ext C
  constructor
  · rintro ⟨w, hw, T, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    rcases hw with ⟨w₁, rfl⟩ | ⟨w₂, rfl⟩
    · left
      refine ⟨_, ⟨w₁, trivial, A, hA, rfl⟩, B, hB, ?_⟩
      rw [pull_prod]
      simp only [List.filterMap_map]
      rw [filterMap_left_inl, filterMap_right_inl]
      rfl
    · right
      refine ⟨A, hA, _, ⟨w₂, trivial, B, hB, rfl⟩, ?_⟩
      rw [pull_prod]
      simp only [List.filterMap_map]
      rw [filterMap_left_inr, filterMap_right_inr]
      rfl
  · rintro (⟨_, ⟨w₁, -, A, hA, rfl⟩, B, hB, rfl⟩ | ⟨A, hA, _, ⟨w₂, -, B, hB, rfl⟩, rfl⟩)
    · refine ⟨w₁.map Sum.inl, Or.inl ⟨w₁, rfl⟩, A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, ?_⟩
      rw [pull_prod]
      simp only [List.filterMap_map]
      rw [filterMap_left_inl, filterMap_right_inl]
      rfl
    · refine ⟨w₂.map Sum.inr, Or.inr ⟨w₂, rfl⟩, A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, ?_⟩
      rw [pull_prod]
      simp only [List.filterMap_map]
      rw [filterMap_left_inr, filterMap_right_inr]
      rfl

theorem pure_compose_iff (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) :
    (∀ D E, (∀ w ∈ PureWords, Same (Rect Q₁ Q₂) (run (Lift R₁ R₂) D w) (run (Lift R₁ R₂) E w)) →
      ∀ w, Same (Rect Q₁ Q₂) (run (Lift R₁ R₂) D w) (run (Lift R₁ R₂) E w)) ↔
    ∀ A ∈ Tests R₁ Q₁ Set.univ, ∀ B ∈ Tests R₂ Q₂ Set.univ,
      Covered (Rect (Tests R₁ Q₁ Set.univ) Q₂ ∪ Rect Q₁ (Tests R₂ Q₂ Set.univ)) (A ×ˢ B) := by
  have key : ∀ D E, (∀ w, Same (Rect Q₁ Q₂) (run (Lift R₁ R₂) D w) (run (Lift R₁ R₂) E w)) ↔
      Same (Rect (Tests R₁ Q₁ Set.univ) (Tests R₂ Q₂ Set.univ)) D E :=
    fun D E => future_rect R₁ R₂ Q₁ Q₂ D E
  simp_rw [key, ← same_tests, tests_pure]
  rw [same_imp_iff]
  constructor
  · intro h A hA B hB
    exact h _ ⟨A, hA, B, hB, rfl⟩
  · rintro h _ ⟨A, hA, B, hB, rfl⟩
    exact h A hA B hB

end Parts

end Cascade.FutureTests.Calculus
