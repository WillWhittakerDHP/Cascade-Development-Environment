import Research.B032.TestCalculus

/-!
# Parts coupled through a read-only interface

Letters of part 1 may READ part 2 through an interface map `ι : X₂ → I` but not write it;
letters of part 2 act on part 2 alone (`ILift`).

1. `pre_inl_iface`: pulling a rectangle back along a reading letter gives the union, over
   interface values `i`, of rectangles `pre (R₁ · i) o A ×ˢ (B ∩ ι ⁻¹' {i})`;
   `pre_inr_iface`: along a part-2 letter it is the rectangle `A ×ˢ pre R₂ o B`.
2. `P₁` (closure of `Q₁` under `pre (R₁ · i) o` for all `o, i`) and `P₂` (closure of `Q₂`
   together with all interface fibres under `pre R₂ o` and binary intersection).
   `rect_iface_stable`: every pullback of a member of `Rect P₁ P₂` along any letter is a
   union of members of `Rect P₁ P₂`. Hence (`pull_covered_iface`) every pullback of a
   rectangle of `Q₁ × Q₂` along any word is covered, and (`future_iface`) the record on
   `Rect P₁ P₂` determines every future rectangle record.
3. `InterfaceExample`: without the interface fibres in `P₂` the conclusion fails.
-/

namespace FutureTests

section Interface

variable {X₁ X₂ O₁ O₂ I : Type*}

/-- Part-1 letters read part 2 through `ι` and leave it unchanged; part-2 letters act on
part 2 only. -/
def ILift (ι : X₂ → I) (R₁ : O₁ → I → X₁ → X₁ → Prop) (R₂ : O₂ → X₂ → X₂ → Prop) :
    O₁ ⊕ O₂ → X₁ × X₂ → X₁ × X₂ → Prop
  | Sum.inl o, p, q => R₁ o (ι p.2) p.1 q.1 ∧ q.2 = p.2
  | Sum.inr o, p, q => q.1 = p.1 ∧ R₂ o p.2 q.2

variable (ι : X₂ → I) (R₁ : O₁ → I → X₁ → X₁ → Prop) (R₂ : O₂ → X₂ → X₂ → Prop)

theorem pre_inl_iface (o : O₁) (A : Set X₁) (B : Set X₂) :
    pre (ILift ι R₁ R₂) (Sum.inl o) (A ×ˢ B) =
      ⋃ i, pre (fun o => R₁ o i) o A ×ˢ (B ∩ ι ⁻¹' {i}) := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hr, he⟩
    have he' : b' = b := he
    subst he'
    exact Set.mem_iUnion.mpr ⟨ι b', ⟨a', ha', hr⟩, hb', rfl⟩
  · intro h
    obtain ⟨i, ⟨a', ha', hr⟩, hb, hi⟩ := Set.mem_iUnion.mp h
    have hi' : ι b = i := hi
    subst hi'
    exact ⟨(a', b), ⟨ha', hb⟩, hr, rfl⟩

theorem pre_inr_iface (o : O₂) (A : Set X₁) (B : Set X₂) :
    pre (ILift ι R₁ R₂) (Sum.inr o) (A ×ˢ B) = A ×ˢ pre R₂ o B := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, he, hr⟩
    have he' : y₁ = a := he
    subst he'
    exact ⟨hy₁, ⟨y₂, hy₂, hr⟩⟩
  · rintro ⟨ha, ⟨y₂, hy₂, hr⟩⟩
    exact ⟨(a, y₂), ⟨ha, hy₂⟩, rfl, hr⟩

/-- Closure of part-1 tests under pullback along every reading letter at every interface
value. -/
inductive ReadClosure (R₁ : O₁ → I → X₁ → X₁ → Prop) (Q₁ : Set (Set X₁)) : Set X₁ → Prop
  | base {A : Set X₁} : A ∈ Q₁ → ReadClosure R₁ Q₁ A
  | step (o : O₁) (i : I) {A : Set X₁} :
      ReadClosure R₁ Q₁ A → ReadClosure R₁ Q₁ (pre (fun o => R₁ o i) o A)

/-- Closure of generators `G` under part-2 pullback and binary intersection. -/
inductive PreInterClosure (R₂ : O₂ → X₂ → X₂ → Prop) (G : Set (Set X₂)) : Set X₂ → Prop
  | base {B : Set X₂} : B ∈ G → PreInterClosure R₂ G B
  | step (o : O₂) {B : Set X₂} : PreInterClosure R₂ G B → PreInterClosure R₂ G (pre R₂ o B)
  | inter {B C : Set X₂} :
      PreInterClosure R₂ G B → PreInterClosure R₂ G C → PreInterClosure R₂ G (B ∩ C)

/-- The interface cells: fibres of `ι`. -/
def Fibres (ι : X₂ → I) : Set (Set X₂) := {F | ∃ i, F = ι ⁻¹' {i}}

def P₁ (R₁ : O₁ → I → X₁ → X₁ → Prop) (Q₁ : Set (Set X₁)) : Set (Set X₁) :=
  {A | ReadClosure R₁ Q₁ A}

/-- Part-2 tests refined by interface cells. -/
def P₂ (ι : X₂ → I) (R₂ : O₂ → X₂ → X₂ → Prop) (Q₂ : Set (Set X₂)) : Set (Set X₂) :=
  {B | PreInterClosure R₂ (Q₂ ∪ Fibres ι) B}

/-- The same closure without the interface cells. -/
def P₂bare (R₂ : O₂ → X₂ → X₂ → Prop) (Q₂ : Set (Set X₂)) : Set (Set X₂) :=
  {B | PreInterClosure R₂ Q₂ B}

theorem covered_self {X : Type*} (S : Set (Set X)) (T : Set X) (hT : T ∈ S) : Covered S T :=
  fun _ hx => ⟨T, hT, hx, subset_rfl⟩

/-- Pullback along a letter preserves coverage by `S` when `S` is stable for that letter. -/
theorem covered_pre {X O : Type*} (R : O → X → X → Prop) (S : Set (Set X)) (o : O)
    (hS : ∀ T ∈ S, Covered S (pre R o T)) (C : Set X) (hC : Covered S C) :
    Covered S (pre R o C) := by
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨T, hT, hyT, subT⟩ := hC y hy
  obtain ⟨T', hT', hxT', subT'⟩ := hS T hT x ⟨y, hyT, hxy⟩
  refine ⟨T', hT', hxT', fun z hz => ?_⟩
  obtain ⟨u, hu, hzu⟩ := subT' hz
  exact ⟨u, subT hu, hzu⟩

theorem covered_pull {X O : Type*} (R : O → X → X → Prop) (S : Set (Set X))
    (hS : ∀ o, ∀ T ∈ S, Covered S (pre R o T)) (C : Set X) (hC : Covered S C) :
    ∀ w, Covered S (pull R C w) := by
  intro w
  induction w with
  | nil => exact hC
  | cons o w ih => exact covered_pre R S o (hS o) _ ih

/-- Every pullback of a grid cell `A ×ˢ B` (`A ∈ P₁`, `B ∈ P₂`) along any letter is a union
of grid cells. -/
theorem rect_iface_stable (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) :
    ∀ l, ∀ T ∈ Rect (P₁ R₁ Q₁) (P₂ ι R₂ Q₂),
      Covered (Rect (P₁ R₁ Q₁) (P₂ ι R₂ Q₂)) (pre (ILift ι R₁ R₂) l T) := by
  rintro (o | o) _ ⟨A, hA, B, hB, rfl⟩
  · rw [pre_inl_iface]
    intro x hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    refine ⟨_, ⟨_, ReadClosure.step o i hA, _,
      PreInterClosure.inter hB (PreInterClosure.base (Or.inr ⟨i, rfl⟩)), rfl⟩, hxi,
      fun y hy => Set.mem_iUnion.mpr ⟨i, hy⟩⟩
  · rw [pre_inr_iface]
    exact covered_self _ _ ⟨A, hA, _, PreInterClosure.step o hB, rfl⟩

/-- The record on the interface grid is preserved by every letter. -/
theorem same_iface_post (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) (D E : Set (X₁ × X₂))
    (h : Same (Rect (P₁ R₁ Q₁) (P₂ ι R₂ Q₂)) D E) (l : O₁ ⊕ O₂) :
    Same (Rect (P₁ R₁ Q₁) (P₂ ι R₂ Q₂))
      (post (ILift ι R₁ R₂) l D) (post (ILift ι R₁ R₂) l E) :=
  (update_iff_covered _ _).mpr (rect_iface_stable ι R₁ R₂ Q₁ Q₂) D E h l

/-- Every pullback of a rectangle of `Q₁ × Q₂` along any mixed word is a union of cells
of the interface grid `Rect P₁ P₂`. -/
theorem pull_covered_iface (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂))
    (A : Set X₁) (hA : A ∈ Q₁) (B : Set X₂) (hB : B ∈ Q₂) (w : List (O₁ ⊕ O₂)) :
    Covered (Rect (P₁ R₁ Q₁) (P₂ ι R₂ Q₂)) (pull (ILift ι R₁ R₂) (A ×ˢ B) w) :=
  covered_pull _ _ (rect_iface_stable ι R₁ R₂ Q₁ Q₂) _
    (covered_self _ _ ⟨A, ReadClosure.base hA, B, PreInterClosure.base (Or.inl hB), rfl⟩) w

/-- Sufficiency: agreement on the interface grid fixes every future rectangle record. -/
theorem future_iface (Q₁ : Set (Set X₁)) (Q₂ : Set (Set X₂)) (D E : Set (X₁ × X₂))
    (h : Same (Rect (P₁ R₁ Q₁) (P₂ ι R₂ Q₂)) D E) (w : List (O₁ ⊕ O₂)) :
    Same (Rect Q₁ Q₂) (run (ILift ι R₁ R₂) D w) (run (ILift ι R₁ R₂) E w) := by
  refine (future_iff_covered (ILift ι R₁ R₂) _ (Rect Q₁ Q₂)).mpr ?_ D E h w
  rintro w _ ⟨A, hA, B, hB, rfl⟩
  exact pull_covered_iface ι R₁ R₂ Q₁ Q₂ A hA B hB w

end Interface

end FutureTests

/-! ## Separating example: the interface cells cannot be dropped -/

namespace InterfaceExample

open FutureTests

/-- Part 1: is the role repaired? Part 2: which pump occupies it (`false` = pump 0).
The repair letter succeeds only if pump 0 is the occupant. -/
def R₁ : Unit → Bool → Bool → Bool → Prop := fun _ i a a' => a' = (a || !i)

/-- The part-2 letter swaps the occupant. -/
def R₂ : Unit → Bool → Bool → Prop := fun _ b b' => b' = !b

/-- Test: "repaired". -/
def Q₁ : Set (Set Bool) := {{true}}

/-- Part 2 has only the trivial test. -/
def Q₂ : Set (Set Bool) := {Set.univ}

abbrev L := ILift (id : Bool → Bool) R₁ R₂

def D : Set (Bool × Bool) := {(false, false)}
def E : Set (Bool × Bool) := {(false, true)}

theorem P₁_sub : ∀ A ∈ P₁ R₁ Q₁, A = {true} ∨ A = Set.univ := by
  intro A hA
  induction hA with
  | base h => exact Or.inl h
  | step o i _ ih =>
    rcases ih with rfl | rfl <;> cases i
    · right; ext a; cases a <;> simp [pre, R₁]
    · left; ext a; cases a <;> simp [pre, R₁]
    · right; ext a; simp [pre, R₁]
    · right; ext a; simp [pre, R₁]

theorem P₂bare_sub : ∀ B ∈ P₂bare R₂ Q₂, B = Set.univ := by
  intro B hB
  induction hB with
  | base h => exact h
  | step o _ ih => subst ih; ext b; simp [pre, R₂]
  | inter _ _ ih1 ih2 => subst ih1; subst ih2; simp

/-- D and E agree on the grid without interface cells. -/
theorem same_bare : Same (Rect (P₁ R₁ Q₁) (P₂bare R₂ Q₂)) D E := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  rcases P₁_sub A hA with rfl | rfl <;> rw [P₂bare_sub B hB] <;> simp [Hit, D, E]

/-- Swap the occupant, then attempt the repair. -/
def w : List (Unit ⊕ Unit) := [Sum.inr (), Sum.inl ()]

theorem mixed_separates :
    ¬ Same (Rect Q₁ Q₂) (run L D w) (run L E w) := by
  intro h
  have h1 := h ({true} ×ˢ Set.univ) ⟨{true}, rfl, Set.univ, rfl, rfl⟩
  rw [hit_run, hit_run] at h1
  simp [Hit, D, E, w, pull, pre, ILift, R₁, R₂] at h1

/-- Dropping the interface cells breaks sufficiency. -/
theorem bare_not_sufficient :
    ¬ ∀ D E : Set (Bool × Bool), Same (Rect (P₁ R₁ Q₁) (P₂bare R₂ Q₂)) D E →
        ∀ w, Same (Rect Q₁ Q₂) (run L D w) (run L E w) :=
  fun h => mixed_separates (h D E same_bare w)

/-- Consistency with `future_iface`: the interface grid does separate D and E. -/
theorem iface_separates : ¬ Same (Rect (P₁ R₁ Q₁) (P₂ id R₂ Q₂)) D E :=
  fun h => mixed_separates (future_iface id R₁ R₂ Q₁ Q₂ D E h w)

end InterfaceExample
