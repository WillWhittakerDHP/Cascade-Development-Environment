import Mathlib
import Organization.Lift
import Research.A008.Partner

/-!
# B023 Target B: composing existential whole-level facts through a middle whole with passage

Research Lean, commission B023 (formalizer-1). Not part of any release.

Members `A`, `M`, `C`; wholes `X : Set A`, `Y : Set M`, `Z : Set C`; relations
`R : A → M → Prop`, `S : M → C → Prop`; internal passage `P : M → M → Prop`.
The some-pair lift is the release's `Organization.Lift.Ex`.

* B1 `through_iff`: the through-passage fact is `P` meeting `Arr × Dep`.
* B2 `uniform_iff` (needs `Nonempty A`, `Nonempty C`; `uniform_of_isEmpty_left` shows why),
  `uniform_rtg_iff` (reflexive-transitive closure of `P` restricted to `Y`).
* B3 `through_eq_iff_meet`, `through_eq_iff_ex_compVia`, `arr_inter_dep_eq`,
  `ex_compVia_iff_of_B1` (the release's `Organization.Lift.ex_compVia_iff` rederived from B1),
  `through_eq_iff_meet_of_release` (B3 derived from the release theorem).
* B4 `through_state_iff` (B1 at middle type `M × St`, passage `P ×ˢ K`),
  `through_forget_state` (trivial state compatibility = member-level composition),
  `StateExample.member_level_composes`, `StateExample.state_level_fails`.
* B5 `agree_all_iff` (equal verdicts for every partner iff `P = P'` on `Y × Y`),
  `agree_class_iff` (on a partner class: equal hits on the rectangles it realizes),
  `agree_class_iff_pequiv`, `agree_class_iff_profileEq_A008` (instances of
  `Research.A008.Partner.PEquiv` / `pequiv_iff_profileEq`).
-/

namespace Research.B023.Passage

open Organization.Lift Organization.Incidence

section Basic

variable {A M C : Type}

/-- Arrival witnesses: members of `Y` reached from `X` by `R`. -/
def Arr (R : A → M → Prop) (X : Set A) (Y : Set M) : Set M := {y | y ∈ Y ∧ ∃ x ∈ X, R x y}

/-- Departure witnesses: members of `Y` that reach `Z` by `S`. -/
def Dep (S : M → C → Prop) (Y : Set M) (Z : Set C) : Set M := {y | y ∈ Y ∧ ∃ z ∈ Z, S y z}

/-- The through-passage fact `Ex (R ; P|_Y ; S) X Z`. -/
def Through (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ y' ∈ Y, ∃ z ∈ Z, R x y ∧ P y y' ∧ S y' z

/-- `P` meets the rectangle `U × V`. -/
def MeetsRect (P : M → M → Prop) (U V : Set M) : Prop := ∃ y ∈ U, ∃ y' ∈ V, P y y'

theorem arr_subset (R : A → M → Prop) (X : Set A) (Y : Set M) : Arr R X Y ⊆ Y := fun _ h => h.1
theorem dep_subset (S : M → C → Prop) (Y : Set M) (Z : Set C) : Dep S Y Z ⊆ Y := fun _ h => h.1

theorem arr_nonempty_iff (R : A → M → Prop) (X : Set A) (Y : Set M) :
    (Arr R X Y).Nonempty ↔ Ex R X Y :=
  ⟨fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, h⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h⟩⟩

theorem dep_nonempty_iff (S : M → C → Prop) (Y : Set M) (Z : Set C) :
    (Dep S Y Z).Nonempty ↔ Ex S Y Z :=
  ⟨fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h⟩, fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h⟩⟩

/-- **B1.** The through-passage fact holds iff the passage meets arrival × departure witnesses. -/
theorem through_iff (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ MeetsRect P (Arr R X Y) (Dep S Y Z) := by
  constructor
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩
    exact ⟨y, ⟨hy, x, hx, hr⟩, y', ⟨hy', z, hz, hs⟩, hp⟩
  · rintro ⟨y, ⟨hy, x, hx, hr⟩, y', ⟨hy', z, hz, hs⟩, hp⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩

/-- The through-passage fact implies both separate some-pair facts. -/
theorem ex_of_through {R : A → M → Prop} {P : M → M → Prop} {S : M → C → Prop}
    {X : Set A} {Y : Set M} {Z : Set C} (h : Through R P S X Y Z) : Ex R X Y ∧ Ex S Y Z := by
  obtain ⟨x, hx, y, hy, y', hy', z, hz, hr, -, hs⟩ := h
  exact ⟨⟨x, hx, y, hy, hr⟩, ⟨y', hy', z, hz, hs⟩⟩

/-- **B1, conditional form.** Given `Ex R X Y` and `Ex S Y Z`, the through-passage fact holds iff
`P` meets `Arr × Dep`. (The two premises are not used: `through_iff` holds outright.) -/
theorem through_iff_of_ex {R : A → M → Prop} (P : M → M → Prop) {S : M → C → Prop}
    {X : Set A} {Y : Set M} {Z : Set C} (_ : Ex R X Y) (_ : Ex S Y Z) :
    Through R P S X Y Z ↔ MeetsRect P (Arr R X Y) (Dep S Y Z) :=
  through_iff R P S X Y Z

/-- The test partner isolating `y` then `y'`: `X = univ`, `R _ m ↔ m = y`, `S m _ ↔ m = y'`. -/
theorem through_point [Nonempty A] [Nonempty C] (P : M → M → Prop) {Y : Set M} {y y' : M}
    (hy : y ∈ Y) (hy' : y' ∈ Y) :
    Through (fun (_ : A) m => m = y) P (fun m (_ : C) => m = y') Set.univ Y Set.univ ↔
      P y y' := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨c⟩ := ‹Nonempty C›
  constructor
  · rintro ⟨_, -, _, -, _, -, _, -, rfl, hp, rfl⟩
    exact hp
  · intro hp
    exact ⟨a, trivial, y, hy, y', hy', c, trivial, rfl, hp, rfl⟩

/-- **B2.** For fixed `Y` and `P`, two separately true some-pair facts always compose through
`P|_Y` (for all `X, Z, R, S`) iff `P y y'` for all `y, y' ∈ Y`. Needs `A`, `C` nonempty. -/
theorem uniform_iff [Nonempty A] [Nonempty C] (Y : Set M) (P : M → M → Prop) :
    (∀ (X : Set A) (Z : Set C) (R : A → M → Prop) (S : M → C → Prop),
        Ex R X Y → Ex S Y Z → Through R P S X Y Z) ↔
      ∀ y ∈ Y, ∀ y' ∈ Y, P y y' := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨c⟩ := ‹Nonempty C›
  constructor
  · intro h y hy y' hy'
    exact (through_point P hy hy').mp
      (h _ _ _ _ ⟨a, trivial, y, hy, rfl⟩ ⟨y', hy', c, trivial, rfl⟩)
  · rintro h X Z R S ⟨x, hx, y, hy, hr⟩ ⟨y', hy', z, hz, hs⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, hr, h y hy y' hy', hs⟩

/-- Why B2 needs `Nonempty A`: with `A` empty the uniform implication holds for every `P`. -/
theorem uniform_of_isEmpty_left [IsEmpty A] (Y : Set M) (P : M → M → Prop) :
    ∀ (X : Set A) (Z : Set C) (R : A → M → Prop) (S : M → C → Prop),
      Ex R X Y → Ex S Y Z → Through R P S X Y Z :=
  fun _ _ _ _ ⟨x, _⟩ _ => isEmptyElim x

/-- `P` restricted to `Y`. -/
def restrict (Y : Set M) (P : M → M → Prop) : M → M → Prop := fun y y' => y ∈ Y ∧ y' ∈ Y ∧ P y y'

/-- **B2, closure form.** With passage the reflexive-transitive closure of `P|_Y`, composition
always succeeds iff `Y` is strongly connected under `P|_Y` (paths stay in `Y`). -/
theorem uniform_rtg_iff [Nonempty A] [Nonempty C] (Y : Set M) (P : M → M → Prop) :
    (∀ (X : Set A) (Z : Set C) (R : A → M → Prop) (S : M → C → Prop),
        Ex R X Y → Ex S Y Z → Through R (Relation.ReflTransGen (restrict Y P)) S X Y Z) ↔
      ∀ y ∈ Y, ∀ y' ∈ Y, Relation.ReflTransGen (restrict Y P) y y' :=
  uniform_iff Y _

/-! ### B3: passage = equality is the meeting theorem -/

/-- **B3.** With `P = Eq`, the through-passage fact is the meeting of the witness sets. -/
theorem through_eq_iff_meet (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R Eq S X Y Z ↔ (Arr R X Y ∩ Dep S Y Z).Nonempty := by
  rw [through_iff]
  constructor
  · rintro ⟨y, hy, y', hy', rfl⟩
    exact ⟨y, hy, hy'⟩
  · rintro ⟨y, hy, hy'⟩
    exact ⟨y, hy, y, hy', rfl⟩

/-- With `P = Eq` the through-passage fact is the release's lift of `compVia`. -/
theorem through_eq_iff_ex_compVia (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R Eq S X Y Z ↔ Ex (compVia R S Y) X Z := by
  constructor
  · rintro ⟨x, hx, y, hy, _, -, z, hz, hr, rfl, hs⟩
    exact ⟨x, hx, z, hz, y, hy, hr, hs⟩
  · rintro ⟨x, hx, z, hz, y, hy, hr, hs⟩
    exact ⟨x, hx, y, hy, y, hy, z, hz, hr, rfl, hs⟩

/-- The witness sets are the release's three-way intersection. -/
theorem arr_inter_dep_eq (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Arr R X Y ∩ Dep S Y Z = exImg R X ∩ Y ∩ exImg (conv S) Z := by
  ext y
  simp only [Arr, Dep, exImg, conv, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

/-- The release's meeting theorem `Organization.Lift.ex_compVia_iff`, rederived from B1. -/
theorem ex_compVia_iff_of_B1 (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Ex (compVia R S Y) X Z ↔ (exImg R X ∩ Y ∩ exImg (conv S) Z).Nonempty := by
  rw [← through_eq_iff_ex_compVia, through_eq_iff_meet, arr_inter_dep_eq]

/-- B3 derived instead from the release theorem `Organization.Lift.ex_compVia_iff`. -/
theorem through_eq_iff_meet_of_release (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R Eq S X Y Z ↔ (Arr R X Y ∩ Dep S Y Z).Nonempty := by
  rw [through_eq_iff_ex_compVia, ex_compVia_iff, arr_inter_dep_eq]

end Basic

/-! ### B4: states at the interface -/

section States

variable {A M C St : Type}

/-- Passage on members with states: `P` on members and compatibility `K` on states. -/
def prodRel (P : M → M → Prop) (K : St → St → Prop) : M × St → M × St → Prop :=
  fun p q => P p.1 q.1 ∧ K p.2 q.2

/-- **B4.** The state-respecting composition is B1 with middle type `M × St` and passage
`P ×ˢ K`. -/
theorem through_state_iff (R : A → M × St → Prop) (P : M → M → Prop) (K : St → St → Prop)
    (S : M × St → C → Prop) (X : Set A) (Y : Set (M × St)) (Z : Set C) :
    Through R (prodRel P K) S X Y Z ↔
      ∃ p ∈ Arr R X Y, ∃ q ∈ Dep S Y Z, P p.1 q.1 ∧ K p.2 q.2 :=
  through_iff R (prodRel P K) S X Y Z

/-- Member-level shadows: forget the state. -/
def memberL (R : A → M × St → Prop) : A → M → Prop := fun x y => ∃ s, R x (y, s)
def memberR (S : M × St → C → Prop) : M → C → Prop := fun y z => ∃ s, S (y, s) z

/-- With trivial state compatibility and a product middle whole, the state-level composition is
the member-level composition of the shadows. -/
theorem through_forget_state (R : A → M × St → Prop) (P : M → M → Prop)
    (S : M × St → C → Prop) (X : Set A) (Y : Set M) (Z : Set C) :
    Through R (prodRel P (fun _ _ => True)) S X (Y ×ˢ (Set.univ : Set St)) Z ↔
      Through (memberL R) P (memberR S) X Y Z := by
  constructor
  · rintro ⟨x, hx, ⟨y, s⟩, ⟨hy, -⟩, ⟨y', s'⟩, ⟨hy', -⟩, z, hz, hr, ⟨hp, -⟩, hs⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩
    exact ⟨x, hx, (y, s), ⟨hy, trivial⟩, (y', s'), ⟨hy', trivial⟩, z, hz, hr, ⟨hp, trivial⟩, hs⟩

namespace StateExample

/-- Arrival in state `false`. -/
def R : Unit → Unit × Bool → Prop := fun _ p => p.2 = false
/-- Departure from state `true`. -/
def S : Unit × Bool → Unit → Prop := fun p _ => p.2 = true

/-- Arrival and departure witnesses meet on the member. -/
theorem meet_on_member :
    (Prod.fst '' Arr R Set.univ Set.univ ∩ Prod.fst '' Dep S Set.univ Set.univ).Nonempty :=
  ⟨(), ⟨((), false), ⟨trivial, (), trivial, rfl⟩, rfl⟩,
    ⟨((), true), ⟨trivial, (), trivial, rfl⟩, rfl⟩⟩

/-- ... but not as member-state pairs. -/
theorem not_meet_on_state : Arr R Set.univ Set.univ ∩ Dep S Set.univ Set.univ = ∅ := by
  ext ⟨u, s⟩
  simp only [Arr, Dep, R, S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨_, rfl⟩ ⟨_, h⟩
  exact Bool.false_ne_true h

/-- The plain member-level composition (passage `Eq` on members) succeeds. -/
theorem member_level_composes :
    Through (memberL R) Eq (memberR S) Set.univ Set.univ Set.univ :=
  ⟨(), trivial, (), trivial, (), trivial, (), trivial, ⟨false, rfl⟩, rfl, ⟨true, rfl⟩⟩

/-- The state-respecting composition (passage `Eq ×ˢ Eq`) fails. -/
theorem state_level_fails :
    ¬ Through R (prodRel Eq Eq) S Set.univ Set.univ Set.univ := by
  rintro ⟨_, -, ⟨_, s⟩, -, ⟨_, s'⟩, -, _, -, hr, ⟨-, hk⟩, hs⟩
  simp only [R, S] at hr hs
  subst hr hs
  exact Bool.false_ne_true hk

end StateExample

end States

/-! ### B5: passages giving the same verdicts -/

section Agreement

variable {A M C : Type}

/-- **B5 (all partners).** Two passages give the same through-passage verdicts for every
`X, Z, R, S` iff they agree on `Y × Y`. Needs `A`, `C` nonempty. -/
theorem agree_all_iff [Nonempty A] [Nonempty C] (Y : Set M) (P P' : M → M → Prop) :
    (∀ (X : Set A) (Z : Set C) (R : A → M → Prop) (S : M → C → Prop),
        Through R P S X Y Z ↔ Through R P' S X Y Z) ↔
      ∀ y ∈ Y, ∀ y' ∈ Y, (P y y' ↔ P' y y') := by
  constructor
  · intro h y hy y' hy'
    rw [← through_point (A := A) (C := C) P hy hy', ← through_point (A := A) (C := C) P' hy hy']
    exact h _ _ _ _
  · intro h X Z R S
    rw [through_iff, through_iff]
    constructor
    · rintro ⟨y, hy, y', hy', hp⟩
      exact ⟨y, hy, y', hy', (h y hy.1 y' hy'.1).mp hp⟩
    · rintro ⟨y, hy, y', hy', hp⟩
      exact ⟨y, hy, y', hy', (h y hy.1 y' hy'.1).mpr hp⟩

/-- A partner: the outer data `X, R, Z, S`. -/
structure Partner (A M C : Type) where
  X : Set A
  R : A → M → Prop
  Z : Set C
  S : M → C → Prop

/-- The rectangles `(Arr, Dep)` realized by a partner class `Q` on the middle whole `Y`. -/
def rects (Q : Set (Partner A M C)) (Y : Set M) : Set (Set M × Set M) :=
  {UV | ∃ q ∈ Q, UV = (Arr q.R q.X Y, Dep q.S Y q.Z)}

/-- **B5 (restricted class).** Against a partner class `Q`, two passages agree iff they meet the
same rectangles among those `Q` realizes. -/
theorem agree_class_iff (Q : Set (Partner A M C)) (Y : Set M) (P P' : M → M → Prop) :
    (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) ↔
      ∀ UV ∈ rects Q Y, (MeetsRect P UV.1 UV.2 ↔ MeetsRect P' UV.1 UV.2) := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    rw [← through_iff, ← through_iff]
    exact h q hq
  · intro h q hq
    rw [through_iff, through_iff]
    exact h _ ⟨q, hq, rfl⟩

/-! #### Correspondence with `Research.A008.Partner` -/

/-- The passage as an A008 left side: one reading, separator values `M × M`. -/
def leftSide (P : M → M → Prop) : Unit → M × M → Prop := fun _ p => P p.1 p.2

/-- A partner as an A008 partner on `M × M`: the indicator of its rectangle. -/
def toA008 (Y : Set M) (q : Partner A M C) : M × M → Unit → Prop :=
  fun p _ => p ∈ Arr q.R q.X Y ×ˢ Dep q.S Y q.Z

theorem hits_rect (P : M → M → Prop) (U V : Set M) :
    Research.A008.Partner.Hits (leftSide P) () (U ×ˢ V) ↔ MeetsRect P U V :=
  ⟨fun ⟨p, ⟨h1, h2⟩, hp⟩ => ⟨p.1, h1, p.2, h2, hp⟩,
    fun ⟨y, hy, y', hy', hp⟩ => ⟨(y, y'), ⟨hy, hy'⟩, hp⟩⟩

theorem comp_toA008_iff (P : M → M → Prop) (Y : Set M) (q : Partner A M C) :
    Research.A008.Partner.comp (leftSide P) (toA008 Y q) () () ↔
      Through q.R P q.S q.X Y q.Z := by
  rw [Research.A008.Partner.comp_iff_hits, through_iff]
  exact hits_rect P _ _

/-- Agreement on `Q` is A008's `PEquiv` for the partner class `toA008 Y '' Q`. -/
theorem agree_class_iff_pequiv (Q : Set (Partner A M C)) (Y : Set M) (P P' : M → M → Prop) :
    (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) ↔
      Research.A008.Partner.PEquiv (toA008 Y '' Q) (leftSide P) (leftSide P') := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    funext u v
    apply propext
    cases u; cases v
    rw [comp_toA008_iff, comp_toA008_iff]
    exact h q hq
  · intro h q hq
    rw [← comp_toA008_iff, ← comp_toA008_iff, h _ ⟨q, hq, rfl⟩]

/-- **B5 via A008.** Agreement on `Q` is equality of hitting profiles on A008's test sets of the
partner class (instance of `Research.A008.Partner.pequiv_iff_profileEq`). -/
theorem agree_class_iff_profileEq_A008 (Q : Set (Partner A M C)) (Y : Set M)
    (P P' : M → M → Prop) :
    (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) ↔
      Research.A008.Partner.ProfileEq (Research.A008.Partner.Tests (toA008 Y '' Q))
        (leftSide P) (leftSide P') :=
  (agree_class_iff_pequiv Q Y P P').trans (Research.A008.Partner.pequiv_iff_profileEq _ _ _)

/-- A008's test sets of the partner class are exactly the realized rectangles `Arr ×ˢ Dep`. -/
theorem tests_toA008 (Q : Set (Partner A M C)) (Y : Set M) :
    Research.A008.Partner.Tests (toA008 Y '' Q) =
      (fun UV : Set M × Set M => UV.1 ×ˢ UV.2) '' rects Q Y := by
  ext T
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, _, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (), rfl⟩

end Agreement

end Research.B023.Passage
