import Mathlib
import Organization.Lift
import CascadeMemory.Withdrawal.Partners.Equivalence
import CascadeMemory.Excursion.Confinement.ConfinedRoutes

/-!
# Composing some-pair facts through a middle whole with passage

Members `A`, `M`, `C`; wholes `X : Set A`, `Y : Set M`, `Z : Set C`; relations `R : A → M → Prop`, `S : M → C → Prop`; a
passage `P : M → M → Prop` inside the middle.  The some-pair lift is `Organization.Lift.Ex`.

* `through_iff`: something gets through iff `P` relates an arrival witness to a departure witness.  This needs neither
  `Ex R X Y` nor `Ex S Y Z` as a premise.
* `uniform_iff`: if `A` and `C` are nonempty, two some-pair facts always compose iff `P y y'` for all `y, y' ∈ Y`, a
  member with itself included.  With the reflexive-transitive closure of `Cascade.Excursion.Confinement.Within Y P` as
  the passage, this says that `Y` is strongly connected by paths that stay in `Y`.  If `A` is empty,
  they compose for every `P` (`uniform_of_isEmpty_left`).
* `through_eq_iff_meet`, `through_eq_iff_ex_compVia`, `arr_inter_dep_eq`: with equality as the passage, something gets
  through iff an arrival witness is a departure witness, which is `Organization.Lift.ex_compVia_iff`.
* `through_iff_ex_compVia_compVia`: getting through is passage and then departure, composed through `Y` twice.
* `prodRel`: for members with states, these theorems hold with the middle type `M × St` and the passage `prodRel P K`.
  If all states are compatible and the middle is `Y ×ˢ Set.univ`, every member of `Y` in every state, that is
  composition of the members (`through_forget_state`).  In general composition that respects states implies composition
  of the members through the projected middle whole (`member_of_state`), and not conversely
  (`Examples.StateLevel.member_level_composes`, `Examples.StateLevel.state_level_fails`).
* `agree_all_iff`: if `A` and `C` are nonempty, two passages give the same verdicts for all partners iff they agree on
  `Y × Y`.  For a class of partners they do iff they meet the same rectangles among those the class realizes
  (`agree_class_iff`).  This is an instance of `Cascade.Withdrawal.Partners.PEquiv` (`agree_class_iff_pequiv`,
  `agree_class_iff_profileEq`).
-/

namespace Cascade.Organization.Lift.Passage

open _root_.Organization.Lift _root_.Organization.Incidence

section Basic

variable {A M C : Type}

/-- Arrival witnesses: members of `Y` reached from `X` by `R`. -/
def Arr (R : A → M → Prop) (X : Set A) (Y : Set M) : Set M := {y | y ∈ Y ∧ ∃ x ∈ X, R x y}

/-- Departure witnesses: members of `Y` that reach `Z` by `S`. -/
def Dep (S : M → C → Prop) (Y : Set M) (Z : Set C) : Set M := {y | y ∈ Y ∧ ∃ z ∈ Z, S y z}

/-- The through-passage fact `Ex (R ; P|_Y ; S) X Z`.  `P` may run outside `Y`;
`Cascade.Excursion.Confinement.Within Y P` keeps it inside. -/
def Through (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ y' ∈ Y, ∃ z ∈ Z, R x y ∧ P y y' ∧ S y' z

theorem arr_nonempty_iff (R : A → M → Prop) (X : Set A) (Y : Set M) :
    (Arr R X Y).Nonempty ↔ Ex R X Y :=
  ⟨fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, h⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h⟩⟩

theorem dep_nonempty_iff (S : M → C → Prop) (Y : Set M) (Z : Set C) :
    (Dep S Y Z).Nonempty ↔ Ex S Y Z :=
  ⟨fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h⟩, fun ⟨y, hy, z, hz, h⟩ => ⟨y, hy, z, hz, h⟩⟩

theorem through_iff (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ Ex P (Arr R X Y) (Dep S Y Z) := by
  constructor
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩
    exact ⟨y, ⟨hy, x, hx, hr⟩, y', ⟨hy', z, hz, hs⟩, hp⟩
  · rintro ⟨y, ⟨hy, x, hx, hr⟩, y', ⟨hy', z, hz, hs⟩, hp⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩

theorem ex_of_through {R : A → M → Prop} {P : M → M → Prop} {S : M → C → Prop}
    {X : Set A} {Y : Set M} {Z : Set C} (h : Through R P S X Y Z) : Ex R X Y ∧ Ex S Y Z := by
  obtain ⟨x, hx, y, hy, y', hy', z, hz, hr, -, hs⟩ := h
  exact ⟨⟨x, hx, y, hy, hr⟩, ⟨y', hy', z, hz, hs⟩⟩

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

theorem uniform_of_isEmpty_left [IsEmpty A] (Y : Set M) (P : M → M → Prop) :
    ∀ (X : Set A) (Z : Set C) (R : A → M → Prop) (S : M → C → Prop),
      Ex R X Y → Ex S Y Z → Through R P S X Y Z :=
  fun _ _ _ _ ⟨x, _⟩ _ => isEmptyElim x

/-! ### Equality as the passage -/

theorem through_eq_iff_meet (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R Eq S X Y Z ↔ (Arr R X Y ∩ Dep S Y Z).Nonempty := by
  rw [through_iff]
  constructor
  · rintro ⟨y, hy, y', hy', rfl⟩
    exact ⟨y, hy, hy'⟩
  · rintro ⟨y, hy, hy'⟩
    exact ⟨y, hy, y, hy', rfl⟩

theorem through_eq_iff_ex_compVia (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R Eq S X Y Z ↔ Ex (compVia R S Y) X Z := by
  constructor
  · rintro ⟨x, hx, y, hy, _, -, z, hz, hr, rfl, hs⟩
    exact ⟨x, hx, z, hz, y, hy, hr, hs⟩
  · rintro ⟨x, hx, z, hz, y, hy, hr, hs⟩
    exact ⟨x, hx, y, hy, y, hy, z, hz, hr, rfl, hs⟩

theorem arr_inter_dep_eq (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Arr R X Y ∩ Dep S Y Z = exImg R X ∩ Y ∩ exImg (conv S) Z := by
  ext y
  simp only [Arr, Dep, exImg, conv, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem through_iff_ex_compVia_compVia (R : A → M → Prop) (P : M → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Through R P S X Y Z ↔ Ex (compVia R (compVia P S Y) Y) X Z := by
  constructor
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩
    exact ⟨x, hx, z, hz, y, hy, hr, y', hy', hp, hs⟩
  · rintro ⟨x, hx, z, hz, y, hy, hr, y', hy', hp, hs⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, hr, hp, hs⟩

/-- A second proof of `Organization.Lift.ex_compVia_iff`, from `through_iff`. -/
example (R : A → M → Prop) (S : M → C → Prop)
    (X : Set A) (Y : Set M) (Z : Set C) :
    Ex (compVia R S Y) X Z ↔ (exImg R X ∩ Y ∩ exImg (conv S) Z).Nonempty := by
  rw [← through_eq_iff_ex_compVia, through_eq_iff_meet, arr_inter_dep_eq]


end Basic

/-! ### States at the interface -/

section States

variable {A M C St : Type}

/-- Passage on members with states: `P` on members and compatibility `K` on states. -/
def prodRel (P : M → M → Prop) (K : St → St → Prop) : M × St → M × St → Prop :=
  fun p q => P p.1 q.1 ∧ K p.2 q.2

/-- Member-level shadows: forget the state. -/
def memberL (R : A → M × St → Prop) : A → M → Prop := fun x y => ∃ s, R x (y, s)
def memberR (S : M × St → C → Prop) : M → C → Prop := fun y z => ∃ s, S (y, s) z

theorem through_forget_state (R : A → M × St → Prop) (P : M → M → Prop)
    (S : M × St → C → Prop) (X : Set A) (Y : Set M) (Z : Set C) :
    Through R (prodRel P (fun _ _ => True)) S X (Y ×ˢ (Set.univ : Set St)) Z ↔
      Through (memberL R) P (memberR S) X Y Z := by
  constructor
  · rintro ⟨x, hx, ⟨y, s⟩, ⟨hy, -⟩, ⟨y', s'⟩, ⟨hy', -⟩, z, hz, hr, ⟨hp, -⟩, hs⟩
    exact ⟨x, hx, y, hy, y', hy', z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩
  · rintro ⟨x, hx, y, hy, y', hy', z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩
    exact ⟨x, hx, (y, s), ⟨hy, trivial⟩, (y', s'), ⟨hy', trivial⟩, z, hz, hr, ⟨hp, trivial⟩, hs⟩

theorem member_of_state (R : A → M × St → Prop) (P : M → M → Prop) (K : St → St → Prop)
    (S : M × St → C → Prop) (X : Set A) (Y : Set (M × St)) (Z : Set C) :
    Through R (prodRel P K) S X Y Z →
      Through (memberL R) P (memberR S) X (Prod.fst '' Y) Z := by
  rintro ⟨x, hx, ⟨y, s⟩, hy, ⟨y', s'⟩, hy', z, hz, hr, ⟨hp, -⟩, hs⟩
  exact ⟨x, hx, y, ⟨_, hy, rfl⟩, y', ⟨_, hy', rfl⟩, z, hz, ⟨s, hr⟩, hp, ⟨s', hs⟩⟩

namespace Examples.StateLevel

/-- Arrival in state `false`. -/
def R : Unit → Unit × Bool → Prop := fun _ p => p.2 = false
/-- Departure from state `true`. -/
def S : Unit × Bool → Unit → Prop := fun p _ => p.2 = true

theorem member_level_composes :
    Through (memberL R) Eq (memberR S) Set.univ Set.univ Set.univ :=
  ⟨(), trivial, (), trivial, (), trivial, (), trivial, ⟨false, rfl⟩, rfl, ⟨true, rfl⟩⟩

theorem state_level_fails :
    ¬ Through R (prodRel Eq Eq) S Set.univ Set.univ Set.univ := by
  rintro ⟨_, -, ⟨_, s⟩, -, ⟨_, s'⟩, -, _, -, hr, ⟨-, hk⟩, hs⟩
  simp only [R, S] at hr hs
  subst hr hs
  exact Bool.false_ne_true hk

end Examples.StateLevel

end States

/-! ### Passages giving the same verdicts -/

section Agreement

variable {A M C : Type}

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

theorem agree_class_iff (Q : Set (Partner A M C)) (Y : Set M) (P P' : M → M → Prop) :
    (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) ↔
      ∀ UV ∈ rects Q Y, (Ex P UV.1 UV.2 ↔ Ex P' UV.1 UV.2) := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    rw [← through_iff, ← through_iff]
    exact h q hq
  · intro h q hq
    rw [through_iff, through_iff]
    exact h _ ⟨q, hq, rfl⟩

/-! #### As equivalence relative to partners, `Cascade.Withdrawal.Partners.PEquiv` -/

/-- The passage as a left side with one reading and separator values `M × M`. -/
def leftSide (P : M → M → Prop) : Unit → M × M → Prop := fun _ p => P p.1 p.2

/-- A partner as a relation on the separator values `M × M`: the indicator of its rectangle. -/
def partnerRel (Y : Set M) (q : Partner A M C) : M × M → Unit → Prop :=
  fun p _ => p ∈ Arr q.R q.X Y ×ˢ Dep q.S Y q.Z

theorem hits_rect (P : M → M → Prop) (U V : Set M) :
    Cascade.Withdrawal.Partners.Hits (leftSide P) () (U ×ˢ V) ↔ Ex P U V :=
  ⟨fun ⟨p, hp, h1, h2⟩ => ⟨p.1, h1, p.2, h2, hp⟩,
    fun ⟨y, hy, y', hy', hp⟩ => ⟨(y, y'), hp, hy, hy'⟩⟩

theorem comp_partnerRel_iff (P : M → M → Prop) (Y : Set M) (q : Partner A M C) :
    Relation.Comp (leftSide P) (partnerRel Y q) () () ↔
      Through q.R P q.S q.X Y q.Z := by
  rw [Cascade.Withdrawal.Partners.comp_iff_hits, through_iff]
  exact hits_rect P _ _

theorem agree_class_iff_pequiv (Q : Set (Partner A M C)) (Y : Set M) (P P' : M → M → Prop) :
    (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) ↔
      Cascade.Withdrawal.Partners.PEquiv (partnerRel Y '' Q) (leftSide P) (leftSide P') := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩
    funext u v
    apply propext
    cases u; cases v
    rw [comp_partnerRel_iff, comp_partnerRel_iff]
    exact h q hq
  · intro h q hq
    rw [← comp_partnerRel_iff, ← comp_partnerRel_iff, h _ ⟨q, hq, rfl⟩]

theorem agree_class_iff_profileEq (Q : Set (Partner A M C)) (Y : Set M)
    (P P' : M → M → Prop) :
    (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) ↔
      Cascade.Withdrawal.Partners.ProfileEq (Cascade.Withdrawal.Partners.Tests (partnerRel Y '' Q))
        (leftSide P) (leftSide P') :=
  (agree_class_iff_pequiv Q Y P P').trans (Cascade.Withdrawal.Partners.pequiv_iff_profileEq _ _ _)

theorem tests_partnerRel (Q : Set (Partner A M C)) (Y : Set M) :
    Cascade.Withdrawal.Partners.Tests (partnerRel Y '' Q) =
      (fun UV : Set M × Set M => UV.1 ×ˢ UV.2) '' rects Q Y := by
  ext T
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, _, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (), rfl⟩

end Agreement

end Cascade.Organization.Lift.Passage
