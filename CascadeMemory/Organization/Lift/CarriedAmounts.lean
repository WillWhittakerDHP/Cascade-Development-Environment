import Cascade.Observation
import CascadeMemory.Organization.Lift.Passage

/-!
# When a transfer is a passage together with a change of state

A transfer relates members with states, such as the amount carried, to members with states.  The types of the members
outside the middle are nonempty.

* A transfer gives the verdicts of a passage between members together with one law for the states exactly when, inside
  the middle whole, any transition of states made on one pair of members can be made on every pair that has a transfer
  (`exists_prodRel_iff`).  For transfer within capacities this says that the capacity is the same for every pair of
  members of the middle (`withinCapacity_iff_const`).
* If the members of the middle occur in all states, with some passage among them, composing member by member is enough
  for states exactly when the law relates every state to every state (`state_of_member_iff`).
* Two capacities can allow a transfer of a positive amount between the same pairs and differ on the amount 2
  (`same_passage_different_transfer`).
* Transfers of the amounts in `D` tell a capacity known to be in `Γ` exactly when between any two capacities in `Γ` some
  amount in `D` is above the smaller and not above the larger (`capacity_told_iff`).  So the amounts up to `K` tell it
  exactly when at most one capacity in `Γ` is `K` or more (`capacity_told_upTo_iff`): what exceeds all amounts tried is
  known only from elsewhere.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.Passage

variable {A M C St : Type}

theorem state_of_member_iff [Nonempty A] [Nonempty C] {P : M → M → Prop} {K : St → St → Prop} {Y : Set M}
    (hP : ∃ y ∈ Y, ∃ y' ∈ Y, P y y') :
    (∀ (X : Set A) (Z : Set C) (R : A → M × St → Prop) (S : M × St → C → Prop),
        Through (memberL R) P (memberR S) X Y Z → Through R (prodRel P K) S X (Y ×ˢ Set.univ) Z) ↔
      ∀ s s', K s s' := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨c⟩ := ‹Nonempty C›
  obtain ⟨y, hy, y', hy', p⟩ := hP
  refine ⟨fun h s s' => ?_, fun h X Z R S => ?_⟩
  · exact ((through_point (A := A) (C := C) (prodRel P K) (Y := Y ×ˢ Set.univ) (y := (y, s)) (y' := (y', s'))
      ⟨hy, trivial⟩ ⟨hy', trivial⟩).1 (h _ _ _ _ ⟨a, trivial, y, hy, y', hy', c, trivial, ⟨s, rfl⟩, p, s', rfl⟩)).2
  · obtain rfl : K = fun _ _ => True := by ext; simp [h]
    exact (through_forget_state R P S X Y Z).2

theorem exists_prodRel_iff [Nonempty A] [Nonempty C] {T : M × St → M × St → Prop} {Y : Set (M × St)} :
    (∃ P K, ∀ (X : Set A) (Z : Set C) (R : A → M × St → Prop) (S : M × St → C → Prop),
        Through R T S X Y Z ↔ Through R (prodRel P K) S X Y Z) ↔
      ∀ p ∈ Y, ∀ q ∈ Y, (∃ s s', (p.1, s) ∈ Y ∧ (q.1, s') ∈ Y ∧ T (p.1, s) (q.1, s')) →
        (∃ m m', (m, p.2) ∈ Y ∧ (m', q.2) ∈ Y ∧ T (m, p.2) (m', q.2)) → T p q := by
  simp_rw [agree_all_iff]
  constructor
  · rintro ⟨P, K, h⟩ p hp q hq ⟨s, s', h1, h2, t⟩ ⟨m, m', h3, h4, t'⟩
    exact (h p hp q hq).2 ⟨((h _ h1 _ h2).1 t).1, ((h _ h3 _ h4).1 t').2⟩
  · exact fun h => ⟨fun m m' => ∃ s s', (m, s) ∈ Y ∧ (m', s') ∈ Y ∧ T (m, s) (m', s'),
      fun s s' => ∃ m m', (m, s) ∈ Y ∧ (m', s') ∈ Y ∧ T (m, s) (m', s'), fun p hp q hq =>
      ⟨fun t => ⟨⟨_, _, hp, hq, t⟩, _, _, hp, hq, t⟩, fun t => h p hp q hq t.1 t.2⟩⟩

/-- Transfer of a whole amount, unchanged, between two members when it is within the capacity of the pair.  An amount
divided over several pairs is not modelled. -/
def withinCapacity {Q : Type} [LE Q] (c : M → M → Q) : M × Q → M × Q → Prop :=
  fun p q => q.2 = p.2 ∧ p.2 ≤ c p.1 q.1

theorem withinCapacity_iff_const {Q : Type} [PartialOrder Q] [Nonempty A] [Nonempty C] {c : M → M → Q} {Y : Set M} :
    (∃ P K, ∀ (X : Set A) (Z : Set C) (R : A → M × Q → Prop) (S : M × Q → C → Prop),
        Through R (withinCapacity c) S X (Y ×ˢ Set.univ) Z ↔ Through R (prodRel P K) S X (Y ×ˢ Set.univ) Z) ↔
      ∀ m ∈ Y, ∀ m' ∈ Y, ∀ n ∈ Y, ∀ n' ∈ Y, c m m' = c n n' := by
  rw [exists_prodRel_iff]
  constructor
  · intro h
    have le : ∀ m ∈ Y, ∀ m' ∈ Y, ∀ n ∈ Y, ∀ n' ∈ Y, c m m' ≤ c n n' := fun m hm m' hm' n hn n' hn' =>
      (h (n, c m m') ⟨hn, trivial⟩ (n', c m m') ⟨hn', trivial⟩
        ⟨c n n', c n n', ⟨hn, trivial⟩, ⟨hn', trivial⟩, rfl, le_rfl⟩
        ⟨m, m', ⟨hm, trivial⟩, ⟨hm', trivial⟩, rfl, le_rfl⟩).2
    exact fun m hm m' hm' n hn n' hn' => (le m hm m' hm' n hn n' hn').antisymm (le n hn n' hn' m hm m' hm')
  · rintro h p hp q hq - ⟨m, m', hm, hm', e, l⟩
    exact ⟨e, l.trans_eq (h m hm.1 m' hm'.1 p.1 hp.1 q.1 hq.1)⟩

open Observation (Resolves) in
theorem capacity_told_iff {Q : Type} [LinearOrder Q] (Γ D : Set Q) :
    Resolves Γ (fun c (s : D) => withinCapacity (fun _ _ : Unit => c) ((), s.1) ((), s.1)) id ↔
      ∀ c ∈ Γ, ∀ c' ∈ Γ, c < c' → ∃ s ∈ D, c < s ∧ s ≤ c' := by
  simp only [Resolves, withinCapacity, true_and, id, funext_iff, eq_iff_iff]
  constructor
  · intro h c hc c' hc' l
    by_contra hn
    push Not at hn
    exact l.ne (h c hc c' hc' fun s =>
      ⟨fun hs => hs.trans l.le, fun hs => le_of_not_gt fun hl => (hn _ s.2 hl).not_ge hs⟩)
  · intro h c hc c' hc' e
    rcases lt_trichotomy c c' with l | l | l
    · obtain ⟨s, hs, h1, h2⟩ := h c hc c' hc' l
      exact absurd ((e ⟨s, hs⟩).2 h2) h1.not_ge
    · exact l
    · obtain ⟨s, hs, h1, h2⟩ := h c' hc' c hc l
      exact absurd ((e ⟨s, hs⟩).1 h2) h1.not_ge

open Observation (Resolves) in
theorem capacity_told_upTo_iff (Γ : Set ℕ) (K : ℕ) :
    Resolves Γ (fun c (s : Set.Iic K) => withinCapacity (fun _ _ : Unit => c) ((), s.1) ((), s.1)) id ↔
      ∀ c ∈ Γ, ∀ c' ∈ Γ, K ≤ c → K ≤ c' → c = c' := by
  rw [capacity_told_iff]
  constructor
  · intro h c hc c' hc' l l'
    rcases lt_trichotomy c c' with e | e | e
    · obtain ⟨s, hs, h1, -⟩ := h c hc c' hc' e
      exact absurd (h1.trans_le hs) l.not_gt
    · exact e
    · obtain ⟨s, hs, h1, -⟩ := h c' hc' c hc e
      exact absurd (h1.trans_le hs) l'.not_gt
  · intro h c hc c' hc' l
    refine ⟨c + 1, ?_, Nat.lt_succ_self c, l⟩
    by_contra hn
    have : K ≤ c := by simpa [Nat.lt_succ_iff] using hn
    exact l.ne (h c hc c' hc' this (this.trans l.le))

theorem same_passage_different_transfer :
    let T (k : ℕ) : Unit × ℕ → Unit × ℕ → Prop := withinCapacity fun _ _ => k
    (∀ m m', (∃ s s', 0 < s ∧ T 1 (m, s) (m', s')) ↔ ∃ s s', 0 < s ∧ T 2 (m, s) (m', s')) ∧
      ¬ T 1 ((), 2) ((), 2) ∧ T 2 ((), 2) ((), 2) :=
  ⟨fun _ _ => iff_of_true ⟨1, 1, one_pos, rfl, le_rfl⟩ ⟨1, 1, one_pos, rfl, one_le_two⟩,
    fun h => absurd h.2 (by decide), rfl, le_rfl⟩

end Cascade.Organization.Lift.Passage
