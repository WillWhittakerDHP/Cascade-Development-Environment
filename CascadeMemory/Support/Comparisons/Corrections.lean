import CascadeMemory.Support.Comparisons.Menus
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# Comparisons that change what the premises say

Let an act `t` leave the content `ret t`, and let the warranting contents form an upper set.  Then the acts that keep
the answer warranted can be any family that respects the order of contents (`exists_lift_eq_iff`), and a result at one
act bears on another only when their contents are comparable (`determined_lift_iff`).  Contents of different
assignments of values to all premises are never comparable, so any family of assignments occurs
(`exists_lift_assignment_eq`), and a menu determines only the assignments on it (`determined_all_iff`).

For the retained sets that meet a set `B` of sources, the destructive deletions are those containing `B`
(`destructive_meeting_iff`), and comparing two such families on bounded deletions is comparing survival depth
(`agree_delMenu_meeting_iff`).
-/

set_option autoImplicit false

namespace Cascade.Support.Comparisons

section Content

variable {T X : Type} [Preorder X] {ret : T → X}

theorem exists_lift_eq_iff {F : Set T} :
    (∃ U, IsUpperSet U ∧ lift ret U = F) ↔ ∀ s ∈ F, ∀ t, ret s ≤ ret t → t ∈ F := by
  constructor
  · rintro ⟨U, hU, rfl⟩ s hs t h
    exact hU h hs
  · refine fun h => ⟨upperClosure (ret '' F), (upperClosure _).upper,
      Set.ext fun t => ⟨?_, fun ht => ⟨_, ⟨t, ht, rfl⟩, le_rfl⟩⟩⟩
    rintro ⟨_, ⟨s, hs, rfl⟩, hle⟩
    exact h s hs t hle

theorem determined_lift_iff {P N : Set T} (h : ∀ p ∈ P, ∀ n ∈ N, ¬ ret p ≤ ret n) (t : T) :
    (∀ U V, IsUpperSet U → IsUpperSet V → Fits P N (lift ret U) → Fits P N (lift ret V) →
      (t ∈ lift ret U ↔ t ∈ lift ret V)) ↔ (∃ p ∈ P, ret p ≤ ret t) ∨ ∃ n ∈ N, ret t ≤ ret n := by
  have := determined_iff (P := ret '' P) (N := ret '' N) (by simpa using h) (ret t)
  simpa [Determined, Fits, lift] using this

end Content

theorem exists_lift_assignment_eq {C V : Type} (F : Set (C → V)) :
    ∃ U : Set (Set (C × V)), IsUpperSet U ∧ lift (fun v => {x | v x.1 = x.2}) U = F :=
  exists_lift_eq_iff.2 fun s hs t h => (funext fun c => (h (rfl : s (c, s c).1 = _)).symm : s = t) ▸ hs

theorem determined_all_iff {X : Type} {P N : Set X} (h : Disjoint P N) (K₀ : X) :
    (∀ U V, Fits P N U → Fits P N V → (K₀ ∈ U ↔ K₀ ∈ V)) ↔ K₀ ∈ P ∪ N := by
  constructor
  · intro H
    have := H P Nᶜ ⟨subset_rfl, fun _ hn hp => Set.disjoint_left.1 h hp hn⟩
      ⟨fun _ hp hn => Set.disjoint_left.1 h hp hn, fun _ hn hc => hc hn⟩
    by_contra hn
    exact hn (.inl (this.2 fun hN => hn (.inr hN)))
  · rintro (hK | hK) U V hU hV
    · exact iff_of_true (hU.1 hK) (hV.1 hK)
    · exact iff_of_false (hU.2 _ hK) (hV.2 _ hK)

section Blocking

variable {S : Type} [Fintype S] [DecidableEq S]

theorem destructive_meeting_iff {B Y : Finset S} : Destructive {K | (K ∩ B).Nonempty} Y ↔ B ⊆ Y := by
  rw [Destructive, Set.mem_setOf_eq, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
    disjoint_comm, ← le_compl_iff_disjoint_right, compl_compl]

theorem agree_delMenu_meeting_iff {h : ℕ} {A B : Finset S} :
    Agree (delMenu h) {K | (K ∩ A).Nonempty} {K | (K ∩ B).Nonempty} ↔ Withdrawal.SurvivalDepth.SameAtDepth h A B := by
  simp only [agree_delMenu_iff, destructive_meeting_iff, Withdrawal.SurvivalDepth.SameAtDepth]

end Blocking

end Cascade.Support.Comparisons
