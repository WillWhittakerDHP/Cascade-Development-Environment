import CascadeMemory.Choice.Transversal.JointObservationModels

/-!
# Which joint observations are readings taken in some order

A joint observation reports on each finite set of tests as a whole.  Over some space of states it is what reading each
set in some order reports, each single test being read once and tests in larger sets possibly repeated, exactly when it
is constant for the empty set and, on every nonempty set, determines what one of its own tests reports alone
(`exists_readInOrder_iff`).  When the states have to be the situations themselves, that is, for `ReadInOrder id`, the
condition is still necessary but no longer sufficient (`togetherOnly_not_readInOrder`).  The joint observation `jam` is
read in no order over any states (`jam_not_readInOrder`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal.Redescription

variable {X ι P S : Type}

/-- With `f x` the state in which the tests find the situation `x`, some readings, effects and orders give each finite
set `J` of tests the cells of `o J`.  The order of `J` lists exactly the members of `J`, possibly with repetitions, and
a single test is read once. -/
def ReadInOrder (f : X → S) (o : Finset ι → X → P) : Prop :=
  ∃ (O : Type) (r : ι → S → O) (e : ι → S → S) (ord : Finset ι → List ι), (∀ i, ord {i} = [i]) ∧
    (∀ J i, i ∈ ord J ↔ i ∈ J) ∧ ∀ J x y, readSeq r e (ord J) (f x) = readSeq r e (ord J) (f y) ↔ o J x = o J y

theorem exists_readInOrder_iff (o : Finset ι → X → P) :
    (∃ (S : Type) (f : X → S), ReadInOrder f o) ↔
      (∀ x y, o ∅ x = o ∅ y) ∧ ∀ J, J.Nonempty → ∃ i ∈ J, ∀ x y, o J x = o J y → o {i} x = o {i} y := by
  classical
  constructor
  · rintro ⟨S, f, O, r, e, ord, h1, hm, h⟩
    obtain ⟨h0, hp⟩ := (exists_readSeq_iff o ord).1 ⟨S, O, f, r, e, h⟩
    refine ⟨h0 ∅ (List.eq_nil_iff_forall_not_mem.2 fun i hi => by simpa using (hm _ _).1 hi), fun J ⟨j, hj⟩ => ?_⟩
    cases hJ : ord J with
    | nil => simpa [hJ] using (hm J j).2 hj
    | cons i l => exact ⟨i, (hm J i).1 (by simp [hJ]), hp _ _ (by simp [h1, hJ])⟩
  · rintro ⟨h0, h⟩
    -- in a set of two or more the first test is repeated once more than the set has members,
    -- so that no such order extends another
    have hex (J : Finset ι) : ∃ l : List ι, (J.card ≤ 1 → l = J.toList) ∧ (1 < J.card → ∃ i ∈ J,
        (∀ x y, o J x = o J y → o {i} x = o {i} y) ∧ l = List.replicate (J.card + 1) i ++ (J.erase i).toList) := by
      obtain hJ | hJ := le_or_gt J.card 1
      · exact ⟨_, fun _ => rfl, fun h => by omega⟩
      · obtain ⟨i, hi, hio⟩ := h J (Finset.card_pos.1 (by omega))
        exact ⟨_, fun h => by omega, fun _ => ⟨i, hi, hio, rfl⟩⟩
    choose ord h1 h2 using hex
    have hm (J : Finset ι) (i : ι) : i ∈ ord J ↔ i ∈ J := by
      obtain hJ | hJ := le_or_gt J.card 1
      · simp [h1 J hJ]
      · obtain ⟨j, hj, -, hl⟩ := h2 J hJ
        by_cases hi : i = j <;> simp_all
    have hrun (J : Finset ι) (i : ι) (hi : i ∈ J) (hJ : 1 < J.card) (t : List ι) :
        (List.replicate (J.card + 1) i ++ ((J.erase i).toList ++ t)).takeWhile (· = i) =
          List.replicate (J.card + 1) i := by
      rw [List.takeWhile_append_of_pos (by simp)]
      cases hl : (J.erase i).toList with
      | nil => have := congrArg List.length hl; simp [hi] at this; omega
      | cons a l =>
        simp [(Finset.mem_erase.1 (Finset.mem_toList.1 (hl ▸ List.mem_cons_self : a ∈ (J.erase i).toList))).1]
    obtain ⟨S, O, f, r, e, hr⟩ := (exists_readSeq_iff o ord).2 ⟨fun J hJ => by
      obtain rfl : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa [hJ] using (hm J i).2 hi
      exact h0, fun J K hJK x y => by
      obtain ⟨t, ht⟩ := hJK
      obtain hK | hK := le_or_gt K.card 1 <;> obtain hJ | hJ := le_or_gt J.card 1
      · have hsub : J ⊆ K := fun i hi => (hm K i).1 (ht ▸ List.mem_append_left _ ((hm J i).2 hi))
        obtain rfl | hne := J.eq_empty_or_nonempty
        · exact fun _ => h0 x y
        · rw [Finset.eq_of_subset_of_card_le hsub (hK.trans (Finset.card_pos.2 hne))]; exact id
      · have := congrArg List.length ht
        obtain ⟨i, hi, -, hl⟩ := h2 J hJ
        simp [hl, h1 K hK] at this; omega
      · obtain ⟨k, hk, hko, hl⟩ := h2 K hK
        obtain rfl | ⟨i, rfl⟩ : J = ∅ ∨ ∃ i, J = {i} := by
          rwa [← Finset.card_eq_zero, ← Finset.card_eq_one, ← Nat.le_one_iff_eq_zero_or_eq_one]
        · exact fun _ => h0 x y
        · obtain rfl : i = k := by simpa [h1 _ hJ, hl, List.replicate_succ] using congrArg List.head? ht
          exact hko x y
      · obtain ⟨k, hk, -, hl⟩ := h2 K hK
        obtain ⟨i, hi, -, hl'⟩ := h2 J hJ
        rw [hl, hl', List.append_assoc] at ht
        obtain rfl : i = k := by simpa [List.replicate_succ] using congrArg List.head? ht
        have hc := congrArg (List.takeWhile (· = i)) ht
        rw [hrun J i hi hJ, ← List.append_nil (K.erase i).toList, hrun K i hk hK] at hc
        have hc : J.card = K.card := by simpa using congrArg List.length hc
        have ht0 : t = [] := by
          have := congrArg List.length ht
          simp [hi, hk, hc] at this; exact this
        have : ord J = ord K := by rw [hl, hl', ← ht, ht0, List.append_nil]
        rw [show J = K from Finset.ext fun j => by rw [← hm J, ← hm K, this]]; exact id⟩
    exact ⟨S, f, O, r, e, ord, fun i => by simp [h1 {i}], hm, hr⟩

theorem togetherOnly_not_readInOrder :
    let o (J : Finset Bool) (x : Bool) := decide (J = Finset.univ) && x
    (∃ (S : Type) (f : Bool → S), ReadInOrder f o) ∧ ¬ ReadInOrder (id : Bool → Bool) o := by
  intro o
  have h1 (i x y : Bool) : o {i} x = o {i} y := by revert i x y; decide
  refine ⟨(exists_readInOrder_iff o).2 ⟨by decide, fun J ⟨i, hi⟩ => ⟨i, hi, fun x y _ => h1 i x y⟩⟩, ?_⟩
  rintro ⟨O, r, e, ord, hs, -, h⟩
  have hr (i x y : Bool) : r i x = r i y := by simpa [hs, readSeq_nil, readSeq_cons] using (h {i} x y).2 (h1 i x y)
  have := (h Finset.univ false true).1 ((readSeq_eq_iff r e _ _ _).2 fun _ _ => hr _ _ _)
  simp [o] at this

theorem jam_not_readInOrder :
    ¬ ∃ (S : Type) (f : Bool → S), ReadInOrder f fun J : Finset Bool => jam ↑J := by
  rw [exists_readInOrder_iff]
  rintro ⟨-, h⟩
  obtain ⟨i, -, hi⟩ := h {false, true} (by simp)
  have := hi false true (by simp [jam_both])
  simp [jam_single] at this

end Cascade.Choice.Transversal.Redescription
