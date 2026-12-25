import CascadeMemory.Withdrawal.Records.ExactRecords

/-!
# Correcting up to `k` named grounds

Grounds are named by `ι`; correcting the grounds in `I` replaces them by those of `B`, `I.piecewise B l`.  When `k` is
less than the number of grounds, two families answer alike after every correction of at most `k` grounds and every
withdrawal exactly when they have the same minimal sets each time `k` grounds are removed (`corrections_iff`).  Once all
grounds but one can be corrected, the grounds themselves must be kept (`eq_of_corrections`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Grounds

open Finset

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem survives_piecewise (I : Finset ι) (B l : ι → Finset (Fin d)) (S : Finset (Fin d)) :
    survives (univ.image (I.piecewise B l)) S ↔ (∃ i ∈ I, Disjoint (B i) S) ∨ survives (Iᶜ.image l) S := by
  simp only [survives, mem_image, mem_univ, true_and, exists_exists_eq_and, mem_compl, exists_exists_and_eq_and]
  constructor
  · rintro ⟨i, h⟩
    by_cases hi : i ∈ I
    exacts [.inl ⟨i, hi, by simpa [hi] using h⟩, .inr ⟨i, hi, by simpa [hi] using h⟩]
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩) <;> exact ⟨i, by simpa [hi] using h⟩

theorem corrections_iff {k : ℕ} (hk : k < Fintype.card ι) (l l' : ι → Finset (Fin d)) :
    (∀ I : Finset ι, I.card ≤ k → ∀ B S,
        survives (univ.image (I.piecewise B l)) S ↔ survives (univ.image (I.piecewise B l')) S) ↔
      ∀ J : Finset ι, J.card = k → minimals (Jᶜ.image l) = minimals (Jᶜ.image l') := by
  simp only [survives_piecewise, ← survives_iff_minimals_eq]
  constructor
  · intro h J hJ S
    obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
    · obtain ⟨i, hi⟩ : Jᶜ.Nonempty := by rw [← card_pos, card_compl]; omega
      exact iff_of_true ⟨_, mem_image_of_mem l hi, disjoint_empty_right _⟩
        ⟨_, mem_image_of_mem l' hi, disjoint_empty_right _⟩
    · have hB : ¬ ∃ i ∈ J, Disjoint (univ : Finset (Fin d)) S := fun ⟨_, _, h⟩ => disjoint_left.1 h (mem_univ x) hx
      simpa only [hB, false_or] using h J hJ.le (fun _ => univ) S
  · have key {l l' : ι → Finset (Fin d)} (h : ∀ J : Finset ι, J.card = k → ∀ S,
        survives (Jᶜ.image l) S ↔ survives (Jᶜ.image l') S) {I : Finset ι} (hI : I.card ≤ k) {S}
        (hs : survives (Iᶜ.image l) S) : survives (Iᶜ.image l') S := by
      obtain ⟨_, hA, hd⟩ := hs
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hA
      obtain ⟨J, hIJ, hJ, hJk⟩ := exists_subsuperset_card_eq (s := I) (t := {i}ᶜ) (n := k)
        (by simpa using mem_compl.1 hi) hI (by rw [card_compl, card_singleton]; omega)
      have hiJ : i ∈ Jᶜ := mem_compl.2 fun h => by simpa using hJ h
      obtain ⟨A, hA, hd⟩ := (h J hJk S).1 ⟨_, mem_image_of_mem l hiJ, hd⟩
      exact ⟨A, image_subset_image (compl_subset_compl.2 hIJ) hA, hd⟩
    exact fun h I hI B S => or_congr_right ⟨key h hI, key (fun J hJ S => (h J hJ S).symm) hI⟩

theorem eq_of_corrections {k : ℕ} (hk : Fintype.card ι ≤ k + 1) {l l' : ι → Finset (Fin d)}
    (h : ∀ I : Finset ι, I.card ≤ k → ∀ B S,
      survives (univ.image (I.piecewise B l)) S ↔ survives (univ.image (I.piecewise B l')) S) : l = l' := by
  have key {l l' : ι → Finset (Fin d)} (h : ∀ I : Finset ι, I.card ≤ k → ∀ B S,
      survives (univ.image (I.piecewise B l)) S ↔ survives (univ.image (I.piecewise B l')) S) (i : ι) : l' i ⊆ l i := by
    have hi := (h {i}ᶜ (by rw [card_compl, card_singleton]; omega) (fun _ => univ) (univ \ l i)).1
      ((survives_piecewise ..).2 (.inr ⟨l i, by simp, disjoint_sdiff⟩))
    obtain ⟨_, _, hd⟩ | ⟨A, hA, hd⟩ := (survives_piecewise ..).1 hi
    · rw [← top_eq_univ, top_disjoint, bot_eq_empty, top_eq_univ, sdiff_eq_empty_iff_subset] at hd
      exact (subset_univ _).trans hd
    · obtain rfl : A = l' i := by simpa using hA
      exact fun x hx => by_contra fun hn => disjoint_left.1 hd hx (by simpa using hn)
  exact funext fun i => (key (fun I hI B S => (h I hI B S).symm) i).antisymm (key h i)

end Cascade.Withdrawal.Grounds
