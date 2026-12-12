import Mathlib

/-!
# Grounds and withdrawal (B051, Setting A)

Sources are `Fin d`. A family `G` of dependency sets ("grounds") determines the
survival predicate `survives G S := ∃ A ∈ G, Disjoint A S`: some ground avoids
every withdrawn source in `S`.
-/

namespace WithdrawalRecords.Grounds

open Finset

variable {d : ℕ}

/-- `F_G(S)`: some ground of `G` uses no source of `S`. -/
def survives (G : Finset (Finset (Fin d))) (S : Finset (Fin d)) : Prop :=
  ∃ A ∈ G, Disjoint A S

instance (G : Finset (Finset (Fin d))) (S : Finset (Fin d)) : Decidable (survives G S) := by
  unfold survives; infer_instance

lemma disjoint_compl_iff (T S : Finset (Fin d)) : Disjoint (univ \ T) S ↔ S ⊆ T := by
  constructor
  · intro h x hx
    by_contra hT
    exact Finset.disjoint_left.mp h (by simp [hT]) hx
  · intro h
    rw [Finset.disjoint_left]
    intro x hx hS
    simp at hx
    exact hx (h hS)

/-! ## A1 -/

/-- A1(i): `F_G` is antitone in the withdrawn set. -/
theorem survives_antitone (G : Finset (Finset (Fin d))) {S T : Finset (Fin d)} (hST : S ⊆ T)
    (h : survives G T) : survives G S := by
  obtain ⟨A, hA, hd⟩ := h
  exact ⟨A, hA, hd.mono_right hST⟩

/-- The canonical family of an antitone predicate: complements of the sets it accepts. -/
def canonical (F : Finset (Fin d) → Prop) [DecidablePred F] : Finset (Finset (Fin d)) :=
  (univ.filter F).image (fun S => univ \ S)

/-- A1(ii): every antitone predicate is `F_G` for `G` = complements of accepted sets. -/
theorem antitone_eq_survives (F : Finset (Fin d) → Prop) [DecidablePred F]
    (hF : ∀ S T, S ⊆ T → F T → F S) (S : Finset (Fin d)) :
    F S ↔ survives (canonical F) S := by
  constructor
  · intro h
    exact ⟨univ \ S, by simp [canonical]; exact ⟨S, h, rfl⟩, (disjoint_compl_iff S S).2 le_rfl⟩
  · rintro ⟨A, hA, hd⟩
    simp only [canonical, mem_image, mem_filter, mem_univ, true_and] at hA
    obtain ⟨T, hT, rfl⟩ := hA
    exact hF S T ((disjoint_compl_iff T S).1 hd) hT

/-! ## A2 -/

/-- The family realizing rank-`h` answers `W`: complements of members of `W` and of
all `(h-1)`-sets. -/
def realize (h : ℕ) (W : Finset (Finset (Fin d))) : Finset (Finset (Fin d)) :=
  W.image (fun S => univ \ S) ∪ (powersetCard (h - 1) univ).image (fun T => univ \ T)

lemma survives_realize_iff (h : ℕ) (W : Finset (Finset (Fin d))) (S : Finset (Fin d)) :
    survives (realize h W) S ↔ (∃ T ∈ W, S ⊆ T) ∨ (∃ T : Finset (Fin d), T.card = h - 1 ∧ S ⊆ T) := by
  simp only [survives, realize, mem_union, mem_image, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨A, (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩), hd⟩
    · exact Or.inl ⟨T, hT, (disjoint_compl_iff T S).1 hd⟩
    · exact Or.inr ⟨T, hT, (disjoint_compl_iff T S).1 hd⟩
  · rintro (⟨T, hT, hS⟩ | ⟨T, hT, hS⟩)
    · exact ⟨_, Or.inl ⟨T, hT, rfl⟩, (disjoint_compl_iff T S).2 hS⟩
    · exact ⟨_, Or.inr ⟨T, hT, rfl⟩, (disjoint_compl_iff T S).2 hS⟩

/-- A2(i): the realizing family survives every loss of fewer than `h` sources. -/
theorem realize_survives_small {h : ℕ} (hd : h ≤ d) (W : Finset (Finset (Fin d)))
    (T : Finset (Fin d)) (hT : T.card < h) : survives (realize h W) T := by
  rw [survives_realize_iff]
  right
  obtain ⟨U, hTU, hU⟩ := Finset.exists_superset_card_eq (n := h - 1) (s := T) (by omega)
    (by simp; omega)
  exact ⟨U, hU, hTU⟩

/-- A2(ii): on `h`-sets, the realizing family answers exactly `W`. -/
theorem realize_rank_eq {h : ℕ} (h1 : 1 ≤ h) {W : Finset (Finset (Fin d))}
    (hW : W ⊆ powersetCard h univ) (S : Finset (Fin d)) (hS : S.card = h) :
    survives (realize h W) S ↔ S ∈ W := by
  rw [survives_realize_iff]
  constructor
  · rintro (⟨T, hT, hST⟩ | ⟨T, hT, hST⟩)
    · have hTc : T.card = h := (mem_powersetCard.1 (hW hT)).2
      have : S = T := Finset.eq_of_subset_of_card_le hST (by omega)
      exact this ▸ hT
    · have := Finset.card_le_card hST
      omega
  · intro hSW
    exact Or.inl ⟨S, hSW, le_rfl⟩

/-- Families that survive every loss of fewer than `h` sources. -/
def ResilientBelow (h : ℕ) (G : Finset (Finset (Fin d))) : Prop :=
  ∀ T : Finset (Fin d), T.card < h → survives G T

/-- A2 corollary: any record from which the rank-`h` answers can be read, even only on
families resilient below `h`, has at least `2 ^ (d choose h)` states. -/
theorem record_card_ge {h : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) {σ : Type*} [Fintype σ]
    (r : Finset (Finset (Fin d)) → σ) (ans : σ → Finset (Fin d) → Prop)
    (hans : ∀ G, ResilientBelow h G → ∀ S : Finset (Fin d), S.card = h →
      (ans (r G) S ↔ survives G S)) :
    2 ^ (d.choose h) ≤ Fintype.card σ := by
  have hcard : ((powersetCard h (univ : Finset (Fin d))).powerset).card = 2 ^ (d.choose h) := by
    simp [card_powerset, card_powersetCard]
  rw [← hcard, ← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun W => r (realize h W))
  · intro W _; simp
  · intro W hW W' hW' heq
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hW hW'
    simp only at heq
    have key : ∀ S, S.card = h → (S ∈ W ↔ S ∈ W') := by
      intro S hS
      rw [← realize_rank_eq h1 hW S hS, ← realize_rank_eq h1 hW' S hS,
        ← hans _ (fun T hT => realize_survives_small hd W T hT) S hS,
        ← hans _ (fun T hT => realize_survives_small hd W' T hT) S hS, heq]
    ext S
    constructor
    · intro hS
      exact (key S (mem_powersetCard.1 (hW hS)).2).1 hS
    · intro hS
      exact (key S (mem_powersetCard.1 (hW' hS)).2).2 hS

/-! ## A3 -/

/-- A3: withdrawing source `j` (dropping every ground that uses it) is exactly
`F_{G'}(S) = F_G(insert j S)`. -/
theorem survives_withdraw (G : Finset (Finset (Fin d))) (j : Fin d) (S : Finset (Fin d)) :
    survives (G.filter (fun A => j ∉ A)) S ↔ survives G (insert j S) := by
  simp only [survives, mem_filter, disjoint_insert_right]
  constructor
  · rintro ⟨A, ⟨hA, hj⟩, hd⟩; exact ⟨A, hA, hj, hd⟩
  · rintro ⟨A, hA, hj, hd⟩; exact ⟨A, ⟨hA, hj⟩, hd⟩

/-- A3, horizon: after one withdrawal, rank `≤ h - 1` questions are rank `≤ h`
questions about the original family (`h ≥ 1`). -/
theorem withdraw_horizon (j : Fin d) (S : Finset (Fin d)) {h : ℕ} (hS : S.card ≤ h - 1)
    (h1 : 1 ≤ h) : (insert j S).card ≤ h :=
  (card_insert_le j S).trans (by omega)

/-! ## A4 -/

/-- Inclusion-minimal members. -/
def minimals (G : Finset (Finset (Fin d))) : Finset (Finset (Fin d)) :=
  G.filter (fun A => ∀ B ∈ G, B ⊆ A → B = A)

lemma exists_minimal_sub (G : Finset (Finset (Fin d))) {A : Finset (Fin d)} (hA : A ∈ G) :
    ∃ B ∈ minimals G, B ⊆ A := by
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image (G.filter (· ⊆ A)) Finset.card ⟨A, by simp [hA]⟩
  rw [mem_filter] at hB
  refine ⟨B, ?_, hB.2⟩
  rw [minimals, mem_filter]
  refine ⟨hB.1, fun C hC hCB => ?_⟩
  exact Finset.eq_of_subset_of_card_le hCB (hmin C (by simp [hC, hCB.trans hB.2]))

/-- A4(i): the minimal grounds determine `F_G`. -/
theorem survives_minimals (G : Finset (Finset (Fin d))) (S : Finset (Fin d)) :
    survives (minimals G) S ↔ survives G S := by
  constructor
  · rintro ⟨A, hA, hd⟩; exact ⟨A, (mem_filter.1 hA).1, hd⟩
  · rintro ⟨A, hA, hd⟩
    obtain ⟨B, hB, hBA⟩ := exists_minimal_sub G hA
    exact ⟨B, hB, hd.mono_left hBA⟩

/-- Survival for an indexed (list) family of grounds. -/
def survivesL (l : List (Finset (Fin d))) (S : Finset (Fin d)) : Prop :=
  survives l.toFinset S

instance (l : List (Finset (Fin d))) (S : Finset (Fin d)) : Decidable (survivesL l S) := by
  unfold survivesL; infer_instance

/-- The two indexed families of the counterexample (d = 3, a = 0, b = 1, c = 2). -/
def G1 : List (Finset (Fin 3)) := [{0}, {0, 1}]
def G2 : List (Finset (Fin 3)) := [{0}]

theorem G1_G2_same_minimals : minimals G1.toFinset = minimals G2.toFinset := by decide

theorem G1_corrected : survivesL (G1.set 0 {2}) {2} := by decide

theorem G2_corrected : ¬ survivesL (G2.set 0 {2}) {2} := by decide

/-- A4(ii): correcting ground #0 to `{c}` is not a function of the minimal sets. -/
theorem correction_not_function_of_minimals :
    ¬ ∃ corr : Finset (Finset (Fin 3)) → Finset (Fin 3) → Prop,
      ∀ l : List (Finset (Fin 3)), ∀ S, (survivesL (l.set 0 {2}) S ↔ corr (minimals l.toFinset) S) := by
  rintro ⟨corr, hcorr⟩
  have h1 := (hcorr G1 {2}).1 G1_corrected
  rw [G1_G2_same_minimals, ← hcorr G2 {2}] at h1
  exact G2_corrected h1

end WithdrawalRecords.Grounds
