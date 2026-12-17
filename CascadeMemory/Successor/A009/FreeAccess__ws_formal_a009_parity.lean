import A009.Settle

namespace A009.FreeAccess

open A009.Settle Inquiry.Resolution

variable {X Y ι O : Type}

theorem settlesAt_full_cell (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ) (Γ : Set X) (x : X), σ.Within A n → settlesAt R t σ Γ x →
      ∃ y, ∀ x' ∈ Γ, (∀ i ∈ A, t i x' = t i x) → R x' y
  | .stop y, _, _, _, _, h => ⟨y, fun x' hx' _ => h x' hx'⟩
  | .ask _ _, 0, _, _, hw, _ => hw.elim
  | .ask i k, n + 1, Γ, x, ⟨hiA, hk⟩, h => by
      obtain ⟨y, hy⟩ := settlesAt_full_cell R t A (k (t i x)) n _ x (hk _) h
      exact ⟨y, fun x' hx' hag => hy x' ⟨hx', hag i hiA⟩ hag⟩

theorem settleable_readAll [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (L : List ι), (∀ i ∈ L, i ∈ A) → ∀ (Γ : Set X),
      (∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ L, t i x' = t i x) → R x' y) →
      Settleable R t A L.length Γ
  | [], _, Γ, h => by
      rw [List.length_nil, settleable_zero_iff, mem_mentionSome_iff]
      rcases Γ.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact ⟨Classical.arbitrary Y, fun x hx => by rw [he] at hx; exact hx.elim⟩
      · obtain ⟨y, hy⟩ := h x hx
        exact ⟨y, fun x' hx' => hy x' hx' (fun i hi => (List.not_mem_nil hi).elim)⟩
  | i :: L, hL, Γ, h => by
      rw [List.length_cons, settleable_succ_iff]
      right
      refine ⟨i, hL i List.mem_cons_self, fun o => ?_⟩
      apply settleable_readAll R t A L (fun j hj => hL j (List.mem_cons_of_mem _ hj))
      rintro x ⟨hx, hxo⟩
      obtain ⟨y, hy⟩ := h x hx
      refine ⟨y, fun x' ⟨hx', hx'o⟩ hag => hy x' hx' ?_⟩
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [hx'o, hxo]
      · exact hag j hj

theorem settleable_of_pointSettleable [Nonempty Y] [DecidableEq ι] (R : X → Y → Prop)
    (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) :
    PointSettleable R t (↑A : Set ι) n Γ → Settleable R t (↑A : Set ι) A.card Γ := by
  intro h
  rw [← Finset.length_toList]
  apply settleable_readAll R t (↑A : Set ι) A.toList (fun i hi => Finset.mem_coe.2
    (Finset.mem_toList.1 hi))
  intro x hx
  obtain ⟨σ, hw, hs⟩ := h x hx
  obtain ⟨y, hy⟩ := settlesAt_full_cell R t (↑A : Set ι) σ n Γ x hw hs
  exact ⟨y, fun x' hx' hag => hy x' hx' (fun i hi =>
    hag i (Finset.mem_toList.2 (Finset.mem_coe.1 hi)))⟩

theorem pointSettleable_iff_settleable_card [Nonempty Y] [DecidableEq ι] (R : X → Y → Prop)
    (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) (hn : A.card ≤ n) :
    PointSettleable R t (↑A : Set ι) n Γ ↔ Settleable R t (↑A : Set ι) n Γ :=
  ⟨fun h => settleable_mono R t subset_rfl hn subset_rfl
      (settleable_of_pointSettleable R t A n Γ h),
    settleable_pointSettleable R t _ n Γ⟩

end A009.FreeAccess
