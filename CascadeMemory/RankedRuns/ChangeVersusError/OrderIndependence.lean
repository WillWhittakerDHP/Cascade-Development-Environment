import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Which prices make the order of arrival irrelevant

Runs have at least one step. The reports, in the order they arrived, charge each run a finite price, which may depend on
that order in any way. Two orders that give the same prices give the
same ranking. They give the same best runs under every law, and equally the same present states under every law, exactly
when their prices differ by the same amount on every run (`order_irrelevant_tfae`). If a false report has a price that
depends on it and its position, the present is independent of the order under every law exactly when that price does
not depend on the position for any report that some states satisfy and others do not (`present_positionPrice_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W : Type*} {n : ℕ}

/-- The runs of least total cost when the reports received charge the run `h` the price `f h`. -/
def bestUnder (c : Law W n) (f : Run W n → ℕ) : Set (Run W n) :=
  {h | ∀ h', stepCost c h + f h ≤ stepCost c h' + f h'}

theorem exists_law_allowing_two {h h' : Run W (n + 1)} (k : ℕ) (hlt : ∀ t : Fin (n + 2), (t : ℕ) < k → h t = h' t)
    (hge : ∀ t : Fin (n + 2), k ≤ t → h t ≠ h' t) (D : W → ℕ∞) :
    ∃ c : Law W (n + 1), (∀ u, u = h ∨ u = h' → stepCost c u = D (u (Fin.last _))) ∧
      ∀ u, stepCost c u ≠ ⊤ → u = h ∨ u = h' := by
  classical
  have key {h h' u : Run W (n + 1)} (hlt : ∀ t : Fin (n + 2), (t : ℕ) < k → h t = h' t)
      (hge : ∀ t : Fin (n + 2), k ≤ t → h t ≠ h' t) (hl : u (Fin.last _) = h (Fin.last _))
      (hu : ∀ i : Fin (n + 1), u i.castSucc = h i.castSucc ∧ u i.succ = h i.succ ∨
        u i.castSucc = h' i.castSucc ∧ u i.succ = h' i.succ) : u = h := by
    funext t
    induction t using Fin.reverseInduction with
    | last => exact hl
    | cast i ih =>
      rcases hu i with H | H
      · exact H.1
      · have : ¬ k ≤ (i.succ : ℕ) := fun hk => hge _ hk (ih.symm.trans H.2)
        rw [H.1, hlt _ (by simp at this ⊢; omega)]
  refine ⟨fun i w w' => if w = h i.castSucc ∧ w' = h i.succ ∨ w = h' i.castSucc ∧ w' = h' i.succ then
    (if i = Fin.last n then D w' else 0) else ⊤, ?_, fun u hu => ?_⟩
  · rintro u (rfl | rfl) <;> simp [stepCost]
  · have H (i : Fin (n + 1)) := by
      have := (ENat.sum_lt_top.1 (lt_top_iff_ne_top.2 hu)) i (Finset.mem_univ i)
      exact by_contra fun hn => this.ne (if_neg hn)
    rcases H (Fin.last n) with h1 | h1
    · exact .inl (key hlt hge h1.2 H)
    · exact .inr (key (fun t ht => (hlt t ht).symm) (fun t ht => (hge t ht).symm) h1.2 fun i => (H i).symm)

theorem order_irrelevant_tfae (f g : Run W (n + 1) → ℕ) :
    List.TFAE [∀ c, bestUnder c f = bestUnder c g,
      ∀ c, (fun h => h (Fin.last _)) '' bestUnder c f = (fun h => h (Fin.last _)) '' bestUnder c g,
      ∀ h h', f h + g h' = g h + f h'] := by
  tfae_have 1 → 2 := fun H c => by rw [H c]
  tfae_have 3 → 1 := fun H c => by
    ext h
    refine forall_congr' fun h' => ?_
    have := H h h'
    rcases eq_or_ne (stepCost c h') ⊤ with hy | hy
    · simp [hy]
    rcases eq_or_ne (stepCost c h) ⊤ with hx | hx
    · lift stepCost c h' to ℕ using hy with y
      simp only [hx, top_add, top_le_iff]
      norm_cast
      simp
    lift stepCost c h to ℕ using hx with x
    lift stepCost c h' to ℕ using hy with y
    norm_cast
    omega
  tfae_have 2 → 3 := by
    intro H
    have two {h h' : Run W (n + 1)} (k : ℕ) (hlt : ∀ t : Fin (n + 2), (t : ℕ) < k → h t = h' t)
        (hge : ∀ t : Fin (n + 2), k ≤ t → h t ≠ h' t) (hk : k < n + 2) : f h + g h' = g h + f h' := by
      classical
      have hne : h (Fin.last _) ≠ h' (Fin.last _) := hge _ (by simp; omega)
      obtain ⟨c, hc, htop⟩ := exists_law_allowing_two k hlt hge
        fun w => if w = h (Fin.last _) then (f h' : ℕ∞) else f h
      have ch : stepCost c h = f h' := by simp [hc h (.inl rfl)]
      have ch' : stepCost c h' = f h := by simp [hc h' (.inr rfl), hne.symm]
      have hbest (u) (hu : u = h ∨ u = h') : u ∈ bestUnder c f := fun v => by
        by_cases hv : stepCost c v = ⊤
        · simp [hv]
        · rcases hu with rfl | rfl <;> rcases htop v hv with rfl | rfl <;> simp [ch, ch', add_comm]
      have back (u) (hu : u = h ∨ u = h') : u ∈ bestUnder c g := by
        obtain ⟨v, hv, hvu⟩ := (H c).subset ⟨u, hbest u hu, rfl⟩
        have hvt : stepCost c v ≠ ⊤ := fun ht => by
          have := hv h
          rw [ht, ch, top_add, top_le_iff] at this
          norm_cast at this
        rcases hu with rfl | rfl <;> rcases htop v hvt with rfl | rfl
        exacts [hv, absurd hvu.symm hne, absurd hvu hne, hv]
      have h1 := back h (.inl rfl) h'
      have h2 := back h' (.inr rfl) h
      rw [ch, ch'] at h1 h2
      norm_cast at h1 h2
      omega
    have all (m : ℕ) : ∀ k, k + m = n + 2 → ∀ h h' : Run W (n + 1), (∀ t : Fin (n + 2), (t : ℕ) < k → h t = h' t) →
        f h + g h' = g h + f h' := by
      classical
      induction m with
      | zero => intro k hk h h' hh; rw [funext fun t => hh t (by omega), add_comm]
      | succ m ih =>
        intro k hk h h' hh
        have hkn : k < n + 2 := by omega
        by_cases he : h ⟨k, hkn⟩ = h' ⟨k, hkn⟩
        · refine ih (k + 1) (by omega) h h' fun t ht => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
          · exact hh t ht
          · rwa [show t = ⟨k, hkn⟩ from Fin.ext ht]
        · let u : Run W (n + 1) := fun t => if (t : ℕ) ≤ k then h' t else
            if h t = h ⟨k, hkn⟩ then h' ⟨k, hkn⟩ else h ⟨k, hkn⟩
          have h1 := two (h := h) (h' := u) k (fun t ht => by simp [u, ht.le, hh t ht]) (fun t ht => by
            rcases ht.eq_or_lt with ht | ht
            · rw [show t = ⟨k, hkn⟩ from Fin.ext ht.symm]; simpa [u] using he
            · simp only [u, if_neg (not_le.2 ht)]; split_ifs with h2
              · rwa [h2]
              · exact h2) hkn
          have h2 := ih (k + 1) (by omega) u h' fun t ht => by simp [u, Nat.lt_succ_iff.1 ht]
          omega
    exact fun h h' => all (n + 2) 0 (by omega) h h' (by simp)
  tfae_finish

open Classical in
/-- The total price of a list of reports when a false report `ρ` in position `i` costs `p ρ i`. -/
noncomputable def positionPrice (p : Report W n → ℕ → ℕ) (l : List (Report W n)) (h : Run W n) : ℕ :=
  ∑ i : Fin l.length, if h l[i].t ∈ l[i].φ then 0 else p l[i] i

theorem present_positionPrice_iff (p : Report W (n + 1) → ℕ → ℕ) :
    (∀ c l l', l.Perm l' → (fun h => h (Fin.last _)) '' bestUnder c (positionPrice p l) =
        (fun h => h (Fin.last _)) '' bestUnder c (positionPrice p l')) ↔
      ∀ ρ : Report W (n + 1), ρ.φ ≠ ∅ → ρ.φ ≠ Set.univ → ∀ i j, p ρ i = p ρ j := by
  classical
  constructor
  · intro H ρ h0 h1 i j
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 h0
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1
    let L (a b : ℕ) := List.replicate a (⟨0, Set.univ, 0⟩ : Report W (n + 1)) ++ ρ :: List.replicate b ⟨0, Set.univ, 0⟩
    have hL (a b) (h : Run W (n + 1)) : positionPrice p (L a b) h = if h ρ.t ∈ ρ.φ then 0 else p ρ a := by
      rw [positionPrice, Finset.sum_eq_single ⟨a, by simp [L]⟩ (fun k _ hk => ?_) (by simp)]
      · simp [L]
      · have hk' : (k : ℕ) ≠ a := fun h => hk (Fin.ext h)
        have : (L a b)[k] = ⟨0, Set.univ, 0⟩ := by
          have hm : (k : ℕ) < (L a b).length := k.2
          simp only [L, Fin.getElem_fin, List.getElem_append, List.getElem_cons, List.getElem_replicate]
          simp only [List.length_replicate] at *
          split_ifs <;> first | rfl | omega
        simp [this]
    have hP : (L i j).Perm (L j i) := by
      refine List.perm_middle.trans (List.Perm.trans ?_ List.perm_middle.symm)
      simp [add_comm]
    have key := (order_irrelevant_tfae (positionPrice p (L i j)) (positionPrice p (L j i))).out 2 3
    have := key.1 (fun c => H c _ _ hP) (fun _ => x) fun _ => y
    simpa [hL, hx, hy] using this.symm
  · intro H c l l' hl
    have tfae := (order_irrelevant_tfae (positionPrice p l) (positionPrice p l')).out 2 3
    refine tfae.2 (fun h h' => ?_) c
    let q (h : Run W (n + 1)) (ρ : Report W (n + 1)) := if ρ.φ = ∅ ∨ h ρ.t ∈ ρ.φ then 0 else p ρ 0
    let a (l : List (Report W (n + 1))) := ∑ i : Fin l.length, if l[i].φ = ∅ then p l[i] i else 0
    have key (l h) : positionPrice p l h = a l + (l.map (q h)).sum := by
      rw [← Fin.sum_univ_fun_getElem, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [q, Fin.getElem_fin]
      by_cases h0 : l[(i : ℕ)].φ = ∅
      · simp [h0]
      · by_cases hh : h l[(i : ℕ)].t ∈ l[(i : ℕ)].φ
        · simp [h0, hh]
        · simp [h0, hh, H _ h0 (fun hu => hh (hu ▸ trivial)) i 0]
    simp only [key, (hl.map _).sum_eq]
    omega

end Cascade.RankedRuns
