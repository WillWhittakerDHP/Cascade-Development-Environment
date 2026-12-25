import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Which histories of reports give the same best runs after every further report

If the subject has more than one possible state, two lists of dated reports, under two laws, have the same best runs
after every further list of reports iff their rankings of runs differ by one finite constant (`bestSeq_append_iff`).
The same present attribution after every further list can need less: with one step and free change, a report about time
`0` with a finite price never changes it (`presentSeq_free_cons`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

variable {W : Type*} {n : ℕ}

private lemma sum_pen_top (φ : Fin (n + 1) → Set W) (h : Run W n) [Decidable (∀ t, h t ∈ φ t)] :
    ((List.ofFn fun t => (⟨t, φ t, ⊤⟩ : Report W n)).map (pen · h)).sum = if ∀ t, h t ∈ φ t then 0 else ⊤ := by
  rw [List.map_ofFn, List.sum_ofFn]
  split_ifs with H
  · exact Finset.sum_eq_zero fun t _ => by simp [pen, H t]
  · push Not at H
    obtain ⟨t, ht⟩ := H
    exact top_le_iff.1 ((by simp [pen, ht] : (⊤ : ℕ∞) ≤ _).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ t)))

theorem bestSeq_append_iff [Nontrivial W] (c c' : Law W n) (l l' : List (Report W n)) :
    (∀ s, bestSeq c (l ++ s) = bestSeq c' (l' ++ s)) ↔
      ∃ k : ℕ, (∀ h, rankSeq c l h = rankSeq c' l' h + k) ∨ ∀ h, rankSeq c' l' h = rankSeq c l h + k := by
  classical
  have app (c : Law W n) (l s h) : rankSeq c (l ++ s) h = rankSeq c l h + (s.map (pen · h)).sum := by
    simp [rankSeq, add_assoc]
  simp only [bestSeq, app, Set.ext_iff, Set.mem_ofPred_eq]
  generalize rankSeq c l = R
  generalize rankSeq c' l' = R'
  constructor
  · intro H
    have feas (R R' : Run W n → ℕ∞) (H : ∀ (s : List (Report W n)) h,
        (∀ h', R h + (s.map (pen · h)).sum ≤ R h' + (s.map (pen · h')).sum) ↔
          ∀ h', R' h + (s.map (pen · h)).sum ≤ R' h' + (s.map (pen · h')).sum) (u) (hu : R u < ⊤) : R' u < ⊤ := by
      by_contra hu'
      obtain ⟨v, hv⟩ := exists_ne u
      have := (H (List.ofFn fun t => ⟨t, {u t}, ⊤⟩) v).2 (fun h' => by
        rw [sum_pen_top fun t => {u t}, sum_pen_top fun t => {u t}]
        by_cases e : h' = u
        · rw [e, not_lt_top_iff.1 hu', top_add]; exact le_top
        · simp [← funext_iff, e]) u
      rw [sum_pen_top fun t => {u t}, sum_pen_top fun t => {u t}] at this
      simp [← funext_iff, hv, hu.ne] at this
    have hF (u) : R u < ⊤ ↔ R' u < ⊤ := ⟨feas R R' H u, feas R' R (fun s h => (H s h).symm) u⟩
    have pair (N : ℕ) : ∀ u v, hammingDist u v = N → R u < ⊤ → R v < ⊤ → R u + R' v = R' u + R v := by
      induction N using Nat.strong_induction_on with
      | _ N ih =>
      intro u v hN hu hv
      by_cases hw : ∃ w, (∀ t, w t ∈ ({u t, v t} : Set W)) ∧ w ≠ u ∧ w ≠ v ∧ R w < ⊤
      · obtain ⟨w, hw, hwu, hwv, hwf⟩ := hw
        have lt (a b w : Run W n) (hw : ∀ t, w t = a t ∨ w t = b t) (h : w ≠ b) :
            hammingDist a w < hammingDist a b := by
          obtain ⟨t, ht⟩ := Function.ne_iff.1 h
          refine Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩
          · have := hw i; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            intro e; simp_all
          · have := @hs t (by simpa using fun e => ht (by have := hw t; simp_all))
            have := hw t; simp_all
        have h1 := ih _ (hN ▸ lt u v w hw hwv) u w rfl hu hwf
        have h2 := ih _ (by
          rw [← hN, hammingDist_comm u v, hammingDist_comm w v]; exact lt v u w (fun t => (hw t).symm) hwu)
          w v rfl hwf hv
        have f1 := (hF u).1 hu
        have f2 := (hF v).1 hv
        have f3 := (hF w).1 hwf
        generalize R u = a at *; generalize R v = b at *; generalize R w = d at *
        generalize R' u = a' at *; generalize R' v = b' at *; generalize R' w = d' at *
        clear ih hw hF H
        enat_to_nat; omega
      · by_cases huv : u = v
        · rw [huv, add_comm]
        obtain ⟨t, ht⟩ := Function.ne_iff.1 huv
        push Not at hw
        let s (x y : ℕ) : List (Report W n) :=
          (List.ofFn fun t => ⟨t, {u t, v t}, ⊤⟩) ++ [⟨t, {u t}ᶜ, x⟩, ⟨t, {v t}ᶜ, y⟩]
        have su (x y : ℕ) : ((s x y).map (pen · u)).sum = x := by
          rw [List.map_append, List.sum_append, sum_pen_top fun t => {u t, v t}]; simp [pen, ht]
        have sv (x y : ℕ) : ((s x y).map (pen · v)).sum = y := by
          rw [List.map_append, List.sum_append, sum_pen_top fun t => {u t, v t}]; simp [pen, Ne.symm ht]
        have so (x y : ℕ) (w) (h1 : w ≠ u) (h2 : w ≠ v) : R w + ((s x y).map (pen · w)).sum = ⊤ ∧
            R' w + ((s x y).map (pen · w)).sum = ⊤ := by
          by_cases h : ∀ t, w t ∈ ({u t, v t} : Set W)
          · have := hw w h h1 h2
            rw [top_le_iff.1 this, not_lt_top_iff.1 fun h => ((hF w).2 h).not_ge this]; simp
          · rw [List.map_append, List.sum_append, sum_pen_top fun t => {u t, v t}, if_neg h]; simp
        obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hu.ne
        obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hv.ne
        obtain ⟨a', ha'⟩ := ENat.ne_top_iff_exists.1 ((hF u).1 hu).ne
        obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.1 ((hF v).1 hv).ne
        have h1 := (H (s b a) u).1 (fun h' => by
          by_cases e : h' = u
          · rw [e]
          by_cases e' : h' = v
          · rw [e', su, sv, ← ha, ← hb, add_comm]
          · rw [(so b a h' e e').1]; exact le_top) v
        have h2 := (H (s b a) v).1 (fun h' => by
          by_cases e : h' = u
          · rw [e, su, sv, ← ha, ← hb, add_comm]
          by_cases e' : h' = v
          · rw [e']
          · rw [(so b a h' e e').1]; exact le_top) u
        rw [su, sv, ← ha', ← hb'] at h1 h2
        rw [← ha, ← hb, ← ha', ← hb']
        norm_cast at *; omega
    by_cases h0 : ∃ u, R u < ⊤
    · obtain ⟨u, hu⟩ := h0
      obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hu.ne
      obtain ⟨a', ha'⟩ := ENat.ne_top_iff_exists.1 ((hF u).1 hu).ne
      have cases (h) : R h = ⊤ ∧ R' h = ⊤ ∨ ∃ b b' : ℕ, R h = b ∧ R' h = b' ∧ a + b' = a' + b := by
        by_cases hh : R h < ⊤
        · have := pair _ u h rfl hu hh
          obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hh.ne
          obtain ⟨b', hb'⟩ := ENat.ne_top_iff_exists.1 ((hF h).1 hh).ne
          rw [← ha, ← ha', ← hb, ← hb'] at this
          exact .inr ⟨b, b', hb.symm, hb'.symm, by exact_mod_cast this⟩
        · exact .inl ⟨not_lt_top_iff.1 hh, not_lt_top_iff.1 fun h' => hh ((hF h).2 h')⟩
      rcases le_total a' a with h | h
      · refine ⟨a - a', .inl fun h => ?_⟩
        rcases cases h with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩ <;> rw [h1, h2]
        · simp
        · norm_cast; omega
      · refine ⟨a' - a, .inr fun h => ?_⟩
        rcases cases h with ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩ <;> rw [h1, h2]
        · simp
        · norm_cast; omega
    · push Not at h0
      refine ⟨0, .inl fun h => ?_⟩
      rw [top_le_iff.1 (h0 h), not_lt_top_iff.1 fun h' => ((hF h).2 h').not_ge (h0 h)]; simp
  · rintro ⟨k, h | h⟩ s u <;>
      simp only [h, add_right_comm _ (k : ℕ∞), ENat.add_le_add_iff_right (ENat.natCast_ne_top k)]

theorem presentSeq_append_of_rankSeq {c c' : Law W n} {l l' : List (Report W n)} {k : ℕ}
    (hk : ∀ h, rankSeq c l h = rankSeq c' l' h + k) (s : List (Report W n)) :
    presentSeq c (l ++ s) = presentSeq c' (l' ++ s) := by
  have key (h : Run W n) : rankSeq c (l ++ s) h = rankSeq c' (l' ++ s) h + k := by
    have := hk h
    simp only [rankSeq, List.map_append, List.sum_append, ← add_assoc] at this ⊢
    rw [this, add_right_comm]
  simp only [presentSeq, bestSeq, key, ENat.add_le_add_iff_right (ENat.natCast_ne_top k)]

theorem presentSeq_append_iff_of_one_time [Nontrivial W] (c c' : Law W 0) (l l' : List (Report W 0)) :
    (∀ s, presentSeq c (l ++ s) = presentSeq c' (l' ++ s)) ↔
      ∃ k : ℕ, (∀ h, rankSeq c l h = rankSeq c' l' h + k) ∨ ∀ h, rankSeq c' l' h = rankSeq c l h + k := by
  have hi : Function.Injective fun h : Run W 0 => h (Fin.last 0) := fun h h' e => funext fun i => by
    obtain rfl : i = Fin.last 0 := by omega
    exact e
  exact (forall_congr' fun s => hi.image_injective.eq_iff).trans (bestSeq_append_iff c c' l l')

theorem presentSeq_free_cons (φ : Set W) (e : ℕ) (s : List (Report W 1)) :
    presentSeq (0 : Law W 1) (⟨0, φ, e⟩ :: s) = presentSeq 0 s := by
  classical
  obtain ⟨A, B, hs⟩ : ∃ A B : W → ℕ∞, ∀ h : Run W 1, (s.map (pen · h)).sum = A (h 0) + B (h 1) := by
    induction s with
    | nil => exact ⟨0, 0, by simp⟩
    | cons ρ s ih =>
      obtain ⟨A, B, h⟩ := ih
      obtain ⟨t, ψ, x⟩ := ρ
      fin_cases t
      · exact ⟨fun w => (if w ∈ ψ then 0 else x) + A w, B, fun u => by
          rw [List.map_cons, List.sum_cons, h]; simp [pen, add_assoc]⟩
      · exact ⟨A, fun w => (if w ∈ ψ then 0 else x) + B w, fun u => by
          rw [List.map_cons, List.sum_cons, h]; simp [pen, add_left_comm]⟩
  have key (A : W → ℕ∞) (b : W) : (∃ u : Run W 1, (∀ v : Run W 1, A (u 0) + B (u 1) ≤ A (v 0) + B (v 1)) ∧ u 1 = b) ↔
      (∀ a, A a = ⊤) ∨ ∀ b', B b ≤ B b' := by
    constructor
    · rintro ⟨u, hu, rfl⟩
      by_contra! H
      obtain ⟨⟨a, ha⟩, b', hb⟩ := H
      have h1 := hu ![u 0, b']
      have h2 := hu ![a, b']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h3 : A (u 0) ≠ ⊤ := fun h => by
        rw [h, top_add, top_le_iff] at h2
        exact (ENat.add_lt_top.2 ⟨ha.lt_top, hb.trans_le le_top⟩).ne h2
      exact hb.not_ge ((ENat.add_le_add_iff_left h3).1 h1)
    · intro H
      have : Nonempty W := ⟨b⟩
      obtain ⟨a, ha⟩ := ciInf_mem A
      refine ⟨![a, b], fun v => ?_, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases H with H | H
      · simp [H]
      · exact add_le_add (ha ▸ iInf_le A _) (H _)
  ext b
  have h1 := key A b
  have h2 := key (fun w => (if w ∈ φ then 0 else (e : ℕ∞)) + A w) b
  have h3 : (∀ a, (if a ∈ φ then 0 else (e : ℕ∞)) + A a = ⊤) ↔ ∀ a, A a = ⊤ :=
    forall_congr' fun a => by split_ifs <;> simp
  rw [h3, ← h1] at h2
  simp only [presentSeq, bestSeq, rankSeq, List.map_cons, List.sum_cons, hs]
  simpa [stepCost, pen, add_assoc] using h2

end Cascade.RankedRuns
