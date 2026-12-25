import CascadeMemory.Form.Glue.Windows.CompatibleWithoutWhole

/-!
# What each lamp rule contributes

The rules are: (a) finitely many visible lamps are lit, (b) at most one in each row, (c) every row seen in full is
lit.  Dropping (c) changes no projection to finitely many lamps, and under (a) and (b) every reading extends to a
whole, though no countable list of windows determines the wholes.  Under (b) and (c) every reading extends to a whole
too.  Neither (a) on an infinite window nor (c) on a window with a full row is a closed condition.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.CompatibleWithoutWhole

open Filter Topology

theorem finite_projections_eq {I : Inspection} {A : Set (ℕ × ℕ)} (hA : A.Finite) (hAI : A ⊆ window I)
    (y : ℕ × ℕ → Bool) :
    (∃ z, Allowed I z ∧ ∀ x ∈ A, z x = y x) ↔ ∃ z, AllowedLe I z ∧ ∀ x ∈ A, z x = y x := by
  refine ⟨fun ⟨z, hz, h⟩ => ⟨z, ⟨hz.1, hz.2.1⟩, h⟩, fun ⟨z, hz, h⟩ => ?_⟩
  obtain ⟨hw, hall⟩ := allowedLe_whole hz
  obtain ⟨n, hn⟩ := (hA.image Prod.snd).bddAbove
  -- keep the first columns, where all of `A` lies, and light the missing full rows beyond them
  let K : Inspection := ⟨∅, fun _ => n + 1⟩
  obtain ⟨h', hK⟩ := allowed_extend (I := K) ⟨(hall K).1, (hall K).2, by simp [K]⟩ I
  exact ⟨_, h', fun x hx => ((hK x (Or.inr (Nat.lt_succ_of_le (hn ⟨x, hx, rfl⟩)))).trans (hw x (hAI hx))).trans
    (h x hx)⟩

theorem exists_oneLight_extension {I : Inspection} {z : ℕ × ℕ → Bool}
    (hb : ∀ r c c', Visible I (r, c) → Visible I (r, c') → z (r, c) = true → z (r, c') = true → c = c')
    (hc : ∀ r ∈ I.F, ∃ c, z (r, c) = true) :
    ∃ g p, OneLightAt g p ∧ ∀ x ∈ window I, g x = z x := by
  have : ∀ r, ∃ c, ∀ c', Visible I (r, c') → (z (r, c') = true ↔ c' = c) := fun r => by
    by_cases h : ∃ c, Visible I (r, c) ∧ z (r, c) = true
    · obtain ⟨c, hv, hz⟩ := h
      exact ⟨c, fun c' hv' => ⟨fun hz' => hb r c' c hv' hv hz' hz, fun h => h ▸ hz⟩⟩
    · have hr : r ∉ I.F := fun hr => h ((hc r hr).imp fun _ hz => ⟨visible_of_mem_F hr, hz⟩)
      exact ⟨I.ℓ r, fun c' hv => ⟨fun hz => (h ⟨c', hv, hz⟩).elim, fun he =>
        (not_visible_of_le hr le_rfl (he ▸ hv)).elim⟩⟩
  choose p hp using this
  exact ⟨lightAt p, p, oneLightAt_lightAt p, fun x hx => Bool.eq_iff_iff.2
    ((oneLightAt_lightAt p x.1 x.2).trans (hp x.1 x.2 hx).symm)⟩

theorem rules_not_closed (I : Inspection) :
    ((window I).Infinite → ¬ IsClosed {x : window I → Bool | {p | x p = true}.Finite}) ∧
      (I.F.Nonempty → ¬ IsClosed {x : window I → Bool | ∀ r, ∀ hr : r ∈ I.F, ∃ c, x ⟨(r, c), Or.inl hr⟩ = true}) := by
  refine ⟨fun hI h => ?_, fun ⟨r, hr⟩ h => ?_⟩
  · have : Infinite (window I) := hI.to_subtype
    have ht : Tendsto (fun (s : Finset (window I)) p => decide (p ∈ s)) atTop (𝓝 fun _ => true) :=
      tendsto_pi_nhds.2 fun p => tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop {p}] with s hs
        simpa using hs
    have := h.mem_of_tendsto ht (Eventually.of_forall fun s => by simp)
    exact Set.infinite_univ (by simpa using this)
  · have ht : Tendsto (fun (n : ℕ) (p : window I) => decide (p.1.2 = n)) atTop (𝓝 fun _ => false) :=
      tendsto_pi_nhds.2 fun p => tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_gt_atTop p.1.2] with n hn
        simpa using hn.ne
    obtain ⟨c, hc⟩ := h.mem_of_tendsto ht (Eventually.of_forall fun n r hr => ⟨n, by simp⟩) r hr
    simp at hc

theorem allowedLe_all_iff {g : ℕ × ℕ → Bool} :
    (∀ I, AllowedLe I g) ↔ {x | g x = true}.Finite ∧ ∀ r c c', g (r, c) = true → g (r, c') = true → c = c' := by
  refine ⟨fun h => ?_, fun h I => ⟨h.1.subset fun _ hx => hx.2, fun r c c' _ _ => h.2 r c c'⟩⟩
  have h1 : ∀ r c c', g (r, c) = true → g (r, c') = true → c = c' := fun r c c' =>
    (h ⟨{r}, 0⟩).2 r c c' (Or.inl (by simp)) (Or.inl (by simp))
  have : ∀ r, ∃ m, ∀ c, g (r, c) = true → c < m := fun r => by
    by_cases hr : ∃ c, g (r, c) = true
    · exact hr.imp' Nat.succ fun c hc c' hc' => (h1 r c' c hc' hc).trans_lt c.lt_succ_self
    · exact ⟨0, fun c hc => (hr ⟨c, hc⟩).elim⟩
  choose m hm using this
  exact ⟨(h ⟨∅, m⟩).1.subset fun x hx => ⟨Or.inr (hm x.1 x.2 hx), hx⟩, h1⟩

theorem countable_not_determining (W : ℕ → Inspection) :
    ∃ g p, OneLightAt g p ∧ (∀ k, AllowedLe (W k) g) ∧ ¬ ∀ I, AllowedLe I g := by
  refine ⟨_, fun r => ∑ j ∈ Finset.range (r + 1), (W j).ℓ r, oneLightAt_lightAt _, fun k => ?_, fun h => ?_⟩
  · have h := (allowed_iff_eventuallyLE (oneLightAt_lightAt _) (W k)).2 <| by
      filter_upwards [eventually_ge_atTop k] with r hr using by simpa using le_diag W ⟨∅, 0⟩ hr
    exact ⟨h.1, h.2.1⟩
  · refine Set.infinite_univ (((allowedLe_all_iff.1 h).1.image Prod.fst).subset fun r _ => ?_)
    exact ⟨(r, _), (oneLightAt_lightAt _ r _).2 rfl, rfl⟩

end Cascade.Form.Glue.Windows.CompatibleWithoutWhole
