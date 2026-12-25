import CascadeMemory.Form.Glue.Windows.CompatibleWithoutWhole
import CascadeMemory.Form.Glue.Windows.ExposingFamilies

/-!
# How many inspections show that a lamp reading lies in no whole

A family of inspections has a common allowed assignment extending a given allowed reading exactly when its segment
lengths have a common eventual bound on the rows that some member sees in full (`exists_extension_iff`).  When every
row is seen in full by some member, a common assignment exists iff the lengths have a common eventual bound on all
rows (`exists_common_iff_bounded`); without that hypothesis this fails, for the inspections with no full rows
(`Limits.title_criterion_needs_row_cover`).  A sequence of inspections always has a common assignment
(`countable_passes`), although no countable family of windows is cofinal, even one that covers every lamp
(`exhausting_not_cofinal`).  A family is countably covered exactly when the lengths have a common eventual bound on all
rows (`countablyCovered_iff_bounded`).  So the least family that is not countably covered, the least one without a
common assignment and the least one exposing any given allowed reading all have the size of the bounding number, and
the least cofinal family has the size of the dominating number.  With a master switch, a family exposes a reading with
the switch on exactly when it exposes the reading of the lamps.  A chain of windows on countably many points is
countably covered, so no chain of inspections refutes a whole.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.ExposingFamilies

theorem countablyCovered_of_chain {P ι : Type} [Countable P] [Nonempty ι] {U : ι → Set P} {J : Set ι}
    (hJ : IsChain (U · ⊆ U ·) J) : CountablyCovered U J := by
  classical
  -- a member through each point of the union, and a member containing all of these if there is one
  have h : ∀ p, ∃ j, (∃ i ∈ J, p ∈ U i) → j ∈ J ∧ p ∈ U j := fun p => by
    by_cases h : ∃ i ∈ J, p ∈ U i
    · exact h.imp fun _ h _ => h
    · exact ⟨Classical.arbitrary ι, fun h' => (h h').elim⟩
  choose k hk using h
  obtain ⟨m, hm⟩ : ∃ m, (∃ j ∈ J, ⋃ i ∈ J, U i ⊆ U j) → ⋃ i ∈ J, U i ⊆ U m := by
    by_cases h : ∃ j ∈ J, ⋃ i ∈ J, U i ⊆ U j
    · exact ⟨h.choose, fun _ => h.choose_spec.2⟩
    · exact ⟨Classical.arbitrary ι, fun h' => (h h').elim⟩
  obtain ⟨c, hc⟩ := countablyCovered_of_countable (U := U) ((Set.countable_range k).insert m)
  refine ⟨c, fun j hj => ?_⟩
  by_cases h : ∃ p, (∃ i ∈ J, p ∈ U i) ∧ U j ⊆ U (k p)
  · obtain ⟨p, -, h⟩ := h
    exact (hc _ (Or.inr ⟨p, rfl⟩)).imp fun _ => h.trans
  · refine (hc m (Or.inl rfl)).imp fun _ => ((Set.subset_biUnion_of_mem hj).trans (hm ⟨j, hj, ?_⟩)).trans
    refine Set.iUnion₂_subset fun i hi p hp => ?_
    have hp' := hk p ⟨i, hi, hp⟩
    exact (hJ.total hj hp'.1).elim (fun h' => (h ⟨p, ⟨i, hi, hp⟩, h'⟩).elim) fun h' => h' hp'.2

end Cascade.Form.Glue.Windows.ExposingFamilies

namespace Cascade.Form.Glue.Windows.CompatibleWithoutWhole

open Filter Cardinal ExposingFamilies

/-! ## Which families have a common assignment -/

theorem directed_window : Directed (· ⊆ ·) window := fun I I' =>
  ⟨⟨I.F ∪ I'.F, fun r => max (I.ℓ r) (I'.ℓ r)⟩,
    fun _ => Or.imp (Finset.mem_union_left _) lt_max_of_lt_left,
    fun _ => Or.imp (Finset.mem_union_right _) lt_max_of_lt_right⟩

theorem eventuallyLE_of_window_subset {I I' : Inspection} (h : window I ⊆ window I') : I.ℓ ≤ᶠ[atTop] I'.ℓ := by
  filter_upwards [Nat.cofinite_eq_atTop ▸ I'.F.eventually_cofinite_notMem] with r hr
  by_contra! hlt
  exact (h (Or.inr hlt : (r, I'.ℓ r) ∈ window I)).elim hr (lt_irrefl _)

theorem exists_window_superset (I : Inspection) {p : ℕ → ℕ} (h : I.ℓ ≤ᶠ[atTop] p) :
    ∃ n, window I ⊆ window ⟨Finset.range n, p⟩ := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.and (Nat.cofinite_eq_atTop ▸ I.F.eventually_cofinite_notMem))
  refine ⟨n, fun x hx => (lt_or_ge x.1 n).imp Finset.mem_range.2 fun hle => ?_⟩
  exact (hx.resolve_left (hn _ hle).2).trans_le (hn _ hle).1

theorem countablyCovered_iff_bounded {J : Set Inspection} :
    CountablyCovered window J ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun r => ∑ j ∈ Finset.range (r + 1), (c j).ℓ r, fun I hI => ?_⟩
    obtain ⟨n, hn⟩ := hc I hI
    filter_upwards [eventuallyLE_of_window_subset hn, eventually_ge_atTop n] with r h hr
    simpa using h.trans (le_diag c ⟨∅, 0⟩ hr)
  · exact fun ⟨p, hp⟩ => ⟨fun n => ⟨Finset.range n, p⟩, fun I hI => exists_window_superset I (hp I hI)⟩

theorem exists_extension_iff {I₀ : Inspection} {z : ℕ × ℕ → Bool} (hz : Allowed I₀ z) (J : Set Inspection) :
    (∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z x) ∧ ∀ I ∈ J, Allowed I g) ↔
      ∃ p : ℕ → ℕ, ∀ I ∈ J, ∀ᶠ r in atTop, (∃ K ∈ J, r ∈ K.F) → I.ℓ r ≤ p r := by
  constructor
  · rintro ⟨g, -, hg⟩
    have : ∀ r, ∃ c, (∃ K ∈ J, r ∈ K.F) → g (r, c) = true := fun r => by
      by_cases h : ∃ K ∈ J, r ∈ K.F
      · obtain ⟨K, hK, hr⟩ := h
        exact ((hg K hK).2.2 r hr).imp fun _ h _ => h
      · exact ⟨0, fun h' => (h h').elim⟩
    choose p hp using this
    refine ⟨p, fun I hI => ?_⟩
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    refine ((hg I hI).1.image Prod.fst).subset fun r hr => ?_
    obtain ⟨hr, hlt⟩ := Classical.not_imp.1 hr
    exact ⟨(r, p r), ⟨Or.inr (not_le.1 hlt), hp r hr⟩, rfl⟩
  · rintro ⟨p, hp⟩
    let q := fun r => max (I₀.ℓ r) (p r)
    let R : Set ℕ := {r | ∃ K ∈ J, r ∈ K.F}
    refine ⟨fill I₀ z R q, fun x hx => fill_agree hx, fun I hI => ⟨?_, fun r c c' _ _ =>
      fill_atMostOne hz R q r c c', fun r hr => fill_row_lit hz (fun _ => le_max_left _ _) ⟨I, hI, hr⟩⟩⟩
    have hfin := hp I hI
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at hfin
    refine (hz.1.union ((I.F.finite_toSet.union hfin).image fun r => (r, q r))).subset ?_
    rintro ⟨r, c⟩ ⟨hv, hx⟩
    obtain h | ⟨-, hR, hc, -⟩ := fill_true_iff.1 hx
    · exact Or.inl h
    · obtain rfl : c = q r := hc
      exact Or.inr ⟨r, hv.imp id fun hlt h => ((h hR).trans (le_max_right _ _)).not_gt hlt, rfl⟩

theorem countable_passes (W : ℕ → Inspection) (I₀ : Inspection) (z : ℕ × ℕ → Bool) (hz : Allowed I₀ z) :
    ∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z x) ∧ ∀ k, Allowed (W k) g := by
  obtain ⟨p, hp⟩ := countablyCovered_iff_bounded.1 (⟨W, by rintro _ ⟨n, rfl⟩; exact ⟨n, subset_rfl⟩⟩ :
    CountablyCovered window (Set.range W))
  simpa using (exists_extension_iff hz (Set.range W)).2 ⟨p, fun I hI => (hp I hI).mono fun _ h _ => h⟩

theorem exists_common_iff {J : Set Inspection} :
    (∃ g, ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, ∀ᶠ r in atTop, (∃ K ∈ J, r ∈ K.F) → I.ℓ r ≤ p r := by
  rw [← exists_extension_iff (exists_allowed ⟨∅, 0⟩)]
  simp [window, Visible]

theorem exists_common_iff_bounded (J : Set Inspection) (hJ : ∀ r, ∃ I ∈ J, r ∈ I.F) :
    (∃ g, ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p := by
  simp [exists_common_iff, hJ, EventuallyLE]

namespace Limits

theorem rowless_unbounded :
    ¬ ∃ p : ℕ → ℕ, ∀ I ∈ {I : Inspection | I.F = ∅}, I.ℓ ≤ᶠ[atTop] p := by
  rintro ⟨p, hp⟩
  have h := hp ⟨∅, fun r => p r + 1⟩ rfl
  obtain ⟨r, hr⟩ := h.exists
  simp at hr

theorem title_criterion_needs_row_cover :
    ¬ ∀ J : Set Inspection,
      ((∃ g, ∀ I ∈ J, Allowed I g) ↔ ∃ p : ℕ → ℕ, ∀ I ∈ J, I.ℓ ≤ᶠ[atTop] p) := fun h =>
  rowless_unbounded <| (h _).1 <| exists_common_iff.2 ⟨0, fun _ _ => .of_forall fun r ⟨K, hK, hr⟩ => by simp_all⟩

end Limits

theorem exists_common_of_chain {J : Set Inspection} (hJ : IsChain (window · ⊆ window ·) J) :
    ∃ g, ∀ I ∈ J, Allowed I g :=
  have : Nonempty Inspection := ⟨⟨∅, 0⟩⟩
  let ⟨p, hp⟩ := countablyCovered_iff_bounded.1 (countablyCovered_of_chain hJ)
  ⟨lightAt p, fun I hI => (allowed_iff_eventuallyLE (oneLightAt_lightAt p) I).2 (hp I hI)⟩

theorem switchOn_extension_iff {I₀ : Inspection} {z : Option (ℕ × ℕ) → Bool} (hon : z none = true)
    (J : Set Inspection) :
    (∃ G : Option (ℕ × ℕ) → Bool, (∀ o ∈ windowS I₀, G o = z o) ∧ ∀ I ∈ J, AllowedS I G) ↔
      ∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z (some x)) ∧ ∀ I ∈ J, Allowed I g := by
  constructor
  · rintro ⟨G, hG, hJ⟩
    have hon' : G none = true := (hG none trivial).trans hon
    exact ⟨fun x => G (some x), fun x hx => hG (some x) hx, fun I hI =>
      ((hJ I hI).resolve_left fun h => by simp [hon'] at h).2⟩
  · rintro ⟨g, hg, hJ⟩
    refine ⟨fun o => o.elim true g, ?_, fun I hI => Or.inr ⟨rfl, hJ I hI⟩⟩
    rintro (_ | x) hx
    · exact hon.symm
    · exact hg x hx

/-! ## The least sizes -/

/-- The bounding number `𝔟`: the least size of a set of functions `ℕ → ℕ` without a common eventual bound. -/
noncomputable def bounding : WithTop Cardinal :=
  leastSize fun B : Set (ℕ → ℕ) => ¬ ∃ p : ℕ → ℕ, ∀ f ∈ B, f ≤ᶠ[atTop] p

/-- The dominating number `𝔡`: the least size of a set of functions `ℕ → ℕ` in which every function has an eventual
bound. -/
noncomputable def dominating : WithTop Cardinal :=
  leastSize fun D : Set (ℕ → ℕ) => ∀ f : ℕ → ℕ, ∃ p ∈ D, f ≤ᶠ[atTop] p

theorem leastSize_le_of_image {α β : Type} {C : Set α → Prop} {D : Set β → Prop}
    (h : ∀ J, C J → ∃ J', D J' ∧ #J' ≤ #J) : leastSize D ≤ leastSize C :=
  le_iInf₂ fun J hJ => let ⟨J', hD, hle⟩ := h J hJ
    (iInf₂_le J' hD).trans (WithTop.coe_le_coe.2 hle)

theorem aleph0_lt_of_unbounded {B : Set (ℕ → ℕ)} (hB : ¬ ∃ p : ℕ → ℕ, ∀ f ∈ B, f ≤ᶠ[atTop] p) : ℵ₀ < #B := by
  have : Nonempty Inspection := ⟨⟨∅, 0⟩⟩
  refine not_le.1 fun h => hB ?_
  obtain ⟨p, hp⟩ := countablyCovered_iff_bounded.1 (countablyCovered_of_countable (U := window)
    ((le_aleph0_iff_set_countable.1 h).image (Inspection.mk ∅)))
  exact ⟨p, fun f hf => hp _ ⟨f, hf, rfl⟩⟩

theorem unbounded_of_dominating {D : Set (ℕ → ℕ)} (hD : ∀ f : ℕ → ℕ, ∃ p ∈ D, f ≤ᶠ[atTop] p) :
    ¬ ∃ p : ℕ → ℕ, ∀ f ∈ D, f ≤ᶠ[atTop] p := fun ⟨p, hp⟩ => by
  obtain ⟨q, hq, h⟩ := hD fun r => p r + 1
  obtain ⟨r, h, h'⟩ := (h.and (hp q hq)).exists
  exact absurd (h.trans h') (by simp)

theorem bounding_dominating_le :
    ((ℵ₁ : Cardinal) : WithTop Cardinal) ≤ bounding ∧ bounding ≤ dominating ∧ dominating ≤ (𝔠 : Cardinal) := by
  refine ⟨le_iInf₂ fun B hB => WithTop.coe_le_coe.2 ?_, leastSize_anti fun _ => unbounded_of_dominating, ?_⟩
  · rw [← succ_aleph0, Order.succ_le_iff]
    exact aleph0_lt_of_unbounded hB
  · exact (iInf₂_le Set.univ fun f => ⟨f, trivial, EventuallyLE.refl _ _⟩).trans (by simp)

theorem least_sizes {I₀ : Inspection} {z : ℕ × ℕ → Bool} (hz : Allowed I₀ z) :
    leastSize (¬ CountablyCovered window ·) = bounding ∧
      leastSize (fun J => ¬ ∃ g, ∀ I ∈ J, Allowed I g) = bounding ∧
      leastSize (fun J => ¬ ∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z x) ∧ ∀ I ∈ J, Allowed I g) = bounding := by
  have h1 : bounding ≤ leastSize (¬ CountablyCovered window ·) := leastSize_le_of_image fun J hJ =>
    ⟨Inspection.ℓ '' J, by simpa [countablyCovered_iff_bounded] using hJ, mk_image_le⟩
  have h2 := leastSize_anti (C := fun J => ¬ ∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z x) ∧ ∀ I ∈ J, Allowed I g)
    (D := (¬ CountablyCovered window ·)) fun J hJ hc => hJ <| (exists_extension_iff hz J).2 <|
      (countablyCovered_iff_bounded.1 hc).imp fun p hp I hI => (hp I hI).mono fun _ h _ => h
  have h3 := leastSize_anti (C := fun J => ¬ ∃ g, ∀ I ∈ J, Allowed I g)
    (D := fun J => ¬ ∃ g : ℕ × ℕ → Bool, (∀ x ∈ window I₀, g x = z x) ∧ ∀ I ∈ J, Allowed I g)
    fun J hJ ⟨g, hg⟩ => hJ ⟨g, hg.2⟩
  have h4 : leastSize (fun J => ¬ ∃ g, ∀ I ∈ J, Allowed I g) ≤ bounding := leastSize_le_of_image fun B hB => by
    -- distribute the full rows over the members of the infinite set `B`
    have : Infinite B := infinite_iff.2 (aleph0_lt_of_unbounded hB).le
    have hs := Function.invFun_surjective (Infinite.natEmbedding B).injective
    refine ⟨Set.range fun f : B => ⟨{Function.invFun (Infinite.natEmbedding B) f}, f⟩, ?_, mk_range_le⟩
    rw [exists_common_iff_bounded _ fun r => by
      obtain ⟨f, hf⟩ := hs r
      exact ⟨_, ⟨f, rfl⟩, by simp [hf]⟩]
    simpa using hB
  exact ⟨(h2.trans (h3.trans h4)).antisymm h1, h4.antisymm (h1.trans (h2.trans h3)),
    (h3.trans h4).antisymm (h1.trans h2)⟩

theorem least_exposing_size_switchOn {I₀ : Inspection} {z : Option (ℕ × ℕ) → Bool} (hon : z none = true)
    (hz : Allowed I₀ fun x => z (some x)) :
    leastSize (fun J => ¬ ∃ G : Option (ℕ × ℕ) → Bool, (∀ o ∈ windowS I₀, G o = z o) ∧ ∀ I ∈ J, AllowedS I G) =
      bounding := by
  simpa only [switchOn_extension_iff hon] using (least_sizes hz).2.2

theorem least_cofinal_size : leastSize (Cofinal window) = dominating := by
  refine le_antisymm (leastSize_le_of_image fun D hD => ?_) (leastSize_le_of_image fun J hJ => ?_)
  · refine ⟨Set.range fun a : ℕ × D => ⟨Finset.range a.1, a.2⟩, fun I => ?_, mk_range_le.trans ?_⟩
    · obtain ⟨p, hp, h⟩ := hD I.ℓ
      exact (exists_window_superset I h).elim fun n hn => ⟨_, ⟨(n, ⟨p, hp⟩), rfl⟩, hn⟩
    · simpa using (aleph0_mul_eq (aleph0_lt_of_unbounded (unbounded_of_dominating hD)).le).le
  · exact ⟨Inspection.ℓ '' J, fun f => (hJ ⟨∅, f⟩).elim fun I hI =>
      ⟨_, ⟨I, hI.1, rfl⟩, eventuallyLE_of_window_subset hI.2⟩, mk_image_le⟩

end Cascade.Form.Glue.Windows.CompatibleWithoutWhole

namespace Cascade.Form.Glue.Windows.ExposingFamilies

open Cofinality CompatibleWithoutWhole

theorem exhausting_not_cofinal :
    ∃ c : ℕ → Inspection, Monotone (window ∘ c) ∧ (⋃ n, window (c n)) = Set.univ ∧ ¬ CountablyCofinal window := by
  refine ⟨fun n => ⟨Finset.range (n + 1), fun _ => n⟩, fun n m h x hx => ?_, Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.2 ⟨x.1, Or.inl (by simp)⟩, fun ⟨c, hc⟩ => ?_⟩
  · exact hx.imp (fun h' => by simp at h' ⊢; omega) fun h' => lt_of_lt_of_le h' h
  · obtain ⟨g, -, hg⟩ := countable_passes c (c 0) _ (exists_allowed (c 0))
    exact no_whole ⟨g, fun I => (hc I).elim fun n h => allowed_restrict h (hg n)⟩

end Cascade.Form.Glue.Windows.ExposingFamilies
