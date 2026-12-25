import CascadeMemory.Choice.Transversal.Compactness
import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Withdrawal.Core
import Mathlib.Order.DirSupClosed

/-!
# Finite reasons for membership and for failure

For an upward-closed family `U` of sets, membership is finitely witnessed (`Compact U`) exactly when `U` is
inaccessible by directed unions (`compact_iff_dirSupInacc`), and failure is finitely witnessed (`Compact (blocker U)`:
when `S` is not a member, finitely many elements outside `S` already meet every member) exactly when `U` is closed
under intersections of nonempty codirected families (`compact_blocker_iff`). Both hold exactly when one finite set
decides membership (`compact_and_compact_blocker_iff`), and exactly when finitely many finite sets generate `U`
(`compact_and_compact_blocker_iff_generated`). So a monotone operator on sets preserves the unions of nonempty
directed families and the intersections of nonempty codirected ones exactly when each point of its value has finitely
many finite sets, one of which the argument must contain (`preserves_directed_and_codirected_iff`).

Each of the two properties passes from one step of a monotone operator `F` to one fixed point.  If a step has finite
reasons for membership, so has the least set that contains `A` and is closed under `F` (`compact_reach`).  If a step has
finite reasons for failure, so has the greatest set inside `D` that `F` keeps (`compact_blocker_stay`).  The two are one
statement read for `F` and for its dual (`stay_eq_compl_reach`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FiniteReasons

open Family.UpperSets.Boundary

variable {α : Type} {U : Set (Set α)}

theorem compact_iff_dirSupInacc (hU : IsUpperSet U) : Compact U ↔ DirSupInacc U := by
  constructor
  · intro h 𝒟 hne hd a ha haU
    obtain rfl : ⋃₀ 𝒟 = a := (isLUB_sSup 𝒟).unique ha
    obtain ⟨T, hT, hfin, hTU⟩ := h _ haU
    obtain ⟨D, hD, hTD⟩ := hd.exists_mem_subset_of_finite_of_subset_sUnion hne hfin hT
    exact ⟨D, hD, hU hTD hTU⟩
  · intro h T hT
    obtain ⟨D, ⟨hD, hfin⟩, hDU⟩ := h (d := {F | F ⊆ T ∧ F.Finite}) ⟨∅, T.empty_subset, Set.finite_empty⟩
      (fun A hA B hB => ⟨A ∪ B, ⟨Set.union_subset hA.1 hB.1, hA.2.union hB.2⟩, Set.subset_union_left,
        Set.subset_union_right⟩)
      ⟨fun _ h => h.1, fun _ hB x hx => hB ⟨Set.singleton_subset_iff.2 hx, Set.finite_singleton x⟩ rfl⟩ hT
    exact ⟨D, hD, hfin, hDU⟩

theorem compact_blocker_iff (hU : IsUpperSet U) : Compact (blocker U) ↔
    ∀ 𝒟 : Set (Set α), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 → 𝒟 ⊆ U → ⋂₀ 𝒟 ∈ U := by
  have hc {𝒟 : Set (Set α)} (hd : DirectedOn (· ⊇ ·) 𝒟) : DirectedOn (· ⊆ ·) (compl '' 𝒟) := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    obtain ⟨E, hE, h1, h2⟩ := hd A hA B hB
    exact ⟨Eᶜ, ⟨E, hE, rfl⟩, Set.compl_subset_compl.2 h1, Set.compl_subset_compl.2 h2⟩
  rw [compact_iff_dirSupInacc (isUpperSet_blocker U)]
  constructor
  · intro h 𝒟 hne hd hall
    by_contra hn
    obtain ⟨_, ⟨D, hD, rfl⟩, hDU⟩ := h (hne.image _) (hc hd) (isLUB_sSup _)
      (by rw [Set.sSup_eq_sUnion, ← Set.compl_sInter, mem_blocker_iff hU, compl_compl]; exact hn)
    rw [mem_blocker_iff hU, compl_compl] at hDU
    exact hDU (hall hD)
  · intro h 𝒟 hne hd a ha haU
    obtain rfl : ⋃₀ 𝒟 = a := (isLUB_sSup 𝒟).unique ha
    by_contra hn
    rw [mem_blocker_iff hU, Set.compl_sUnion] at haU
    refine haU (h (compl '' 𝒟) (hne.image _) ?_ ?_)
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      obtain ⟨E, hE, h1, h2⟩ := hd A hA B hB
      exact ⟨Eᶜ, ⟨E, hE, rfl⟩, Set.compl_subset_compl.2 h1, Set.compl_subset_compl.2 h2⟩
    · rintro _ ⟨A, hA, rfl⟩
      by_contra hA'
      exact hn ⟨A, hA, (mem_blocker_iff hU A).2 hA'⟩

open Set in
theorem compact_and_compact_blocker_iff (hU : IsUpperSet U) :
    Compact U ∧ Compact (blocker U) ↔ ∃ F : Set α, F.Finite ∧ ∀ S, S ∈ U ↔ S ∩ F ∈ U := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    let t (a : α) (S : Set α) : Bool := decide (a ∈ S)
    obtain ⟨K, -, hK⟩ := Choice.Transversal.Compactness.exists_finset_of_isCompact (O := fun _ => Bool)
      (I := {𝒮 : Set (Set α) | 𝒮 ⊆ U ∨ 𝒮 ⊆ Uᶜ}) (fun _ _ h k => k.imp h.trans h.trans) t univ univ (by
        have : (fun S (i : (univ : Set α)) => t i S) '' univ = univ :=
          eq_univ_of_forall fun f => ⟨{a | f ⟨a, trivial⟩ = true}, trivial, by funext a; simp [t]⟩
        rw [this]
        exact isCompact_univ) (fun S _ => by
        by_cases hS : S ∈ U
        · obtain ⟨T, hT, hf, hTU⟩ := h1 S hS
          exact ⟨hf.toFinset, subset_univ _,
            .inl fun R hR => hU (fun a ha => by simpa [t, hT ha] using hR.2 a (by simpa)) hTU⟩
        · obtain ⟨T, hT, hf, hTU⟩ := h2 Sᶜ (by rwa [mem_blocker_iff hU, compl_compl])
          refine ⟨hf.toFinset, subset_univ _, .inr fun R hR hRU => ?_⟩
          obtain ⟨a, ha, haT⟩ := hTU R hRU
          have : a ∉ S := hT haT
          exact this (by simpa [t, ha] using hR.2 a (by simpa)))
    refine ⟨K, K.finite_toSet, fun S => ?_⟩
    have m1 : S ∈ {R | R ∈ univ ∧ ∀ i ∈ K, t i R = t i S} := ⟨trivial, fun _ _ => rfl⟩
    have m2 : S ∩ K ∈ {R | R ∈ univ ∧ ∀ i ∈ K, t i R = t i S} := ⟨trivial, fun i hi => by simp [t, hi]⟩
    rcases hK S trivial with h | h
    exacts [iff_of_true (h m1) (h m2), iff_of_false (h m1) (h m2)]
  · rintro ⟨F, hF, h⟩
    refine ⟨fun S hS => ⟨S ∩ F, inter_subset_left, hF.inter_of_right S, (h S).1 hS⟩, fun S hS =>
      ⟨S ∩ F, inter_subset_left, hF.inter_of_right S, ?_⟩⟩
    rw [mem_blocker_iff hU, h] at hS ⊢
    convert hS using 2
    ext a
    simp only [mem_inter_iff, mem_compl_iff]
    tauto

theorem compact_and_compact_blocker_iff_generated (hU : IsUpperSet U) : Compact U ∧ Compact (blocker U) ↔
    ∃ 𝒜 : Set (Set α), 𝒜.Finite ∧ (∀ A ∈ 𝒜, A.Finite) ∧ ∀ D, D ∈ U ↔ ∃ A ∈ 𝒜, A ⊆ D := by
  rw [compact_and_compact_blocker_iff hU]
  constructor
  · rintro ⟨F, hF, h⟩
    exact ⟨{A | A ⊆ F ∧ A ∈ U}, hF.finite_subsets.subset fun _ h => h.1, fun _ h => hF.subset h.1, fun D =>
      ⟨fun hD => ⟨D ∩ F, ⟨Set.inter_subset_right, (h D).1 hD⟩, Set.inter_subset_left⟩, fun ⟨_, hA, hD⟩ => hU hD hA.2⟩⟩
  · rintro ⟨𝒜, h1, h2, h⟩
    refine ⟨⋃₀ 𝒜, h1.sUnion h2, fun D => ?_⟩
    simp only [h]
    exact exists_congr fun A => and_congr_right fun hA =>
      ⟨fun hD => Set.subset_inter hD (Set.subset_sUnion_of_mem hA), fun hD => hD.trans Set.inter_subset_left⟩

theorem preserves_directed_and_codirected_iff {β : Type*} (P : Set α →o Set β) :
    ((∀ 𝒟 : Set (Set α), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 → P (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P D) ∧
      ∀ 𝒟 : Set (Set α), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 → P (⋂₀ 𝒟) = ⋂ D ∈ 𝒟, P D) ↔
    ∃ N : β → Set (Set α), (∀ b, (N b).Finite) ∧ (∀ b, ∀ A ∈ N b, A.Finite) ∧
      ∀ D, P D = {b | ∃ A ∈ N b, A ⊆ D} := by
  have hu (b : β) : IsUpperSet {D | b ∈ P D} := fun _ _ h k => P.mono h k
  have key : ((∀ 𝒟 : Set (Set α), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 → P (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P D) ∧
      ∀ 𝒟 : Set (Set α), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 → P (⋂₀ 𝒟) = ⋂ D ∈ 𝒟, P D) ↔
      ∀ b, Compact {D | b ∈ P D} ∧ Compact (blocker {D | b ∈ P D}) := by
    simp only [compact_iff_dirSupInacc (hu _), compact_blocker_iff (hu _), forall_and]
    refine and_congr ⟨fun h b 𝒟 hn hd a ha hb => ?_, fun h 𝒟 hn hd => ?_⟩
      ⟨fun h b 𝒟 hn hd hb => (h 𝒟 hn hd).ge (Set.mem_iInter₂.2 hb), fun h 𝒟 hn hd => ?_⟩
    · obtain rfl : ⋃₀ 𝒟 = a := (isLUB_sSup 𝒟).unique ha
      obtain ⟨D, hD, hb⟩ := Set.mem_iUnion₂.1 ((h 𝒟 hn hd).le hb)
      exact ⟨D, hD, hb⟩
    · refine subset_antisymm (fun b hb => ?_) (Set.iUnion₂_subset fun D hD => P.mono (Set.subset_sUnion_of_mem hD))
      obtain ⟨D, hD, hb⟩ := h b hn hd (isLUB_sSup 𝒟) hb
      exact Set.mem_iUnion₂.2 ⟨D, hD, hb⟩
    · exact subset_antisymm (Set.subset_iInter₂ fun D hD => P.mono (Set.sInter_subset_of_mem hD))
        fun b hb => h b 𝒟 hn hd (Set.mem_iInter₂.1 hb)
  simp only [key, compact_and_compact_blocker_iff_generated (hu _)]
  constructor
  · intro h
    choose N h1 h2 h3 using h
    exact ⟨N, h1, h2, fun D => Set.ext fun b => h3 b D⟩
  · rintro ⟨N, h1, h2, h3⟩ b
    exact ⟨N b, h1 b, h2 b, fun D => by simp [h3]⟩

/-! ## The two fixed points of a monotone operator -/

variable (F : Set α →o Set α)

/-- The least set that contains `A` and is closed under `F`. -/
def reach (A : Set α) : Set α :=
  OrderHom.lfp ⟨fun X => A ∪ F X, fun _ _ h => Set.union_subset_union_right _ (F.mono h)⟩

/-- The greatest set `X` with `X ⊆ D` and `X ⊆ F X`. -/
def stay (D : Set α) : Set α :=
  OrderHom.gfp ⟨fun X => D ∩ F X, fun _ _ h => Set.inter_subset_inter_right _ (F.mono h)⟩

/-- The dual operator `X ↦ (F Xᶜ)ᶜ`. -/
def dual : Set α →o Set α :=
  ⟨fun X => (F Xᶜ)ᶜ, fun _ _ h => Set.compl_subset_compl.2 (F.mono (Set.compl_subset_compl.2 h))⟩

theorem reach_mono : Monotone (reach F) :=
  fun _ _ h => OrderHom.lfp.mono fun _ => Set.union_subset_union_left _ h

theorem stay_mono : Monotone (stay F) :=
  fun _ _ h => OrderHom.gfp.mono fun _ => Set.inter_subset_inter_left _ h

theorem union_subset_reach (A : Set α) : A ∪ F (reach F A) ⊆ reach F A :=
  OrderHom.map_le_lfp ⟨fun X => A ∪ F X, fun _ _ h => Set.union_subset_union_right _ (F.mono h)⟩ (a := reach F A) le_rfl

theorem stay_eq_compl_reach (D : Set α) : stay F D = (reach (dual F) Dᶜ)ᶜ := by
  refine subset_antisymm (Set.subset_compl_comm.1 (OrderHom.lfp_le _ ?_)) (OrderHom.le_gfp _ ?_)
  · have h : stay F D ⊆ D ∩ F (stay F D) := (OrderHom.map_gfp _).ge
    rintro s (hs | hs) hk
    · exact hs (h hk).1
    · refine hs ?_
      rw [compl_compl]
      exact (h hk).2
  · intro s hs
    have h := fun k => hs (union_subset_reach (dual F) Dᶜ k)
    exact ⟨not_not.1 fun k => h (.inl k), not_not.1 fun k => h (.inr k)⟩

theorem compact_reach (h : ∀ s, Compact {D | s ∈ F D}) (s : α) : Compact {A | s ∈ reach F A} := by
  intro A hs
  refine OrderHom.lfp_le _ (a := {s | ∃ T ⊆ A, T.Finite ∧ s ∈ reach F T}) ?_ hs
  rintro s (hs | hs)
  · exact ⟨{s}, by simpa, Set.finite_singleton s, union_subset_reach F _ (.inl rfl)⟩
  · obtain ⟨X, hX, hf, hs⟩ := h s _ hs
    have hX : ∀ x ∈ X, ∃ T ⊆ A, T.Finite ∧ x ∈ reach F T := hX
    choose! T h1 h2 h3 using hX
    exact ⟨⋃ x ∈ X, T x, Set.iUnion₂_subset fun x hx => h1 x hx, hf.biUnion fun x hx => h2 x hx,
      union_subset_reach F _ (.inr
        (F.mono (fun x hx => reach_mono F (Set.subset_biUnion_of_mem (u := T) hx) (h3 x hx)) hs))⟩

theorem compact_blocker_stay (h : ∀ s, Compact (blocker {D | s ∈ F D})) (s : α) :
    Compact (blocker {D | s ∈ stay F D}) := by
  have e : blocker {D | s ∈ stay F D} = {A | s ∈ reach (dual F) A} := by
    ext A
    rw [mem_blocker_iff (fun _ _ h k => stay_mono F h k)]
    simp [stay_eq_compl_reach]
  rw [e]
  refine compact_reach (dual F) (fun s => ?_) s
  convert h s using 1
  ext A
  rw [mem_blocker_iff (fun _ _ h k => F.mono h k)]
  rfl

end Cascade.Withdrawal.FiniteReasons
