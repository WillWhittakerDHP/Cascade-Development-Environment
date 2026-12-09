import Research.B005.RestrictionFutures
import Cascade.Support

/-!
# B005 critic-2 probes on RestrictionFutures (and the bridge to WithdrawalSurvival)

Research Lean (not adopted), commission B005, participant critic-2.
-/

namespace B005.Critic2

open Inquiry.Resolution B004.OverlapResolution B005.RestrictionFutures

/-! ## P1. RFut for a partition issue is almost the identity -/

theorem eq_fst_image_Delta {W B : Type} (q : W → B) {Γ : Set W} (h : (Delta q Γ).Nonempty) :
    Γ = Prod.fst '' Delta q Γ := by
  obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := h
  ext x
  constructor
  · intro hx
    by_cases hxa : q x = q a
    · exact ⟨(x, b), ⟨hx, hb, by rw [hxa]; exact hab⟩, rfl⟩
    · exact ⟨(x, a), ⟨hx, ha, hxa⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact hp.1

/-- **P1.** Under arbitrary evidence restriction, two families have the same `q`-future iff they are
equal or both already resolve `q`.  The pair catalogue `Δ_q` is thus equivalent to the invariant
"`Γ` itself, unless `Γ` resolves". -/
theorem rfut_partIssue_iff_eq_or_resolved {W B : Type} (q : W → B) (Γ Γ' : Set W) :
    RFut (partIssue q) Γ Γ' ↔ Γ = Γ' ∨ (Γ ∈ partIssue q ∧ Γ' ∈ partIssue q) := by
  by_cases hB : Nonempty B
  swap
  · have hW : ∀ s : Set W, s = ∅ := fun s =>
      Set.eq_empty_iff_forall_notMem.2 fun w _ => hB ⟨q w⟩
    rw [hW Γ, hW Γ']
    exact ⟨fun _ => Or.inl rfl, fun _ => (rfut_equivalence _).refl _⟩
  rw [rfut_partIssue_iff, mem_partIssue_iff_Delta, mem_partIssue_iff_Delta]
  constructor
  · intro h
    rcases (Delta q Γ).eq_empty_or_nonempty with h0 | hne
    · exact Or.inr ⟨h0, h ▸ h0⟩
    · left
      have e1 := eq_fst_image_Delta q hne
      have hne' : (Delta q Γ').Nonempty := h ▸ hne
      have e2 := eq_fst_image_Delta q hne'
      rw [h] at e1
      exact e1.trans e2.symm
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · rw [h1, h2]

/-! ## P2. Downward closure is necessary in `rfut_iff_Obs_eq` -/

/-- A non-downward-closed issue on `Fin 2`: `{∅, {1}, {0,1}}`. -/
def Ibad : Issue (Fin 2) := {s | 0 ∈ s → 1 ∈ s}

theorem Ibad_obstruction_of_not_mem (T : Set (Fin 2)) (hT : T ∉ Ibad) : IsObstruction Ibad T := by
  simp only [Ibad, Set.mem_ofPred_eq, not_imp] at hT
  refine ⟨fun h => hT.2 (h hT.1), fun U hU h0 => ?_⟩
  exfalso
  apply hU.2
  intro x hx
  fin_cases x
  · exact h0
  · exact absurd hx hT.2

/-- **P2.** Without downward closure, `rfut_iff_Obs_eq`'s conclusion fails although both families
are obstruction-complete and have equal obstruction catalogues. -/
theorem hdown_needed :
    ¬ (∀ s t, t ⊆ s → s ∈ Ibad → t ∈ Ibad) ∧
    ObsComplete Ibad {0} ∧ ObsComplete Ibad Set.univ ∧
    Obs Ibad {0} = Obs Ibad Set.univ ∧ ¬ RFut Ibad {0} Set.univ := by
  have hc : ∀ Γ, ObsComplete Ibad Γ := fun _ T _ hT =>
    ⟨T, subset_rfl, Ibad_obstruction_of_not_mem T hT⟩
  have h0 : ({0} : Set (Fin 2)) ∉ Ibad := by
    simp [Ibad]
  have hu : (Set.univ : Set (Fin 2)) ∈ Ibad := by simp [Ibad]
  refine ⟨fun h => h0 (h _ _ (Set.subset_univ _) hu), hc _, hc _, ?_, fun h => h0 (h.report.2 hu)⟩
  ext S
  constructor
  · rintro ⟨-, hS⟩; exact ⟨Set.subset_univ _, hS⟩
  · rintro ⟨-, hS⟩
    refine ⟨fun x hx => ?_, hS⟩
    have h1 := hS.1
    simp only [Ibad, Set.mem_ofPred_eq, not_imp] at h1
    fin_cases x
    · rfl
    · exact absurd hx h1.2

/-! ## P3. "exactly when" is sufficiency only -/

/-- **P3.** The characterization can hold for a pair that is not obstruction-complete. -/
theorem obsComplete_not_necessary :
    ¬ ObsComplete finSets Set.univ ∧
      (RFut finSets Set.univ Set.univ ↔ Obs finSets Set.univ = Obs finSets Set.univ) := by
  refine ⟨fun h => ?_, ⟨fun _ => rfl, fun _ => (rfut_equivalence _).refl _⟩⟩
  obtain ⟨S, -, hS⟩ := h Set.univ subset_rfl (fun h => Set.infinite_univ h)
  have : S ∈ Obs finSets Set.univ := ⟨Set.subset_univ _, hS⟩
  rw [Obs_finSets] at this
  exact this

/-! ## P4. Withdrawal futures are restriction futures (C8 is an instance of C3) -/

section Bridge
open Cascade.Support
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A) (X : Set A)

/-- The issue of premise catalogues that do *not* establish the exclusion. -/
def nonEx : Issue P := {S | ¬ Excludes base prem q X S}

theorem nonEx_down : ∀ s t, t ⊆ s → s ∈ nonEx base prem q X → t ∈ nonEx base prem q X :=
  fun _ _ hts hs ht => hs (ht.mono hts)

/-- Supports within `C` are exactly the obstructions of `nonEx` inside `C`. -/
theorem isSupport_iff_mem_Obs (C S : Set P) :
    IsSupport base prem q X C S ↔ S ∈ Obs (nonEx base prem q X) C := by
  simp only [IsSupport, Obs, IsObstruction, nonEx, Set.mem_ofPred_eq, not_not]

/-- Withdrawal-future equivalence (WithdrawalSurvival.FutureEquiv, restated verbatim) is `RFut`. -/
theorem withdrawal_future_iff_rfut (C₁ C₂ : Set P) :
    (∀ Y : Set P, Excludes base prem q X (C₁ \ Y) ↔ Excludes base prem q X (C₂ \ Y)) ↔
      RFut (nonEx base prem q X) C₁ C₂ := by
  constructor
  · intro h E
    have := h Eᶜ
    simp only [nonEx, Set.mem_ofPred_eq, Set.sdiff_eq, compl_compl] at this ⊢
    exact not_congr this
  · intro h Y
    have := h Yᶜ
    simp only [nonEx, Set.mem_ofPred_eq] at this
    rw [Set.sdiff_eq, Set.sdiff_eq]
    exact not_iff_not.mp this

/-- **P4.** `futureEquiv_iff_supports` re-derived from `rfut_iff_Obs_eq_of_finite`. -/
theorem futureEquiv_iff_supports_via_RFut (C₁ C₂ : Set P) (h₁ : C₁.Finite) (h₂ : C₂.Finite) :
    (∀ Y : Set P, Excludes base prem q X (C₁ \ Y) ↔ Excludes base prem q X (C₂ \ Y)) ↔
      ∀ S, IsSupport base prem q X C₁ S ↔ IsSupport base prem q X C₂ S := by
  rw [withdrawal_future_iff_rfut, rfut_iff_Obs_eq_of_finite (nonEx_down base prem q X) h₁ h₂,
    Set.ext_iff]
  simp only [isSupport_iff_mem_Obs]

end Bridge

/-- The release's infinite countermodel is literally `finSets`: its non-excluding catalogues are the
finite sets of naturals.  So `future_needs_finite` and `finSets_Obs_eq_not_rfut` are one example. -/
theorem nonEx_infinite_eq_finSets :
    nonEx Set.univ Cascade.Support.Infinite.prem Cascade.Support.Infinite.q Set.univ = finSets := by
  ext S
  change (¬ Cascade.Support.Excludes _ _ _ _ S) ↔ S.Finite
  rw [Cascade.Support.Infinite.excludes_iff]
  constructor
  · intro h
    by_contra hinf
    exact h fun m => by
      obtain ⟨n, hn, hnm⟩ := Set.Infinite.exists_gt hinf m
      exact ⟨n, hn, not_le.2 hnm⟩
  · intro hf h
    exact Set.infinite_of_forall_exists_gt
      (fun m => let ⟨n, hn, hnm⟩ := h m; ⟨n, hn, not_le.1 hnm⟩) hf

end B005.Critic2
