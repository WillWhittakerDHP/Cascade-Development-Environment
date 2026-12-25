import CascadeMemory.Inquiry.RestrictionFutures.Compression
import Mathlib.Order.UpperLower.Closure

/-!
# Unresolved states without an obstruction

Over infinitely many situations an unresolved state may contain no obstruction.  For a downward-closed issue the
obstructions of a family, together with the upper closure of its obstruction-free unresolved parts, determine its
restriction futures (`rfut_iff_Obs_eq_and_freeParts`).  An issue is `k`-witnessed exactly when every unresolved state
contains an obstruction and every obstruction has at most `k` situations (`kWitnessed_iff_obsComplete`).  An obstruction of
an issue has at least two situations (`two_le_encard_of_isObstruction`).  A family is obstruction complete exactly
when each cell of every distinction is resolved as soon as it contains no obstruction (`obsComplete_iff_cells`).
Obstruction completeness of a family is not necessary for its obstructions to determine its future against every other
family (`paired_univ`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.ObstructionFree

open _root_.Inquiry.Resolution Issues.MentionSome RestrictionFutures
open Issues.ObstructionBreaking (KWitnessed)
open Cascade.Withdrawal (SameFuture)

variable {W : Type} {I : Issue W} {Γ Γ' : Set W}

/-- The unresolved parts of `Γ` that contain no obstruction.  None of them is minimal: a minimal one would be an
obstruction. -/
def freeParts (I : Issue W) (Γ : Set W) : Set (Set W) := {T | T ⊆ Γ ∧ T ∉ I ∧ Obs I T = ∅}

theorem obsComplete_iff_freeParts_eq_empty : ObsComplete I Γ ↔ freeParts I Γ = ∅ := by
  simp only [ObsComplete, freeParts, Obs, Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and, not_forall,
    not_not, exists_prop]

theorem rfut_iff_freeParts_survive (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) (h : Obs I Γ = Obs I Γ') :
    SameFuture I Γ Γ' ↔ (∀ T ∈ freeParts I Γ, T ∩ Γ' ∉ I) ∧ ∀ T ∈ freeParts I Γ', T ∩ Γ ∉ I := by
  have fwd {Γ Γ' : Set W} (hf : SameFuture I Γ Γ') : ∀ T ∈ freeParts I Γ, T ∩ Γ' ∉ I := fun T hT hI =>
    hT.2.1 (by simpa [Set.inter_eq_right.2 hT.1] using (hf T).2 (Set.inter_comm T Γ' ▸ hI))
  have bwd {Γ Γ' : Set W} (h : Obs I Γ = Obs I Γ') (hs : ∀ T ∈ freeParts I Γ, T ∩ Γ' ∉ I) (E : Set W)
      (hI : Γ' ∩ E ∈ I) : Γ ∩ E ∈ I := by
    by_contra hn
    obtain he | ⟨S, hS, hO⟩ := (Obs I (Γ ∩ E)).eq_empty_or_nonempty
    · exact hs _ ⟨Set.inter_subset_left, hn, he⟩ (hdown _ _ (Set.subset_inter Set.inter_subset_right
        (Set.inter_subset_left.trans Set.inter_subset_right)) hI)
    · have hS' : S ∈ Obs I Γ' := h ▸ ⟨hS.trans Set.inter_subset_left, hO⟩
      exact hO.1 (hdown _ _ (Set.subset_inter hS'.1 (hS.trans Set.inter_subset_right)) hI)
  exact ⟨fun hf => ⟨fwd hf, fwd fun E => (hf E).symm⟩, fun hs E => ⟨bwd h.symm hs.2 E, bwd h hs.1 E⟩⟩

theorem rfut_iff_Obs_eq_and_freeParts (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    SameFuture I Γ Γ' ↔
      Obs I Γ = Obs I Γ' ∧ upperClosure (freeParts I Γ) = upperClosure (freeParts I Γ') := by
  have key (Γ Γ' : Set W) : (∀ T ∈ freeParts I Γ, T ∩ Γ' ∉ I) ↔
      upperClosure (freeParts I Γ') ≤ upperClosure (freeParts I Γ) := by
    rw [le_upperClosure]
    refine forall₂_congr fun T hT => ⟨fun h => ⟨_, ⟨Set.inter_subset_right, h, ?_⟩, Set.inter_subset_left⟩, ?_⟩
    · exact Set.subset_empty_iff.1 (hT.2.2 ▸ Compression.Obs_mono Set.inter_subset_left)
    · exact fun ⟨S, hS, hST⟩ hI => hS.2.1 (hdown _ _ (Set.subset_inter hST hS.1) hI)
  refine ⟨fun h => ⟨Obs_eq_of_rfut h, ?_⟩, fun h => ?_⟩
  · have := (rfut_iff_freeParts_survive hdown (Obs_eq_of_rfut h)).1 h
    exact ((key _ _).1 this.2).antisymm ((key _ _).1 this.1)
  · exact (rfut_iff_freeParts_survive hdown h.1).2 ⟨(key _ _).2 h.2.ge, (key _ _).2 h.2.le⟩

theorem kWitnessed_iff_obsComplete {k : ℕ} :
    KWitnessed k I ↔ ObsComplete I Set.univ ∧ ∀ S, IsObstruction I S → S.encard ≤ k := by
  refine ⟨fun h => ⟨obsComplete_of_finitary (KWitnessed.finitary h) _,
    fun _ => KWitnessed.obstruction_encard_le h⟩, fun h Γ hΓ => ?_⟩
  by_contra hn
  obtain ⟨S, hS, hO⟩ := h.1 Γ (Set.subset_univ _) hn
  exact hO.1 (hΓ S hS (h.2 S hO))

theorem obsComplete_iff_cells (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) :
    ObsComplete I Γ ↔ ∀ C : Set W, Γ ∩ C ∈ I ↔ ¬ ∃ S ⊆ Γ ∩ C, IsObstruction I S := by
  refine ⟨fun h C => ⟨fun hC ⟨S, hS, hO⟩ => hO.1 (hdown _ _ hS hC), fun hn => ?_⟩, fun h T hT hn => ?_⟩
  · by_contra hC
    exact hn (h _ Set.inter_subset_left hC)
  · have := (h T).not.1 (by rwa [Set.inter_eq_right.2 hT])
    rwa [not_not, Set.inter_eq_right.2 hT] at this

theorem two_le_encard_of_isObstruction (hI : IsIssue I) {S : Set W} (hS : IsObstruction I S) : 2 ≤ S.encard := by
  by_contra hlt
  have h1 : S.encard ≤ 1 := Order.le_of_lt_add_one (by simpa [one_add_one_eq_two] using not_le.1 hlt)
  rcases Set.encard_le_one_iff_eq.1 h1 with rfl | ⟨y, rfl⟩
  · exact hS.1 hI.empty_mem
  · exact hS.1 (hI.cover y)

/-- The finite sets that contain no pair `{(n, false), (n, true)}`. -/
def paired : Issue (ℕ × Bool) := {s | s.Finite ∧ ∀ n, ¬((n, false) ∈ s ∧ (n, true) ∈ s)}

theorem paired_univ :
    IsIssue paired ∧ (∀ Γ, SameFuture paired Set.univ Γ ↔ Obs paired Set.univ = Obs paired Γ) ∧
      ¬ ObsComplete paired Set.univ := by
  refine ⟨⟨⟨Set.finite_empty, by simp⟩, fun s t h hs => ⟨hs.1.subset h, fun n hn => hs.2 n ⟨h hn.1, h hn.2⟩⟩,
    fun w => ⟨Set.finite_singleton w, fun n hn => by cases hn.1.trans hn.2.symm⟩⟩,
    fun Γ => ⟨Obs_eq_of_rfut, fun h => ?_⟩,
    fun h => ?_⟩
  · have hO (n : ℕ) : IsObstruction paired {(n, false), (n, true)} := by
      refine ⟨fun h => h.2 n (by simp), fun T hT => ⟨(Set.toFinite _).subset hT.1, fun m hm => hT.2 ?_⟩⟩
      obtain rfl : m = n := by simpa using hT.1 hm.1
      exact Set.pair_subset hm.1 hm.2
    have hu : Γ = Set.univ := Set.eq_univ_of_forall fun ⟨n, b⟩ => by
      have := (h.subset ⟨Set.subset_univ _, hO n⟩).1
      cases b <;> exact this (by simp)
    exact hu ▸ fun _ => Iff.rfl
  · obtain ⟨S, hS, hO⟩ := h (Set.range fun n : ℕ => (n, false)) (Set.subset_univ _) fun h =>
      Set.infinite_range_of_injective (fun _ _ e => congrArg Prod.fst e) h.1
    have hi : S.Infinite := fun hf => hO.1 ⟨hf, fun n hn => by simpa using hS hn.2⟩
    obtain ⟨x, hx⟩ := hi.nonempty
    exact hi.sdiff (Set.finite_singleton x) (hO.2 _ (Set.sdiff_singleton_ssubset.2 hx)).1

end Cascade.Inquiry.RestrictionFutures.ObstructionFree
