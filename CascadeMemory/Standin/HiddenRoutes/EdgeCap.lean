import CascadeMemory.Standin.HiddenRoutes.ExactCap

/-!
# Caps on the number of present unknown edges

A cap of at least `ℓ` on the unknown edges present in a completion changes no possible answer of a route question
bounded by `ℓ` (`edgeCapped_field`).  Finitely many questions can be answered yes in one capped completion exactly when
the declared facts are consistent and routes for them can be chosen in the upper graph that together use at most that
many unknown edges (`shared_edgeCapped_iff`).
-/

set_option autoImplicit false

namespace Cascade.Standin.HiddenRoutes

open Cascade.Standin Prep

variable {n : ℕ}

/-- The completions in which at most `k` distinct edges are present beyond the known ones. -/
def edgeCapped (p : Standin n) (k : ℕ) : Set (List (Fin n) × List GEdge) :=
  {c ∈ p.Γ | (c.2.toFinset \ p.known.toFinset).card ≤ k}

theorem shared_edgeCapped_iff {ι : Type*} [Fintype ι] (p : Standin n) (k : ℕ) (Q : ι → ExactCap.RouteQ n) :
    (∃ c ∈ edgeCapped p k, ∀ i, ULinkQ n (Q i).ℓ (Q i).S (Q i).T c.2) ↔
      p.loOK = true ∧ ∃ W : ι → List GEdge,
        (∀ i, (∀ e ∈ W i, e ∈ p.hiN) ∧ ULinkQ n (Q i).ℓ (Q i).S (Q i).T (W i)) ∧
        ((Finset.univ.biUnion fun i => (W i).toFinset) \ p.known.toFinset).card ≤ k := by
  constructor
  · rintro ⟨c, ⟨hc, hk⟩, hq⟩
    obtain ⟨hok, -, hhi⟩ := (edges_family p c.2).1 ⟨c.1, hc⟩
    refine ⟨hok, fun _ => c.2, fun i => ⟨hhi, hq i⟩, (Finset.card_le_card ?_).trans hk⟩
    exact Finset.sdiff_subset_sdiff (Finset.biUnion_subset.2 fun _ _ => subset_rfl) subset_rfl
  · rintro ⟨hok, W, hW, hk⟩
    let U := Finset.univ.biUnion fun i => (W i).toFinset
    have hU {e : GEdge} : e ∈ U ↔ ∃ i, e ∈ W i := by simp [U]
    obtain ⟨P, hP⟩ := (edges_family p (p.known ++ U.toList)).2 ⟨hok, fun e he => by simp [he], fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact known_sub_hiN p hok e he
      · obtain ⟨i, hi⟩ := hU.1 (Finset.mem_toList.1 he)
        exact (hW i).1 e hi⟩
    refine ⟨_, ⟨hP, le_of_eq_of_le (congrArg _ ?_) hk⟩, fun i => ulinkQ_mono (fun e he => ?_) (hW i).2⟩
    · ext e
      simp [U]
    · exact List.mem_append_right _ (Finset.mem_toList.2 (hU.2 ⟨i, he⟩))

theorem edgeCapped_field (p : Standin n) (S T : List (Fin n)) {ℓ k : ℕ} (h : ℓ ≤ k) :
    Answer.Field (edgeCapped p k) (fun c => ULinkQ n ℓ S T c.2) = Answer.Field p.Γ (fun c => ULinkQ n ℓ S T c.2) := by
  refine (Set.image_mono (Set.sep_subset _ _)).antisymm ?_
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨hok, hkn, hhi⟩ := (edges_family p c.2).1 ⟨c.1, hc⟩
  by_cases hq : ULinkQ n ℓ S T c.2
  · obtain ⟨ws, hl, -, ⟨P, hP⟩, hy, -⟩ := witness_small p hok (ulinkQ_mono hhi hq)
    refine ⟨_, ⟨hP, ?_⟩, propext (iff_of_true hy hq)⟩
    refine (Finset.card_le_card fun e he => ?_).trans (ws.toFinset_card_le.trans (hl.trans h))
    simp at he ⊢
    tauto
  · obtain ⟨P, hP⟩ := (edges_family p p.known).2 ⟨hok, fun _ he => he, known_sub_hiN p hok⟩
    exact ⟨_, ⟨hP, by simp⟩, propext (iff_of_false (fun hy => hq (ulinkQ_mono hkn hy)) hq)⟩

end Cascade.Standin.HiddenRoutes
