import Research.CertificatesCutsBundles

/-!
# Critic supplement to `CertCut` (B016, critic-1)

* `reach_le_of_cert`: the reachability certificate is the least certificate (stated in
  pr9nm2f6 prose, not proved in the cited file).
* `Between K U Bs`: installations with mandatory known edges `K`, inside pool `U`, avoiding
  bundles. Not down-closed when `K` is nonempty (`not_downClosed_between`), so
  `exists_reach_iff_exists_walk` does not apply directly to a `Form.Pres`-style interval;
  the corrected criterion is `exists_between_reach_iff_walk` (walk edges united with `K`).
  `necessary_between_iff`: the bottom half survives when `K` itself is allowed.
* `C3_pairs_defeated_after_withdraw_accept`: in the C3 example, per-pair verdicts are defeated by
  a withdrawal followed by one accepted pair claim.
-/

namespace CertCut

open Relation

theorem reach_le_of_cert {V Sel : Type*} {E : Sel → V → V → Prop} {s t : V} {I : V → Set Sel}
    (hI : Cert E s t I) (σ : Sel) (v : V) (h : ReflTransGen (E σ) s v) : σ ∈ I v :=
  rtg_invariant {y | σ ∈ I y} (fun x y hxy hx => hI.2.2 σ x y hxy hx) h (hI.1 σ)

section Between
variable {V : Type*}

/-- Installations containing the known edges `K`, inside the pool `U`, avoiding every bundle. -/
def Between (K U : Set (V × V)) (Bs : Set (Set (V × V))) : Set (Set (V × V)) :=
  {F | K ⊆ F ∧ F ⊆ U ∧ F ∈ AllowedBy Bs}

theorem exists_between_reach_iff_walk (K U : Set (V × V)) (Bs : Set (Set (V × V))) (s t : V) :
    (∃ F ∈ Between K U Bs, Reach F s t) ↔ ∃ p : Walk s t, K ∪ p.edges ∈ Between K U Bs := by
  constructor
  · rintro ⟨F, ⟨hK, hU, hA⟩, h⟩
    obtain ⟨p, hp⟩ := h.exists_walk
    have hsub : K ∪ p.edges ⊆ F := Set.union_subset hK hp
    exact ⟨p, Set.subset_union_left, hsub.trans hU, fun B hB hBs => hA B hB (hBs.trans hsub)⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, hp, Reach.mono Set.subset_union_right p.reach⟩

theorem necessary_between_iff (K U : Set (V × V)) (Bs : Set (Set (V × V))) (s t : V)
    (hKU : K ⊆ U) (hK : K ∈ AllowedBy Bs) :
    (∀ F ∈ Between K U Bs, Reach F s t) ↔ Reach K s t :=
  ⟨fun h => h K ⟨subset_rfl, hKU, hK⟩, fun h _ hF => Reach.mono hF.1 h⟩

end Between

theorem not_downClosed_between :
    ¬ DownClosed (Between ({(1, 2)} : Set (Fin 3 × Fin 3)) U3 {B3}) := by
  intro h
  have hmem : ({(1, 2)} : Set (Fin 3 × Fin 3)) ∈ Between {(1, 2)} U3 {B3} := by
    refine ⟨subset_rfl, by simp [U3], ?_⟩
    rw [allowedBy_singleton]
    exact ⟨(0, 1), by simp [B3], by simp⟩
  have h0 := (h _ ∅ (Set.empty_subset _) hmem).1
  simpa using h0 (Set.mem_singleton ((1 : Fin 3), (2 : Fin 3)))

theorem C3_pairs_defeated_after_withdraw_accept :
    Possible (fun ρ => ρ 1 2) (accept (fun ρ => ρ 0 1) (Models U3 P1 withdrawn)) ∧
      ¬ Possible (fun ρ => ρ 1 2) (accept (fun ρ => ρ 0 1) (Models U3 P2 withdrawn)) := by
  refine ⟨⟨U3, ⟨⟨subset_rfl, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [active_P1_withdrawn]
    intro B hB
    simp at hB
  · show Reach U3 0 1
    exact ReflTransGen.single (by simp [U3])
  · show Reach U3 1 2
    exact ReflTransGen.single (by simp [U3])
  · rintro ⟨F, ⟨⟨hFU, hA⟩, h01⟩, h12⟩
    refine hA B3 B3_active_P2_withdrawn ?_
    intro e he
    simp only [B3, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · exact reach_sub_U3_01 hFU h01
    · exact reach_sub_U3_12 hFU h12

end CertCut
