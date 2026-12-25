import CascadeMemory.ChoiceSystem.Predecessor.DirectedUnions
import CascadeMemory.ChoiceSystem.Predecessor.FiniteReach
import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness
import CascadeMemory.ChoiceSystem.Predecessor.NestedKernel
import CascadeMemory.Withdrawal.FiniteReasons

/-!
# Finite witnesses for reaching a target and for failing to stay in a region

`P` preserves the unions of nonempty directed families and the intersections of nonempty codirected ones exactly when it
is the predecessor of a system with finitely many choices at each state and finitely many responses to each
(`preserves_directed_and_codirected_iff_finitely_branching`).

Each of the two halves is inherited by one fixed point.

* If every admitted state has finite witnesses of defeat (`FW`), a start that cannot be kept in `D` cannot be kept off
  some finite set of states outside `D` (`finite_obstacles`), and the states that can be kept in the intersection of a
  nonempty codirected family of regions are those that can be kept in each (`V_confine_sInter`).
* If every enabled choice contains the responses of an enabled choice with finitely many, a start that can force a
  target can force a finite part of it (`mem_lfp_toward_finite`).

Neither fixed point inherits the other half, also when there is one choice and it has one response
(`Examples.Shift.other_halves_fail`).

A start cannot force `A` exactly when it lies in a set off `A` that some response to every choice keeps
(`notMem_lfp_toward_iff`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

open Family.UpperSets.Boundary Withdrawal.FiniteReasons

section General

variable {S C : Type} (M : ChoiceSys S C)

theorem preserves_directed_and_codirected_iff_finitely_branching :
    ((∀ 𝒟 : Set (Set S), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 → P M (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P M D) ∧
      ∀ 𝒟 : Set (Set S), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 → P M (⋂₀ 𝒟) = ⋂ D ∈ 𝒟, P M D) ↔
      ∃ N : ChoiceSys S (Set S), N.adm = M.adm ∧ (∀ s, {c | N.en s c}.Finite) ∧
        (∀ s c, N.en s c → (N.resp s c).Finite) ∧ P N = P M := by
  rw [Withdrawal.FiniteReasons.preserves_directed_and_codirected_iff]
  constructor
  · rintro ⟨N, h1, h2, h3⟩
    refine ⟨⟨M.adm, fun s c => c ∈ N s, fun _ c => c⟩, rfl, h1, h2, OrderHom.ext _ _ <| funext fun D => ?_⟩
    have e := h3 D
    exact subset_antisymm (fun s hs => e.ge hs.2) fun s hs => ⟨hs.1, e.le hs⟩
  · rintro ⟨N, -, h1, h2, h3⟩
    refine ⟨fun s => {R | s ∈ N.adm ∧ ∃ c, N.en s c ∧ N.resp s c = R},
      fun s => ((h1 s).image (N.resp s)).subset ?_, ?_, ?_⟩
    · rintro _ ⟨-, c, hc, rfl⟩
      exact ⟨c, hc, rfl⟩
    · rintro s _ ⟨-, c, hc, rfl⟩
      exact h2 s c hc
    · intro D
      rw [← h3]
      ext s
      exact ⟨fun ⟨hs, c, hc, h⟩ => ⟨_, ⟨hs, c, hc, rfl⟩, h⟩, fun ⟨_, ⟨hs, c, hc, e⟩, h⟩ => ⟨hs, c, hc, e ▸ h⟩⟩

theorem V_confine (D : Set S) : V (confine M D) = stay (P M) D := by
  unfold V stay
  congr 1
  ext X s
  exact ⟨fun ⟨h, c⟩ => ⟨h.2, h.1, c⟩, fun ⟨h, h', c⟩ => ⟨⟨h', h⟩, c⟩⟩

theorem compact_blocker_P (h : ∀ s ∈ M.adm, FW M s) (s : S) :
    Withdrawal.Compact (blocker {D | s ∈ P M D}) := by
  by_cases hs : s ∈ M.adm
  · convert (fw_iff_compact M s).1 (h s hs) using 1
    ext A
    rw [mem_blocker_iff (fun _ _ h k => (P M).mono h k)]
    exact (not_mem_P_iff M hs).trans (by rw [compl_compl]; rfl)
  · exact fun T _ => ⟨∅, Set.empty_subset _, Set.finite_empty, fun D hD => (hs hD.1).elim⟩

theorem finite_obstacles (h : ∀ s ∈ M.adm, FW M s) {D : Set S} {s : S} (hs : s ∉ V (confine M D)) :
    ∃ T : Set S, T.Finite ∧ Disjoint T D ∧ s ∉ V (confine M Tᶜ) := by
  have hu : IsUpperSet {D | s ∈ stay (P M) D} := fun _ _ h k => stay_mono _ h k
  obtain ⟨T, hT, hf, hb⟩ := compact_blocker_stay (P M) (compact_blocker_P M h) s Dᶜ
    ((mem_blocker_iff hu _).2 (by rw [compl_compl]; rwa [V_confine] at hs))
  exact ⟨T, hf, Set.subset_compl_iff_disjoint_right.1 hT, by rw [V_confine]; exact (mem_blocker_iff hu _).1 hb⟩

theorem V_confine_sInter (h : ∀ s ∈ M.adm, FW M s) {𝒟 : Set (Set S)} (hn : 𝒟.Nonempty)
    (hd : DirectedOn (· ⊇ ·) 𝒟) : V (confine M (⋂₀ 𝒟)) = ⋂ D ∈ 𝒟, V (confine M D) := by
  simp only [V_confine]
  refine subset_antisymm (Set.subset_iInter₂ fun D hD => stay_mono _ (Set.sInter_subset_of_mem hD)) fun s hs => ?_
  exact (compact_blocker_iff (U := {D | s ∈ stay (P M) D}) (fun _ _ h k => stay_mono _ h k)).1
    (compact_blocker_stay (P M) (compact_blocker_P M h) s) 𝒟 hn hd fun D hD => Set.mem_iInter₂.1 hs D hD

theorem mem_lfp_toward_finite (h : ∀ s ∈ M.adm, ∀ c, M.en s c →
      ∃ c', M.en s c' ∧ (M.resp s c').Finite ∧ M.resp s c' ⊆ M.resp s c)
    {A : Set S} {s : S} (hs : s ∈ OrderHom.lfp (toward M A)) :
    ∃ T ⊆ A, T.Finite ∧ s ∈ OrderHom.lfp (toward M T) :=
  compact_reach (P M) (fun s _ ⟨ha, c, hc, hr⟩ => let ⟨c', h1, h2, h3⟩ := h s ha c hc
    ⟨_, h3.trans hr, h2, ha, c', h1, subset_rfl⟩) s A hs

theorem notMem_lfp_toward_iff {A : Set S} {s : S} : s ∉ OrderHom.lfp (toward M A) ↔
    ∃ D : Set S, s ∈ D ∧ Disjoint D A ∧ ∀ s ∈ D, s ∈ M.adm → ∀ c, M.en s c → (M.resp s c ∩ D).Nonempty := by
  have key (D : Set S) : toward M A Dᶜ ⊆ Dᶜ ↔
      Disjoint D A ∧ ∀ s ∈ D, s ∈ M.adm → ∀ c, M.en s c → (M.resp s c ∩ D).Nonempty := by
    rw [show toward M A Dᶜ = A ∪ P M Dᶜ from rfl, Set.union_subset_iff, Set.subset_compl_comm,
      ← Set.subset_compl_iff_disjoint_right]
    refine and_congr_right fun _ => ⟨fun h s hs ha c hc => ?_, fun h s ⟨ha, c, hc, hr⟩ hs => ?_⟩
    · by_contra hn
      exact h ⟨ha, c, hc, fun x hx hxD => hn ⟨x, hx, hxD⟩⟩ hs
    · obtain ⟨x, hx, hxD⟩ := h s hs ha c hc
      exact hr hx hxD
  refine ⟨fun h => ⟨(OrderHom.lfp _)ᶜ, h, (key _).1 ?_⟩, fun ⟨D, hs, hD⟩ h => OrderHom.lfp_le _ ((key D).2 hD) h hs⟩
  rw [compl_compl]
  exact (OrderHom.map_lfp _).le

end General

/-! ## Each fixed point keeps only its own half -/

namespace Examples.Shift

/-- From `n` the only choice leads to `n + 1`. -/
def M : ChoiceSys ℕ Unit := ⟨Set.univ, fun _ _ => True, fun n _ => {n + 1}⟩

theorem mem_P_iff (D : Set ℕ) (n : ℕ) : n ∈ P M D ↔ n + 1 ∈ D := by simp [P, M]

theorem other_halves_fail :
    ((∀ k, 0 ∈ OrderHom.lfp (toward M (Set.Ici k))) ∧ 0 ∉ OrderHom.lfp (toward M (⋂ k, Set.Ici k))) ∧
      0 ∈ V (confine M (⋃ k, Set.Iic k)) ∧ ∀ k, 0 ∉ V (confine M (Set.Iic k)) := by
  refine ⟨⟨fun k => ?_, fun h => ?_⟩, ?_, fun k h => ?_⟩
  · have up : Set.Ici k ∪ P M (OrderHom.lfp (toward M (Set.Ici k))) ⊆ OrderHom.lfp (toward M (Set.Ici k)) :=
      (toward M _).map_lfp.le
    have (j n : ℕ) (hn : k ≤ n + j) : n ∈ OrderHom.lfp (toward M (Set.Ici k)) := by
      induction j generalizing n with
      | zero => exact up (.inl hn)
      | succ j ih => exact up (.inr ((mem_P_iff _ _).2 (ih (n + 1) (by omega))))
    exact this k 0 (by omega)
  · refine OrderHom.lfp_le (toward M (⋂ k, Set.Ici k)) (a := ∅) ?_ h
    rintro n (h | h)
    · exact absurd (Set.mem_iInter.1 h (n + 1)) (by simp)
    · exact (mem_P_iff _ _).1 h
  · refine OrderHom.le_gfp (P (confine M _)) (a := Set.univ) (fun n _ => ?_) trivial
    exact ⟨⟨trivial, Set.mem_iUnion.2 ⟨n, Set.mem_Iic.2 le_rfl⟩⟩, (), trivial, Set.subset_univ _⟩
  · have hV (n : ℕ) (hn : n ∈ V (confine M (Set.Iic k))) : n ≤ k ∧ n + 1 ∈ V (confine M (Set.Iic k)) := by
      obtain ⟨⟨-, h1⟩, c, -, h2⟩ := (P (confine M _)).map_gfp.ge hn
      exact ⟨h1, h2 rfl⟩
    have (n : ℕ) : n ∈ V (confine M (Set.Iic k)) := by
      induction n with
      | zero => exact h
      | succ n ih => exact (hV n ih).2
    exact absurd (hV _ (this (k + 1))).1 (by omega)

end Examples.Shift

end Cascade.ChoiceSystem.Predecessor
