import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# Which choice systems behave as relational systems

A choice system is literally the viability system of a relational system iff each response set is the one named by the
choice and every enabled choice names an admitted state (`exists_viabChoice_eq_iff`).

It has the predecessor operator of a relational system with the same admitted states iff the operator preserves all
unions and no state that is not admitted has a predecessor (`exists_P_viabChoice_eq_iff`).  The relation then leads from
`s` to `t` when `s` is a predecessor of `{t}` (`P_eq_P_viabChoice_singletons`).

If the operator preserves all unions, an admitted state has the finite-witness property iff it is a predecessor of only
finitely many single states (`fw_iff_finite_singletons`).  So the kernel is the intersection of the finite iterates when
this holds at every state of the intersection (`Predecessor.V_eq_L_of_fw`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability

open Predecessor FormedPresents

variable {S X C : Type}

theorem exists_viabChoice_eq_iff (M : ChoiceSys S (X × S)) :
    (∃ T : Sys S X, viabChoice T = M) ↔ (∀ s c, M.resp s c = {c.2}) ∧ ∀ s c, M.en s c → c.2 ∈ M.adm := by
  constructor
  · rintro ⟨T, rfl⟩; exact ⟨fun _ _ => rfl, fun _ _ h => h.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨M.adm, fun s x t => M.en s (x, t)⟩, ?_⟩
    obtain ⟨adm, en, resp⟩ := M
    have e1 : (fun s (c : X × S) => en s (c.1, c.2) ∧ c.2 ∈ adm) = en :=
      funext fun s => funext fun c => propext ⟨And.left, fun h => ⟨h, h2 s c h⟩⟩
    have e2 : (fun (_ : S) (c : X × S) => ({c.2} : Set S)) = resp := funext fun s => funext fun c => (h1 s c).symm
    change (⟨adm, _, _⟩ : ChoiceSys S (X × S)) = _
    rw [e1, e2]

variable {M : ChoiceSys S C}

theorem mem_P_iff_exists_singleton (h : ∀ 𝒟 : Set (Set S), P M (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P M D) {D : Set S} {s : S} :
    s ∈ P M D ↔ ∃ t ∈ D, s ∈ P M {t} := by
  have e : D = ⋃₀ ((fun t => ({t} : Set S)) '' D) := by ext; simp
  conv_lhs => rw [e, h, Set.biUnion_image]
  simp

theorem P_eq_P_viabChoice_singletons (h : ∀ 𝒟 : Set (Set S), P M (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P M D)
    (ha : ∀ t ∉ M.adm, P M {t} = ∅) (D : Set S) :
    P M D = P (viabChoice ⟨M.adm, fun s (_ : Unit) t => s ∈ P M {t}⟩) D := by
  ext s
  rw [mem_P_viabChoice_iff, mem_P_iff_exists_singleton h]
  constructor
  · rintro ⟨t, ht, hs⟩
    exact ⟨P_sub_adm M _ hs, (), t, hs, by_contra fun n => by rw [ha t n] at hs; exact hs, ht⟩
  · rintro ⟨_, _, t, hs, _, ht⟩; exact ⟨t, ht, hs⟩

theorem exists_P_viabChoice_eq_iff (M : ChoiceSys S C) :
    (∃ (Y : Type) (T : Sys S Y), T.adm = M.adm ∧ ∀ D, P (viabChoice T) D = P M D) ↔
      (∀ 𝒟 : Set (Set S), P M (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P M D) ∧ ∀ t ∉ M.adm, P M {t} = ∅ := by
  constructor
  · rintro ⟨Y, T, ha, hP⟩
    simp only [← hP]
    refine ⟨fun 𝒟 => ?_, fun t ht => ?_⟩
    · ext s
      simp only [mem_P_viabChoice_iff, Set.mem_iUnion, Set.mem_sUnion]
      constructor
      · rintro ⟨a, x, t, st, ta, D, hD, tD⟩; exact ⟨D, hD, a, x, t, st, ta, tD⟩
      · rintro ⟨D, hD, a, x, t, st, ta, tD⟩; exact ⟨a, x, t, st, ta, D, hD, tD⟩
    · refine Set.eq_empty_of_forall_notMem fun s hs => ?_
      obtain ⟨_, _, _, _, ta, rfl⟩ := (mem_P_viabChoice_iff T).1 hs
      exact ht (ha ▸ ta)
  · exact fun h => ⟨Unit, _, rfl, fun D => (P_eq_P_viabChoice_singletons h.1 h.2 D).symm⟩

theorem fw_iff_finite_singletons (h : ∀ 𝒟 : Set (Set S), P M (⋃₀ 𝒟) = ⋃ D ∈ 𝒟, P M D) {s : S} (hs : s ∈ M.adm) :
    FW M s ↔ {t | s ∈ P M {t}}.Finite := by
  have hd U : Defeats M U s ↔ {t | s ∈ P M {t}} ⊆ U := by
    rw [← compl_compl U, ← not_mem_P_iff M hs, mem_P_iff_exists_singleton h]
    simp only [not_exists, not_and, Set.subset_def, Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact forall_congr' fun t => ⟨fun h a b => h b a, fun h a b => h b a⟩
  constructor
  · intro hw
    obtain ⟨F, -, hF⟩ := hw _ ((hd _).2 subset_rfl)
    exact F.finite_toSet.subset ((hd _).1 hF)
  · exact fun hf U hU => ⟨hf.toFinset, by simpa using (hd U).1 hU, (hd _).2 (by simp)⟩

end Cascade.ChoiceSystem.Viability
