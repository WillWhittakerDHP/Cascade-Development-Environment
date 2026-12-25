import Mathlib
import CascadeMemory.ChoiceSystem.Predecessor.Basic
import CascadeMemory.ChoiceSystem.Viability.FormedPresents
import CascadeMemory.ChoiceSystem.Viability.Robust
import CascadeMemory.Withdrawal.Core

/-!
# Choice-family predecessors and the finite-witness condition

The choice systems, their predecessor `P D = {s ∈ adm | ∃ c, en s c ∧ resp s c ⊆ D}`, the iterates
`iter`, the limit `L` and the greatest post-fixed point `V` are those of
`ChoiceSystem/Predecessor/Basic.lean`.

`U` *defeats* `s` when every enabled choice at `s` has a response in `U`.  The *finite-witness
condition* at `s` (`FW`) says that every set defeating `s` contains a finite subset defeating `s`, that is, that the
family of sets defeating `s` is compact in the sense of `Withdrawal.Compact` (`fw_iff_compact`).

* `fw_iff_codirected`: for admitted `s`, `FW s` holds iff `P` commutes at `s` with the intersection
  of every nonempty codirected family of sets.  Nonemptiness cannot be dropped
  (`Examples.Deadlock.empty_family_fails`).
* `V_eq_L_of_fw`: if `FW` holds at every point of `L = ⋂ₙ Fₙ` (`F₀ = adm`, `Fₙ₊₁ = P Fₙ`), then the
  greatest post-fixed point `V` of `P` equals `L`.
* `fw_of_finiteBasis`: a finite basis of enabled choices implies `FW`; the converse fails
  (`Examples.Cofinite`).
* `fw_iff_chain`: on a countable state type, for admitted `s`, `FW s` holds iff `P` commutes at `s` with
  the intersection of every antitone ℕ-chain.  On an uncountable one it can fail although `P` commutes
  with every ℕ-indexed intersection (`Examples.Uncountable` in `ChoiceSystem/Predecessor/Limits.lean`).
* `Examples.Viability`: for `viabChoice T`, whose choices are single admitted successors and whose `V`
  is the viability kernel, `FW s` holds iff `succSet s`, the set of admitted successors of `s` over all inputs, is
  finite.  So the kernel is the intersection of the formed sets when each state of that intersection has finitely
  many admitted successors (`viab_eq_iInter_of_finiteSucc`).

For `rviabChoice T`, whose choices are the enabled inputs with all their responses and whose `V` is
controller-input, nature-response viability, a finite basis at `s` is a finite set of enabled inputs
`x₁ … x_k` such that every enabled input `x` has some `xⱼ` whose responses are all responses of `x`.
`V_eq_L_of_finiteBasis` then says that the `∃ x ∀ s'` kernel is the limit if there is such a set at every
state of `L`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace Cascade.ChoiceSystem.Predecessor

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- `U` defeats `s`: every enabled choice at `s` has some response in `U`. -/
def Defeats (U : Set S) (s : S) : Prop := ∀ c, M.en s c → (M.resp s c ∩ U).Nonempty

/-- Finite-witness condition at `s`: every set defeating `s` has a finite subset defeating `s`. -/
def FW (s : S) : Prop :=
  ∀ U : Set S, Defeats M U s → ∃ F : Finset S, (↑F : Set S) ⊆ U ∧ Defeats M (↑F) s

theorem fw_iff_compact (s : S) : FW M s ↔ Withdrawal.Compact {U | Defeats M U s} := by
  constructor
  · intro h U hU
    obtain ⟨F, hF, hd⟩ := h U hU
    exact ⟨↑F, hF, F.finite_toSet, hd⟩
  · intro h U hU
    obtain ⟨T, hT, hfin, hd⟩ := h U hU
    exact ⟨hfin.toFinset, by simpa using hT, by simpa using hd⟩

/-- A finite basis of enabled choices at `s`: finitely many enabled choices such that every
enabled choice's response set contains the response set of one of them. -/
def HasFiniteBasis (s : S) : Prop :=
  ∃ B : Finset C, (∀ b ∈ B, M.en s b) ∧ ∀ c, M.en s c → ∃ b ∈ B, M.resp s b ⊆ M.resp s c

theorem defeats_mono {U U' : Set S} {s : S} (h : U ⊆ U') (hU : Defeats M U s) :
    Defeats M U' s :=
  fun c hc => (hU c hc).mono (Set.inter_subset_inter_right _ h)

theorem not_mem_P_iff {D : Set S} {s : S} (hs : s ∈ M.adm) :
    s ∉ P M D ↔ Defeats M Dᶜ s := by
  constructor
  · intro h c hc
    by_contra hne
    apply h
    refine ⟨hs, c, hc, fun t ht => ?_⟩
    by_contra htD
    exact hne ⟨t, ht, htD⟩
  · rintro h ⟨-, c, hc, hr⟩
    obtain ⟨t, ht, htD⟩ := h c hc
    exact htD (hr ht)

theorem mem_P_iff_not_defeats {D : Set S} {s : S} (hs : s ∈ M.adm) :
    s ∈ P M D ↔ ¬ Defeats M Dᶜ s := by
  rw [← not_mem_P_iff M hs, not_not]

theorem exists_mem_avoiding {𝒟 : Set (Set S)} (hne : 𝒟.Nonempty) (hdir : DirectedOn (· ⊇ ·) 𝒟)
    (F : Finset S) (hF : (↑F : Set S) ⊆ (⋂₀ 𝒟)ᶜ) : ∃ E ∈ 𝒟, ∀ t ∈ F, t ∉ E := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨E, hE⟩ := hne
    exact ⟨E, hE, by simp⟩
  | insert a F ha ih =>
    have hF' : (↑F : Set S) ⊆ (⋂₀ 𝒟)ᶜ := fun t ht => hF (by simp [Finset.mem_coe.1 ht])
    obtain ⟨E, hE, hEF⟩ := ih hF'
    have haD : a ∉ ⋂₀ 𝒟 := hF (by simp)
    rw [Set.mem_sInter] at haD
    push Not at haD
    obtain ⟨Da, hDa, haDa⟩ := haD
    obtain ⟨E', hE', hE'E, hE'Da⟩ := hdir E hE Da hDa
    refine ⟨E', hE', fun t ht => ?_⟩
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact fun h => haDa (hE'Da h)
    · exact fun h => hEF t ht (hE'E h)

theorem mem_P_sInter_of_fw {s : S} (hfw : FW M s) {𝒟 : Set (Set S)} (hne : 𝒟.Nonempty)
    (hdir : DirectedOn (· ⊇ ·) 𝒟) (h : ∀ D ∈ 𝒟, s ∈ P M D) : s ∈ P M (⋂₀ 𝒟) := by
  obtain ⟨D₀, hD₀⟩ := hne
  have hs : s ∈ M.adm := (h D₀ hD₀).1
  by_contra hn
  rw [not_mem_P_iff M hs] at hn
  obtain ⟨F, hFU, hFdef⟩ := hfw _ hn
  obtain ⟨E, hE, hEF⟩ := exists_mem_avoiding ⟨D₀, hD₀⟩ hdir F hFU
  have hdefE : Defeats M Eᶜ s := defeats_mono M (fun t ht => hEF t ht) hFdef
  exact (not_mem_P_iff M hs).2 hdefE (h E hE)

theorem fw_iff_codirected {s : S} (hs : s ∈ M.adm) :
    FW M s ↔ ∀ 𝒟 : Set (Set S), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 →
      (s ∈ P M (⋂₀ 𝒟) ↔ ∀ D ∈ 𝒟, s ∈ P M D) := by
  classical
  constructor
  · intro hfw 𝒟 hne hdir
    exact ⟨fun h D hD => (P M).mono (Set.sInter_subset_of_mem hD) h,
      mem_P_sInter_of_fw M hfw hne hdir⟩
  · intro hcc U hU
    by_contra hno
    push Not at hno
    let 𝒟 : Set (Set S) := {D | ∃ F : Finset S, (↑F : Set S) ⊆ U ∧ D = (↑F : Set S)ᶜ}
    have hne : 𝒟.Nonempty := ⟨(↑(∅ : Finset S) : Set S)ᶜ, ∅, by simp, rfl⟩
    have hdir : DirectedOn (· ⊇ ·) 𝒟 := by
      rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
      refine ⟨(↑(F ∪ G) : Set S)ᶜ, ⟨F ∪ G, ?_, rfl⟩, ?_, ?_⟩
      · rw [Finset.coe_union]; exact Set.union_subset hF hG
      · show (↑(F ∪ G) : Set S)ᶜ ⊆ (↑F : Set S)ᶜ
        exact Set.compl_subset_compl.2 (by rw [Finset.coe_union]; exact Set.subset_union_left)
      · show (↑(F ∪ G) : Set S)ᶜ ⊆ (↑G : Set S)ᶜ
        exact Set.compl_subset_compl.2 (by rw [Finset.coe_union]; exact Set.subset_union_right)
    have hall : ∀ D ∈ 𝒟, s ∈ P M D := by
      rintro _ ⟨F, hF, rfl⟩
      rw [mem_P_iff_not_defeats M hs, compl_compl]
      exact hno F hF
    have hsub : ⋂₀ 𝒟 ⊆ Uᶜ := by
      intro t ht htU
      have h1 := ht _ ⟨{t}, by simpa using htU, rfl⟩
      simp at h1
    have h2 := (P M).mono hsub ((hcc 𝒟 hne hdir).2 hall)
    rw [mem_P_iff_not_defeats M hs, compl_compl] at h2
    exact h2 hU

theorem mem_P_iInter_of_fw {s : S} (hfw : FW M s) (D : ℕ → Set S) (hD : Antitone D)
    (h : ∀ n, s ∈ P M (D n)) : s ∈ P M (⋂ n, D n) := by
  have hdir : DirectedOn (· ⊇ ·) (Set.range D) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨D (max m n), ⟨_, rfl⟩, hD (le_max_left _ _), hD (le_max_right _ _)⟩
  have h' := mem_P_sInter_of_fw M hfw (Set.range_nonempty D) hdir (by rintro _ ⟨n, rfl⟩; exact h n)
  rwa [Set.sInter_range] at h'

theorem mem_P_L_of_fw {s : S} (hsL : s ∈ L M) (hfw : FW M s) : s ∈ P M (L M) :=
  mem_P_iInter_of_fw M hfw (iter M) (iter_antitone M) fun n => Set.mem_iInter.1 hsL (n + 1)

theorem V_eq_L_of_fw (h : ∀ s ∈ L M, FW M s) : V M = L M :=
  (V_sub_L M).antisymm ((P M).le_gfp fun s hs => mem_P_L_of_fw M hs (h s hs))

theorem fw_of_finiteBasis {s : S} (h : HasFiniteBasis M s) : FW M s := by
  classical
  obtain ⟨B, hBen, hB⟩ := h
  intro U hU
  have hpick : ∀ b ∈ B, ∃ t, t ∈ M.resp s b ∧ t ∈ U := fun b hb => hU b (hBen b hb)
  choose f hf using hpick
  refine ⟨B.attach.image (fun b => f b.1 b.2), ?_, ?_⟩
  · intro t ht
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact (hf b.1 b.2).2
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := hB c hc
    exact ⟨f b hb, hbc (hf b hb).1,
      Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)⟩

theorem V_eq_L_of_finiteBasis (h : ∀ s ∈ L M, HasFiniteBasis M s) : V M = L M :=
  V_eq_L_of_fw M fun s hs => fw_of_finiteBasis M (h s hs)

theorem fw_iff_chain [Countable S] {s : S} (hs : s ∈ M.adm) :
    FW M s ↔ ∀ D : ℕ → Set S, Antitone D → (∀ n, s ∈ P M (D n)) → s ∈ P M (⋂ n, D n) := by
  refine ⟨fun hfw D hD h => mem_P_iInter_of_fw M hfw D hD h, fun hchain => ?_⟩
  intro U hU
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  let G : ℕ → Set S := fun n => {t | t ∈ U ∧ f t < n}
  have hGfin : ∀ n, (G n).Finite := fun n =>
    ((Set.finite_Iio n).preimage hf.injOn).subset fun t ht => ht.2
  by_contra hno
  push Not at hno
  have hall : ∀ n, s ∈ P M (G n)ᶜ := by
    intro n
    rw [mem_P_iff_not_defeats M hs, compl_compl]
    have h1 := hno (hGfin n).toFinset (by rw [Set.Finite.coe_toFinset]; exact fun t ht => ht.1)
    rwa [Set.Finite.coe_toFinset] at h1
  have hanti : Antitone fun n => (G n)ᶜ := fun m n hmn =>
    Set.compl_subset_compl.2 fun t ht => ⟨ht.1, lt_of_lt_of_le ht.2 hmn⟩
  have h := hchain _ hanti hall
  have hsub : (⋂ n, (G n)ᶜ) ⊆ Uᶜ := by
    intro t ht htU
    exact Set.mem_iInter.1 ht (f t + 1) ⟨htU, Nat.lt_succ_self _⟩
  have h2 := (P M).mono hsub h
  rw [mem_P_iff_not_defeats M hs, compl_compl] at h2
  exact h2 hU

end General

/-! ## The viability kernel: choices are admitted successors -/

namespace Examples.Viability

open Viability.FormedPresents (Sys viabChoice)
open ChoiceSystem.Viability (succSet)

variable {S X : Type}

variable (T : Sys S X)

theorem defeats_viabChoice_iff {U : Set S} {s : S} :
    Defeats (viabChoice T) U s ↔ succSet T s ⊆ U := by
  constructor
  · rintro h t ⟨ht, x, hst⟩
    obtain ⟨u, hu, huU⟩ := h (x, t) ⟨hst, ht⟩
    rw [Set.mem_singleton_iff.1 hu] at huU
    exact huU
  · rintro h ⟨x, t⟩ ⟨hst, ht⟩
    exact ⟨t, rfl, h ⟨ht, x, hst⟩⟩

theorem fw_viabChoice_iff (s : S) : FW (viabChoice T) s ↔ (succSet T s).Finite := by
  constructor
  · intro h
    obtain ⟨F, -, hF⟩ := h (succSet T s) ((defeats_viabChoice_iff T).2 le_rfl)
    exact F.finite_toSet.subset ((defeats_viabChoice_iff T).1 hF)
  · intro hfin U hU
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · rw [Set.Finite.coe_toFinset]; exact (defeats_viabChoice_iff T).1 hU
    · rw [defeats_viabChoice_iff, Set.Finite.coe_toFinset]

theorem _root_.Cascade.ChoiceSystem.Viability.viab_eq_iInter_of_finiteSucc
    (hfin : ∀ s ∈ L (viabChoice T), (succSet T s).Finite) : V (viabChoice T) = L (viabChoice T) :=
  V_eq_L_of_fw _ fun s hs => (fw_viabChoice_iff T s).2 (hfin s hs)

end Examples.Viability

/-! ## Finite witnesses without a finite basis -/

namespace Examples.Cofinite

/-- States ℕ, all admitted; at every state every `i : ℕ` is a choice with response set `ℕ ∖ {i}`. -/
def M : ChoiceSys ℕ ℕ where
  adm := Set.univ
  en _ _ := True
  resp _ i := {i}ᶜ

theorem fw (s : ℕ) : FW M s := by
  intro U hU
  obtain ⟨a, -, haU⟩ := hU 0 trivial
  obtain ⟨b, hb, hbU⟩ := hU a trivial
  refine ⟨{a, b}, ?_, ?_⟩
  · intro t ht
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact haU
    · exact hbU
  · intro i _
    by_cases hia : a = i
    · subst hia
      exact ⟨b, hb, by simp⟩
    · exact ⟨a, Set.mem_compl_singleton_iff.2 hia, by simp⟩

theorem no_finiteBasis (s : ℕ) : ¬ HasFiniteBasis M s := by
  rintro ⟨B, -, hB⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset B
  obtain ⟨b, hb, hbc⟩ := hB c trivial
  have hbc' : b = c := by
    by_contra hne
    exact hbc (Set.mem_compl_singleton_iff.2 (Ne.symm hne)) (Set.mem_singleton c)
  exact hc (hbc' ▸ hb)

end Examples.Cofinite

/-! ## Boundary: the nonemptiness hypothesis on `𝒟` cannot be dropped -/

namespace Examples.Deadlock

/-- One admitted state with no enabled choice. -/
def M : ChoiceSys Unit Unit where
  adm := Set.univ
  en _ _ := False
  resp _ _ := Set.univ

theorem fw : FW M () := fun _ _ => ⟨∅, by simp, fun _ hc => hc.elim⟩

theorem empty_family_fails :
    ¬ ((() ∈ P M (⋂₀ (∅ : Set (Set Unit)))) ↔ ∀ D ∈ (∅ : Set (Set Unit)), () ∈ P M D) := by
  intro h
  obtain ⟨-, c, hc, -⟩ := h.2 (fun _ hD => hD.elim)
  exact hc

end Examples.Deadlock

end Cascade.ChoiceSystem.Predecessor
