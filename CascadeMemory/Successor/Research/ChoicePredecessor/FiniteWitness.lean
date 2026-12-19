import Mathlib
import Research.ChoicePredecessor.Basic
import Research.Organized.ViabilityFiniteSuccessors
import Research.Organized.RobustViability

/-!
# Choice-family predecessors and the finite-witness condition (B040)

The choice systems, their predecessor `P D = {s ∈ adm | ∃ c, en s c ∧ resp s c ⊆ D}`, the iterates
`iter`, the limit `L` and the greatest post-fixed point `V` are those of
`Research/ChoicePredecessor/Basic.lean`, which this file imports.

`U` *defeats* `s` when every enabled choice at `s` has a response in `U`.  The *finite-witness
condition* at `s` (`FW`) says that every set defeating `s` contains a finite subset defeating `s`.

Main results.
* `fw_iff_codirected`: for admitted `s`, `FW s` holds iff `P` commutes at `s` with the intersection
  of every nonempty codirected family of sets.
* `V_eq_L_of_fw`: if `FW` holds at every point of `L = ⋂ₙ Fₙ` (`F₀ = adm`, `Fₙ₊₁ = P Fₙ`), then the
  greatest post-fixed point `V` of `P` equals `L`.
* `fw_of_finiteBasis`: a finite basis of enabled choices implies `FW`.
* `ViabInstance`: at A08's `viabChoice T` (the singleton instance, whose `V` is the viability kernel)
  `FW s ↔ succSet s` finite, recovering `RR18.ViabilityFiniteSuccessors.viab_eq_iInter_of_finiteSucc`
  (hypothesis localized to `L`) by a second proof.
* `RViabInstance`: at the A11 critic's `rviabChoice T` (the full-response-set instance, whose `V` is
  controller-input, nature-response viability) a finite basis gives `V = L`.
* Examples: `ExampleCofinite` (FW without finite basis); `ExampleCountable` (FW fails yet `P`
  commutes with every ℕ-indexed intersection at the state); `fw_iff_chain` (countable state type:
  ℕ-chain co-continuity at `s` implies `FW s`).

`Sys` and `viabChoice` are those of `B3A08.Formation`, `succSet` is that of
`RR18.ViabilityFiniteSuccessors`, and `rviabChoice` is that of `B3A11.Critic`
(`Research/Organized/RobustViability.lean`); this file imports them.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace B040.ChoicePredecessor

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- `U` defeats `s`: every enabled choice at `s` has some response in `U`. -/
def Defeats (U : Set S) (s : S) : Prop := ∀ c, M.en s c → (M.resp s c ∩ U).Nonempty

/-- Finite-witness condition at `s`: every set defeating `s` has a finite subset defeating `s`. -/
def FW (s : S) : Prop :=
  ∀ U : Set S, Defeats M U s → ∃ F : Finset S, (↑F : Set S) ⊆ U ∧ Defeats M (↑F) s

/-- A finite basis of enabled choices at `s`: finitely many enabled choices such that every
enabled choice's response set contains the response set of one of them. -/
def HasFiniteBasis (s : S) : Prop :=
  ∃ B : Finset C, (∀ b ∈ B, M.en s b) ∧ ∀ c, M.en s c → ∃ b ∈ B, M.resp s b ⊆ M.resp s c

theorem defeats_mono {U U' : Set S} {s : S} (h : U ⊆ U') (hU : Defeats M U s) :
    Defeats M U' s :=
  fun c hc => (hU c hc).mono (Set.inter_subset_inter_right _ h)

/-- At an admitted state, failing `P D` is the same as being defeated by the complement of `D`. -/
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

/-- In a nonempty codirected family, finitely many points outside the intersection are all
avoided by one member. -/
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

/-- **Forward direction of the characterization.** Under the finite-witness condition at `s`,
membership of `s` in `P D` for every member `D` of a nonempty codirected family gives
membership in `P (⋂₀ 𝒟)`. -/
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

/-- **Exact pointwise characterization.** At an admitted state `s`, the finite-witness condition
holds iff `P` commutes at `s` with the intersection of every nonempty codirected family. -/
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

/-- ℕ-indexed antitone chains: the finite-witness condition at `s` gives co-continuity of `P`
at `s` along every antitone chain. -/
theorem mem_P_iInter_of_fw {s : S} (hfw : FW M s) (D : ℕ → Set S) (hD : Antitone D)
    (h : ∀ n, s ∈ P M (D n)) : s ∈ P M (⋂ n, D n) := by
  have hdir : DirectedOn (· ⊇ ·) (Set.range D) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨D (max m n), ⟨_, rfl⟩, hD (le_max_left _ _), hD (le_max_right _ _)⟩
  have h' := mem_P_sInter_of_fw M hfw (Set.range_nonempty D) hdir (by rintro _ ⟨n, rfl⟩; exact h n)
  rwa [Set.sInter_range] at h'

/-- Localized: a point of `L` satisfying the finite-witness condition lies in `P L`. -/
theorem mem_P_L_of_fw {s : S} (hsL : s ∈ L M) (hfw : FW M s) : s ∈ P M (L M) :=
  mem_P_iInter_of_fw M hfw (iter M) (iter_antitone M) fun n => Set.mem_iInter.1 hsL (n + 1)

/-- **Corollary.** If the finite-witness condition holds at every point of `L`, then `V = L`. -/
theorem V_eq_L_of_fw (h : ∀ s ∈ L M, FW M s) : V M = L M :=
  (V_sub_L M).antisymm ((P M).le_gfp fun s hs => mem_P_L_of_fw M hs (h s hs))

/-- A finite basis of enabled choices implies the finite-witness condition. -/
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

/-- Under a finite basis at every point of `L`, `V = L`. -/
theorem V_eq_L_of_finiteBasis (h : ∀ s ∈ L M, HasFiniteBasis M s) : V M = L M :=
  V_eq_L_of_fw M fun s hs => fw_of_finiteBasis M (h s hs)

/-- **Countable state type.** The finite-witness condition at an admitted `s` is equivalent to
co-continuity of `P` at `s` along antitone ℕ-chains: co-continuity along ℕ-chains implies the
finite-witness condition (the converse holds for every state type, `mem_P_iInter_of_fw`). -/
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

/-! ## Specialization (a): the viability kernel (A08's `viabChoice`), choices = admitted successors -/

namespace ViabInstance

open B3A08.Formation (Sys viabChoice)
open RR18.ViabilityFiniteSuccessors (succSet)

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

/-- **3(a).** For the viability predecessor (A08's `viabChoice`), the finite-witness condition at `s`
is exactly finiteness of the admitted successor set of `s`. -/
theorem fw_viabChoice_iff (s : S) : FW (viabChoice T) s ↔ (succSet T s).Finite := by
  constructor
  · intro h
    obtain ⟨F, -, hF⟩ := h (succSet T s) ((defeats_viabChoice_iff T).2 le_rfl)
    exact F.finite_toSet.subset ((defeats_viabChoice_iff T).1 hF)
  · intro hfin U hU
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · rw [Set.Finite.coe_toFinset]; exact (defeats_viabChoice_iff T).1 hU
    · rw [defeats_viabChoice_iff, Set.Finite.coe_toFinset]

/-- **Localized finite-successor theorem**, recovered from the finite-witness condition.  Finitely
many admitted successors at each state of the limit `L` (not every admitted state) suffice for the
viability kernel to be the limit: this is the statement of
`RR18.ViabilityFiniteSuccessors.viab_eq_iInter_of_finiteSucc`, proved here a second way, through
`V_eq_L_of_fw` for the viability choice system. -/
example (h : ∀ s ∈ L (viabChoice T), (succSet T s).Finite) : V (viabChoice T) = L (viabChoice T) :=
  V_eq_L_of_fw _ fun s hs => (fw_viabChoice_iff T s).2 (h s hs)

end ViabInstance

/-! ## Specialization (b): controller-input, nature-response viability (choices = enabled inputs,
response = full response set) -/

namespace RViabInstance

open B3A08.Formation (Sys)
open B3A11.Critic (rviabChoice)

variable {S X : Type} (T : Sys S X)

theorem mem_P_rviabChoice_iff (D : Set S) (s : S) :
    s ∈ P (rviabChoice T) D ↔
      s ∈ T.adm ∧ ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ D :=
  Iff.rfl

/-- **3(b).** If at every state of the limit `L` finitely many enabled inputs `x₁ … x_k` are such
that every enabled input `x` has some `xⱼ` whose responses are all responses of `x`, then the
`∃ x ∀ s'` kernel is the limit (`D₀ = adm`, `Dₙ₊₁ = P Dₙ`). -/
theorem rviab_eq_iInter_of_finiteBasis
    (h : ∀ s ∈ L (rviabChoice T), ∃ B : Finset X, (∀ y ∈ B, ∃ s', T.step s y s') ∧
      ∀ x, (∃ s', T.step s x s') → ∃ y ∈ B, ∀ s', T.step s y s' → T.step s x s') :
    V (rviabChoice T) = L (rviabChoice T) :=
  V_eq_L_of_finiteBasis _ h

end RViabInstance

/-! ## Example 4(a): finite witnesses without a finite basis -/

namespace ExampleCofinite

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

end ExampleCofinite

/-! ## Example 4(b): ℕ-chain co-continuity without finite witnesses -/

namespace ExampleCountable

/-- States ℝ, all admitted; a choice is a countable set `A`, with response set `Aᶜ`. -/
def M : ChoiceSys ℝ (Set ℝ) where
  adm := Set.univ
  en _ A := A.Countable
  resp _ A := Aᶜ

theorem defeats_iff (U : Set ℝ) (s : ℝ) : Defeats M U s ↔ ¬ U.Countable := by
  constructor
  · intro h hU
    obtain ⟨t, ht, htU⟩ := h U hU
    exact ht htU
  · intro h A hA
    by_contra hne
    apply h
    refine hA.mono fun t htU => ?_
    by_contra htA
    exact hne ⟨t, htA, htU⟩

theorem mem_P_iff (D : Set ℝ) (s : ℝ) : s ∈ P M D ↔ Dᶜ.Countable := by
  rw [mem_P_iff_not_defeats M (Set.mem_univ s), defeats_iff, not_not]

theorem not_fw (s : ℝ) : ¬ FW M s := by
  intro h
  obtain ⟨F, -, hF⟩ := h Set.univ ((defeats_iff _ s).2 Cardinal.not_countable_real)
  exact (defeats_iff _ s).1 hF F.countable_toSet

/-- `P` commutes at every state with the intersection of every ℕ-indexed family (antitone or not). -/
theorem mem_P_iInter (s : ℝ) (D : ℕ → Set ℝ) (h : ∀ n, s ∈ P M (D n)) :
    s ∈ P M (⋂ n, D n) := by
  simp only [mem_P_iff] at h ⊢
  rw [Set.compl_iInter]
  exact Set.countable_iUnion h

/-- Consequently codirected co-continuity fails at every state (by `fw_iff_codirected`). -/
theorem not_codirected (s : ℝ) : ¬ ∀ 𝒟 : Set (Set ℝ), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 →
    (s ∈ P M (⋂₀ 𝒟) ↔ ∀ D ∈ 𝒟, s ∈ P M D) :=
  fun h => not_fw s ((fw_iff_codirected M (Set.mem_univ s)).2 h)

end ExampleCountable

/-! ## Boundary: the nonemptiness hypothesis on `𝒟` cannot be dropped -/

namespace ExampleDeadlock

/-- One admitted state with no enabled choice. -/
def M : ChoiceSys Unit Unit where
  adm := Set.univ
  en _ _ := False
  resp _ _ := Set.univ

theorem fw : FW M () := fun _ _ => ⟨∅, by simp, fun _ hc => hc.elim⟩

/-- For the empty family the commutation fails, although `FW` holds. -/
theorem empty_family_fails :
    ¬ ((() ∈ P M (⋂₀ (∅ : Set (Set Unit)))) ↔ ∀ D ∈ (∅ : Set (Set Unit)), () ∈ P M D) := by
  intro h
  obtain ⟨-, c, hc, -⟩ := h.2 (fun _ hD => hD.elim)
  exact hc

end ExampleDeadlock

end B040.ChoicePredecessor
