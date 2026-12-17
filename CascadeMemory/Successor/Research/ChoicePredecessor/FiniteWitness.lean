import Mathlib
import Research.Organized.ViabilityFiniteSuccessors
import COMMISSIONS.«B3-A11».synthesis.critic.Critic

/-!
# Choice-family predecessors and the finite-witness condition (B040)

A *choice system* has an admitted set `adm`, an enabling relation `en s c` saying that choice `c`
is available at state `s`, and a response set `resp s c`.  Its one-step predecessor is

  `P D = {s ∈ adm | ∃ c, en s c ∧ resp s c ⊆ D}`.

`U` *defeats* `s` when every enabled choice at `s` has a response in `U`.  The *finite-witness
condition* at `s` (`FW`) says that every set defeating `s` contains a finite subset defeating `s`.

Main results.
* `fw_iff_codirected`: for admitted `s`, `FW s` holds iff `P` commutes at `s` with the intersection
  of every nonempty codirected family of sets.
* `V_eq_L_of_fw`: if `FW` holds at every point of `L = ⋂ₙ Fₙ` (`F₀ = adm`, `Fₙ₊₁ = P Fₙ`), then the
  greatest post-fixed point `V` of `P` equals `L`.
* `fw_of_finiteBasis`: a finite basis of enabled choices implies `FW`.
* `ViabInstance`: Viab's predecessor is the singleton instance; there `FW s ↔ succSet s` finite,
  recovering `viab_eq_iInter_of_finiteSucc` with a hypothesis localized to `⋂ formedN`.
* `RViabInstance`: RViab is `V` of the full-response-set instance; finite basis ⇒ `RViab = ⋂ₙ Dₙ`.
* Examples: `ExampleCofinite` (FW without finite basis); `ExampleCountable` (FW fails yet `P`
  commutes with every ℕ-indexed intersection at the state); `fw_of_chain` (countable state type:
  ℕ-chain co-continuity at `s` implies `FW s`).

`Sys`, `pre`, `formedN`, `ViabDomain`, `Viab`, `succSet` and their basic lemmas are copied from
`RR18.ViabilityFiniteSuccessors` (exp:3b4f40628651b0b8d5038f1ba2b40792215af987); `RViabDomain`,
`RViab` are copied from `B3A11.Critic` (exp:d35708a54e2d68453a311f4512c5138531eaf393).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace B040.ChoicePredecessor

/-- A choice-family system: admitted states, enabled choices, response set of each choice. -/
structure ChoiceSys (S C : Type) where
  adm : Set S
  en : S → C → Prop
  resp : S → C → Set S

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- The choice-family predecessor `P D = {s ∈ adm | ∃ c enabled, resp s c ⊆ D}`. -/
def P (D : Set S) : Set S := {s | s ∈ M.adm ∧ ∃ c, M.en s c ∧ M.resp s c ⊆ D}

/-- `U` defeats `s`: every enabled choice at `s` has some response in `U`. -/
def Defeats (U : Set S) (s : S) : Prop := ∀ c, M.en s c → (M.resp s c ∩ U).Nonempty

/-- Finite-witness condition at `s`: every set defeating `s` has a finite subset defeating `s`. -/
def FW (s : S) : Prop :=
  ∀ U : Set S, Defeats M U s → ∃ F : Finset S, (↑F : Set S) ⊆ U ∧ Defeats M (↑F) s

/-- Iterates `F₀ = adm`, `Fₙ₊₁ = P Fₙ`. -/
def iter : ℕ → Set S
  | 0 => M.adm
  | n + 1 => P M (iter n)

/-- The finite-horizon limit `L = ⋂ₙ Fₙ`. -/
def L : Set S := ⋂ n, iter M n

/-- The greatest post-fixed point of `P` inside `adm`: union of `D ⊆ adm` with `D ⊆ P D`. -/
def V : Set S := ⋃₀ {D | D ⊆ M.adm ∧ D ⊆ P M D}

/-- A finite basis of enabled choices at `s`: finitely many enabled choices such that every
enabled choice's response set contains the response set of one of them. -/
def HasFiniteBasis (s : S) : Prop :=
  ∃ B : Finset C, (∀ b ∈ B, M.en s b) ∧ ∀ c, M.en s c → ∃ b ∈ B, M.resp s b ⊆ M.resp s c

theorem P_mono {D D' : Set S} (h : D ⊆ D') : P M D ⊆ P M D' :=
  fun _ ⟨hs, c, hc, hr⟩ => ⟨hs, c, hc, hr.trans h⟩

theorem P_sub_adm (D : Set S) : P M D ⊆ M.adm := fun _ h => h.1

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
    exact ⟨fun h D hD => P_mono M (Set.sInter_subset_of_mem hD) h,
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
    have h2 := P_mono M hsub ((hcc 𝒟 hne hdir).2 hall)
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

theorem iter_succ_sub : ∀ n, iter M (n + 1) ⊆ iter M n
  | 0 => P_sub_adm M _
  | n + 1 => P_mono M (iter_succ_sub n)

theorem iter_antitone : Antitone (iter M) := antitone_nat_of_succ_le (iter_succ_sub M)

theorem V_sub_adm : V M ⊆ M.adm := by
  rintro _ ⟨D, ⟨hDa, -⟩, hs⟩
  exact hDa hs

theorem le_V {D : Set S} (hD : D ⊆ P M D) : D ⊆ V M :=
  fun _ hs => ⟨D, ⟨fun _ ht => (hD ht).1, hD⟩, hs⟩

theorem V_post : V M ⊆ P M (V M) := by
  rintro _ ⟨D, ⟨-, hDP⟩, hs⟩
  exact P_mono M (le_V M hDP) (hDP hs)

theorem V_fixed : P M (V M) = V M :=
  Set.Subset.antisymm (le_V M (P_mono M (V_post M))) (V_post M)

theorem V_sub_iter : ∀ n, V M ⊆ iter M n
  | 0 => V_sub_adm M
  | n + 1 => (V_post M).trans (P_mono M (V_sub_iter n))

theorem V_sub_L : V M ⊆ L M := Set.subset_iInter (V_sub_iter M)

/-- Localized: a point of `L` satisfying the finite-witness condition lies in `P L`. -/
theorem mem_P_L_of_fw {s : S} (hsL : s ∈ L M) (hfw : FW M s) : s ∈ P M (L M) :=
  mem_P_iInter_of_fw M hfw (iter M) (iter_antitone M) fun n => Set.mem_iInter.1 hsL (n + 1)

/-- **Corollary.** If the finite-witness condition holds at every point of `L`, then `V = L`. -/
theorem V_eq_L_of_fw (h : ∀ s ∈ L M, FW M s) : V M = L M :=
  (V_sub_L M).antisymm (le_V M fun s hs => mem_P_L_of_fw M hs (h s hs))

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

/-- **Countable state type.** Co-continuity of `P` at `s` along antitone ℕ-chains implies the
finite-witness condition at `s`. -/
theorem fw_of_chain [Countable S] {s : S} (hs : s ∈ M.adm)
    (hchain : ∀ D : ℕ → Set S, Antitone D → (∀ n, s ∈ P M (D n)) → s ∈ P M (⋂ n, D n)) :
    FW M s := by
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
  have h2 := P_mono M hsub h
  rw [mem_P_iff_not_defeats M hs, compl_compl] at h2
  exact h2 hU

/-- For a countable state type, the finite-witness condition at an admitted `s` is equivalent to
co-continuity of `P` at `s` along antitone ℕ-chains. -/
theorem fw_iff_chain [Countable S] {s : S} (hs : s ∈ M.adm) :
    FW M s ↔ ∀ D : ℕ → Set S, Antitone D → (∀ n, s ∈ P M (D n)) → s ∈ P M (⋂ n, D n) :=
  ⟨fun hfw D hD h => mem_P_iInter_of_fw M hfw D hD h, fw_of_chain M hs⟩

end General

/-! ## Specialization (a): Viab, choices = admitted successors -/

namespace ViabInstance

variable {S X : Type}

structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

variable (T : Sys S X)

def pre (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ K}

def formedN : ℕ → Set S
  | 0 => T.adm
  | n + 1 => pre T (formedN n)

def ViabDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D

def Viab : Set S := ⋃₀ {D | ViabDomain T D}

theorem pre_mono {K K' : Set S} (h : K ⊆ K') : pre T K ⊆ pre T K' :=
  fun _ ⟨hs, x, s', hst, hk⟩ => ⟨hs, x, s', hst, h hk⟩

theorem pre_sub_adm (K : Set S) : pre T K ⊆ T.adm := fun _ h => h.1

theorem viab_domain : ViabDomain T (Viab T) := by
  constructor
  · rintro s ⟨D, hD, hs⟩; exact hD.1 hs
  · rintro s ⟨D, hD, hs⟩
    obtain ⟨x, s', h, h'⟩ := hD.2 s hs
    exact ⟨x, s', h, D, hD, h'⟩

theorem viab_largest {D : Set S} (hD : ViabDomain T D) : D ⊆ Viab T :=
  fun _ hs => ⟨D, hD, hs⟩

theorem viab_fixed : pre T (Viab T) = Viab T := by
  apply Set.Subset.antisymm
  · intro s hs
    have hD : ViabDomain T (insert s (Viab T)) := by
      refine ⟨Set.insert_subset hs.1 (viab_domain T).1, ?_⟩
      intro t ht
      rcases ht with rfl | ht
      · obtain ⟨x, s', h, h'⟩ := hs.2
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
      · obtain ⟨x, s', h, h'⟩ := (viab_domain T).2 t ht
        exact ⟨x, s', h, Set.mem_insert_of_mem _ h'⟩
    exact viab_largest T hD (Set.mem_insert _ _)
  · intro s hs
    exact ⟨(viab_domain T).1 hs, (viab_domain T).2 s hs⟩

theorem viab_greatest_fixed {K : Set S} (hK : K ⊆ pre T K) : K ⊆ Viab T :=
  viab_largest T ⟨fun _ hs => (hK hs).1, fun _ hs => (hK hs).2⟩

/-- Admitted successor states of `s`, over all inputs. -/
def succSet (s : S) : Set S := {t | t ∈ T.adm ∧ ∃ x, T.step s x t}

/-- Viab's predecessor as a choice system: a choice is an input together with an admitted
successor; its response set is that singleton. -/
def viabChoice : ChoiceSys S (X × S) where
  adm := T.adm
  en s c := T.step s c.1 c.2 ∧ c.2 ∈ T.adm
  resp _ c := {c.2}

theorem P_viabChoice (D : Set S) : P (viabChoice T) D = pre T (D ∩ T.adm) := by
  ext s
  constructor
  · rintro ⟨hs, ⟨x, t⟩, ⟨hst, ht⟩, hr⟩
    exact ⟨hs, x, t, hst, hr rfl, ht⟩
  · rintro ⟨hs, x, t, hst, htD, ht⟩
    exact ⟨hs, (x, t), ⟨hst, ht⟩, Set.singleton_subset_iff.2 htD⟩

theorem P_viabChoice_of_sub {D : Set S} (hD : D ⊆ T.adm) : P (viabChoice T) D = pre T D := by
  rw [P_viabChoice, Set.inter_eq_left.2 hD]

theorem formedN_sub_adm : ∀ n, formedN T n ⊆ T.adm
  | 0 => le_rfl
  | _ + 1 => pre_sub_adm T _

theorem iter_viabChoice : ∀ n, iter (viabChoice T) n = formedN T n
  | 0 => rfl
  | n + 1 => by
    rw [iter, iter_viabChoice n, P_viabChoice_of_sub T (formedN_sub_adm T n)]
    rfl

theorem L_viabChoice : L (viabChoice T) = ⋂ n, formedN T n := by
  simp only [L, iter_viabChoice]

theorem V_viabChoice : V (viabChoice T) = Viab T := by
  apply Set.Subset.antisymm
  · rintro s ⟨D, ⟨hDa, hDP⟩, hs⟩
    rw [P_viabChoice_of_sub T hDa] at hDP
    exact viab_greatest_fixed T hDP hs
  · apply le_V
    rw [P_viabChoice_of_sub T (viab_domain T).1, viab_fixed]

theorem defeats_viabChoice_iff {U : Set S} {s : S} :
    Defeats (viabChoice T) U s ↔ succSet T s ⊆ U := by
  constructor
  · rintro h t ⟨ht, x, hst⟩
    obtain ⟨u, hu, huU⟩ := h (x, t) ⟨hst, ht⟩
    rw [Set.mem_singleton_iff.1 hu] at huU
    exact huU
  · rintro h ⟨x, t⟩ ⟨hst, ht⟩
    exact ⟨t, rfl, h ⟨ht, x, hst⟩⟩

/-- **3(a).** For Viab's predecessor, the finite-witness condition at `s` is exactly finiteness
of the admitted successor set of `s`. -/
theorem fw_viabChoice_iff (s : S) : FW (viabChoice T) s ↔ (succSet T s).Finite := by
  constructor
  · intro h
    obtain ⟨F, -, hF⟩ := h (succSet T s) ((defeats_viabChoice_iff T).2 le_rfl)
    exact F.finite_toSet.subset ((defeats_viabChoice_iff T).1 hF)
  · intro hfin U hU
    refine ⟨hfin.toFinset, ?_, ?_⟩
    · rw [Set.Finite.coe_toFinset]; exact (defeats_viabChoice_iff T).1 hU
    · rw [defeats_viabChoice_iff, Set.Finite.coe_toFinset]

/-- **Localized finite-successor theorem.** Finitely many admitted successors at each state of
`⋂ formedN` (not every admitted state) suffice for `Viab = ⋂ formedN`. -/
theorem viab_eq_iInter_of_finiteSucc_local
    (h : ∀ s ∈ ⋂ n, formedN T n, (succSet T s).Finite) : Viab T = ⋂ n, formedN T n := by
  rw [← V_viabChoice, ← L_viabChoice]
  exact V_eq_L_of_fw _ fun s hs =>
    (fw_viabChoice_iff T s).2 (h s (by rwa [L_viabChoice] at hs))

/-- `RR18.ViabilityFiniteSuccessors.viab_eq_iInter_of_finiteSucc`, recovered as a corollary. -/
theorem viab_eq_iInter_of_finiteSucc (hfin : ∀ s ∈ T.adm, (succSet T s).Finite) :
    Viab T = ⋂ n, formedN T n :=
  viab_eq_iInter_of_finiteSucc_local T fun s hs => hfin s (Set.mem_iInter.1 hs 0)

end ViabInstance

/-! ## Specialization (b): RViab, choices = enabled inputs, response = full response set -/

namespace RViabInstance

open ViabInstance (Sys)

variable {S X : Type} (T : Sys S X)

/-- Copied from `B3A11.Critic.RViabDomain`. -/
def RViabDomain (D : Set S) : Prop :=
  D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ D

/-- Copied from `B3A11.Critic.RViab`. -/
def RViab : Set S := ⋃₀ {D | RViabDomain T D}

/-- RViab's predecessor as a choice system: a choice is an enabled input; its response set is
the full set of responses (inadmissible ones included). -/
def rviabChoice : ChoiceSys S X where
  adm := T.adm
  en s x := ∃ s', T.step s x s'
  resp s x := {s' | T.step s x s'}

theorem mem_P_rviabChoice_iff (D : Set S) (s : S) :
    s ∈ P (rviabChoice T) D ↔
      s ∈ T.adm ∧ ∃ x, (∃ s', T.step s x s') ∧ ∀ s', T.step s x s' → s' ∈ D :=
  Iff.rfl

theorem rviabDomain_iff {D : Set S} :
    RViabDomain T D ↔ D ⊆ T.adm ∧ D ⊆ P (rviabChoice T) D := by
  constructor
  · rintro ⟨hDa, hD⟩
    exact ⟨hDa, fun s hs => ⟨hDa hs, hD s hs⟩⟩
  · rintro ⟨hDa, hD⟩
    exact ⟨hDa, fun s hs => (hD hs).2⟩

theorem V_rviabChoice : V (rviabChoice T) = RViab T := by
  ext s
  constructor
  · rintro ⟨D, hD, hs⟩; exact ⟨D, (rviabDomain_iff T).2 hD, hs⟩
  · rintro ⟨D, hD, hs⟩; exact ⟨D, (rviabDomain_iff T).1 hD, hs⟩

/-- **3(b).** If at every state of `⋂ₙ Dₙ` finitely many enabled inputs `x₁ … x_k` are such that
every enabled input `x` has some `xⱼ` whose responses are all responses of `x`, then
`RViab = ⋂ₙ Dₙ` (`D₀ = adm`, `Dₙ₊₁ = P Dₙ`). -/
theorem rviab_eq_iInter_of_finiteBasis
    (h : ∀ s ∈ ⋂ n, iter (rviabChoice T) n, ∃ B : Finset X, (∀ y ∈ B, ∃ s', T.step s y s') ∧
      ∀ x, (∃ s', T.step s x s') → ∃ y ∈ B, ∀ s', T.step s y s' → T.step s x s') :
    RViab T = ⋂ n, iter (rviabChoice T) n := by
  rw [← V_rviabChoice]
  exact V_eq_L_of_finiteBasis _ h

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
