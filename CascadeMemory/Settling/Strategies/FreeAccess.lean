import CascadeMemory.Settling.Strategies.Settleability

/-!
# From a strategy for each case to one for all, with finite access

A strategy with at most `n` tests from `A` along any branch that succeeds on `x` has a certificate: a set of at most `n`
tests of `A` such that one response serves every case that agrees with `x` on them (`certificate_of_settlesAt_card`).
Conversely, reading the tests of such a set in order and then giving that response succeeds on `x`
(`exists_settlesAt_iff`).

If every case has a successful strategy with tests from a finite set `A`, and some response exists, then reading every
test of `A` and answering settles the family, within `A.card` readings (`settleable_of_pointSettleable`).  So
pointwise and uniform settleability coincide once the allowance is at least `A.card`
(`pointSettleable_iff_settleable_of_card_le`).
-/

namespace Cascade.Settling.FreeAccess

open Settling _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

theorem certificate_of_settlesAt_card (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Tree ι O Y) (n : ℕ) (Γ : Set X) (x : X), σ.Within A n → settlesAt R t σ Γ x →
      ∃ F : Finset ι, ↑F ⊆ A ∧ F.card ≤ n ∧
        ∃ y, ∀ x' ∈ Γ, (∀ i ∈ F, t i x' = t i x) → R x' y := by
  classical
  intro σ
  induction σ with
  | done y => exact fun _ _ _ _ h => ⟨∅, by simp, by simp, y, fun x' hx' _ => h x' hx'⟩
  | ask i k ih =>
    intro n Γ x hw h
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨hiA, hk⟩ := hw
      obtain ⟨F, hFA, hFn, y, hy⟩ := ih (t i x) n _ x (hk _) h
      refine ⟨insert i F, ?_, (Finset.card_insert_le i F).trans (by omega), y,
        fun x' hx' hag => hy x' ⟨hx', hag i (Finset.mem_insert_self _ _)⟩
          fun j hj => hag j (Finset.mem_insert_of_mem hj)⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset hiA hFA

/-- Read the tests of `L` in order whatever the outcomes, then answer `y`. -/
abbrev readThen (L : List ι) (y : Y) : Tree ι O Y :=
  Tree.ofList L fun _ => y

theorem readThen_within (J : Set ι) (y : Y) :
    ∀ L : List ι, (∀ i ∈ L, i ∈ J) → (readThen (O := O) L y).Within J L.length
  | [], _ => trivial
  | i :: L, h => ⟨h i List.mem_cons_self,
      fun _ => readThen_within J y L (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem settlesAt_readThen (R : X → Y → Prop) (t : ι → X → O) (y : Y) (x : X) :
    ∀ (L : List ι) (Γ : Set X),
      settlesAt R t (readThen L y) Γ x ↔ ∀ x' ∈ Γ, (∀ i ∈ L, t i x' = t i x) → R x' y
  | [], Γ => by simp [Tree.ofList, settlesAt]
  | i :: L, Γ => by
      simp only [Tree.ofList, settlesAt]
      rw [settlesAt_readThen R t y x L]
      constructor
      · intro h x' hx' hag
        exact h x' ⟨hx', hag i List.mem_cons_self⟩ fun j hj => hag j (List.mem_cons_of_mem _ hj)
      · rintro h x' ⟨hx', hi⟩ hag
        refine h x' hx' fun j hj => ?_
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hi
        · exact hag j hj

theorem exists_settlesAt_iff {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X} {x : X} :
    (∃ σ : Tree ι O Y, σ.Within A n ∧ settlesAt R t σ Γ x) ↔
      ∃ F : Finset ι, ↑F ⊆ A ∧ F.card ≤ n ∧ ∃ y, ∀ x' ∈ Γ, (∀ i ∈ F, t i x' = t i x) → R x' y := by
  refine ⟨fun ⟨σ, hw, h⟩ => certificate_of_settlesAt_card R t A σ n Γ x hw h, fun ⟨F, hF, hn, y, hy⟩ => ?_⟩
  refine ⟨readThen F.toList y, within_mono subset_rfl _ (by simpa using hn)
    (readThen_within A y F.toList fun i hi => hF (by simpa using hi)), ?_⟩
  simpa [settlesAt_readThen] using hy

theorem settleable_readAll [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    (L : List ι) : (∀ i ∈ L, i ∈ A) → ∀ (Γ : Set X),
      (∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ L, t i x' = t i x) → R x' y) →
      Settleable R t A L.length Γ := by
  induction L with
  | nil =>
    intro _ Γ h
    rw [List.length_nil, settleable_zero_iff, mem_mentionSome_iff]
    rcases Γ.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · exact ⟨Classical.arbitrary Y, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨y, hy⟩ := h x hx
      exact ⟨y, fun x' hx' => hy x' hx' (fun i hi => (List.not_mem_nil hi).elim)⟩
  | cons i L ih =>
    intro hL Γ h
    rw [List.length_cons, settleable_succ_iff]
    right
    refine ⟨i, hL i List.mem_cons_self, fun o => ?_⟩
    apply ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    rintro x ⟨hx, hxo⟩
    obtain ⟨y, hy⟩ := h x hx
    refine ⟨y, fun x' hx' hag => hy x' hx'.1 ?_⟩
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [hx'.2, hxo]
    · exact hag j hj

theorem settleable_of_pointSettleable [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) :
    PointSettleable R t (↑A : Set ι) n Γ → Settleable R t (↑A : Set ι) A.card Γ := by
  intro h
  rw [← Finset.length_toList]
  apply settleable_readAll R t (↑A : Set ι) A.toList (fun i hi => Finset.mem_coe.2
    (Finset.mem_toList.1 hi))
  intro x hx
  obtain ⟨σ, hw, hs⟩ := h x hx
  obtain ⟨F, hF, -, y, hy⟩ := certificate_of_settlesAt_card R t (↑A : Set ι) σ n Γ x hw hs
  exact ⟨y, fun x' hx' hag => hy x' hx' fun i hi => hag i (Finset.mem_toList.2 (Finset.mem_coe.1 (hF hi)))⟩

theorem pointSettleable_iff_settleable_of_card_le [Nonempty Y] (R : X → Y → Prop)
    (t : ι → X → O) (A : Finset ι) (n : ℕ) (Γ : Set X) (hn : A.card ≤ n) :
    PointSettleable R t (↑A : Set ι) n Γ ↔ Settleable R t (↑A : Set ι) n Γ :=
  ⟨fun h => settleable_mono R t subset_rfl hn subset_rfl
      (settleable_of_pointSettleable R t A n Γ h),
    settleable_pointSettleable R t _ n Γ⟩

/-- Three cases, each settleable by a strategy with one reading, are settled by one strategy with three readings. -/
example : Settleable Examples.PointVersusUniform.R Examples.PointVersusUniform.t
    (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) 3
    (Set.univ : Set (Fin 3)) := by
  have h := settleable_of_pointSettleable Examples.PointVersusUniform.R Examples.PointVersusUniform.t
    Finset.univ 1 Set.univ
    (by rw [Finset.coe_univ]; exact Examples.PointVersusUniform.point)
  simpa using h

end Cascade.Settling.FreeAccess
