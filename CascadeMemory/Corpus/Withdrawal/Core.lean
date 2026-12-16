import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

/-!
# Withdrawal · the survival criterion for an upward-closed family

`U` is a family of sets of premises: the sets that suffice for something (to exclude an answer, to warrant a
response, to resolve a demand).  All that is used of `U` is that it is upward closed.  A **ground** is a minimal
member; `Grounds U C` are the grounds inside a stock `C`.  Withdrawing `Y` from `C` leaves `C \ Y`.

No Cascade object appears here.  `Exclusion` and `Resolution` supply the two families this subject is about.
-/

namespace Corpus.Withdrawal

variable {α : Type}

/-- A **ground** of `U`: a member no proper subset of which is a member. -/
def IsGround (U : Set (Set α)) (S : Set α) : Prop := S ∈ U ∧ ∀ T, T ⊂ S → T ∉ U

/-- The grounds of `U` that lie inside the stock `C`. -/
def Grounds (U : Set (Set α)) (C : Set α) : Set (Set α) := {S | S ⊆ C ∧ IsGround U S}

/-- **Minimal-ground completeness** on `C`: every member of `U` inside `C` contains a ground. -/
def MinComplete (U : Set (Set α)) (C : Set α) : Prop := ∀ T ⊆ C, T ∈ U → ∃ S ⊆ T, IsGround U S

/-- Membership in `U` is finitely witnessed. -/
def Compact (U : Set (Set α)) : Prop := ∀ T ∈ U, ∃ T₀ ⊆ T, T₀.Finite ∧ T₀ ∈ U

/-! ## What survives needs no hypothesis -/

/-- **The grounds left after a withdrawal are exactly the grounds that avoid it.**  No hypothesis on `U`. -/
theorem grounds_sdiff (U : Set (Set α)) (C Y : Set α) :
    Grounds U (C \ Y) = {S | S ∈ Grounds U C ∧ Disjoint S Y} := by
  ext S
  simp only [Grounds, Set.mem_ofPred_eq, Set.subset_sdiff]
  tauto

/-- The grounds inside a smaller stock are the grounds that lie inside it. -/
theorem grounds_sub (U : Set (Set α)) {C C' : Set α} (h : C' ⊆ C) :
    Grounds U C' = {S | S ∈ Grounds U C ∧ S ⊆ C'} := by
  ext S
  simp only [Grounds, Set.mem_ofPred_eq]
  exact ⟨fun hS => ⟨⟨hS.1.trans h, hS.2⟩, hS.1⟩, fun hS => ⟨hS.2, hS.1.2⟩⟩

/-- A ground that avoids the withdrawal keeps membership.  Only upward closure is used. -/
theorem survives_of_ground {U : Set (Set α)} (hU : IsUpperSet U) {C Y S : Set α}
    (hS : S ∈ Grounds U C) (hY : Disjoint S Y) : C \ Y ∈ U :=
  hU (Set.subset_sdiff.2 ⟨hS.1, hY⟩) hS.2.1

/-! ## Whether what survives suffices is minimal-ground completeness -/

/-- **Membership inside a complete stock is containing a ground.** -/
theorem mem_iff_ground_sub {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C)
    {T : Set α} (hT : T ⊆ C) : T ∈ U ↔ ∃ S ∈ Grounds U C, S ⊆ T := by
  constructor
  · intro h
    obtain ⟨S, hST, hS⟩ := hc T hT h
    exact ⟨S, ⟨hST.trans hT, hS⟩, hST⟩
  · rintro ⟨S, hS, hST⟩
    exact hU hST hS.2.1

/-- **The survival criterion.**  On a minimal-ground complete stock, membership survives the withdrawal of
`Y` exactly when some ground avoids `Y`. -/
theorem survives_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (Y : Set α) :
    C \ Y ∈ U ↔ ∃ S ∈ Grounds U C, Disjoint S Y := by
  rw [mem_iff_ground_sub hU hc Set.sdiff_subset]
  exact ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, (Set.subset_sdiff.1 h).2⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS, Set.subset_sdiff.2 ⟨hS.1, h⟩⟩⟩

/-- **The hitting form.**  A withdrawal destroys membership exactly when it meets every ground. -/
theorem dies_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (Y : Set α) :
    C \ Y ∉ U ↔ ∀ S ∈ Grounds U C, (S ∩ Y).Nonempty := by
  rw [survives_iff hU hc]
  simp only [not_exists, not_and, Set.not_disjoint_iff_nonempty_inter]

/-- **Completeness is exactly what the criterion asks.**  For an upward-closed family, the survival
criterion holds for every withdrawal from `C` if and only if `C` is minimal-ground complete. -/
theorem minComplete_iff_survives {U : Set (Set α)} (hU : IsUpperSet U) (C : Set α) :
    MinComplete U C ↔ ∀ Y, C \ Y ∈ U → ∃ S ∈ Grounds U C, Disjoint S Y := by
  constructor
  · intro hc Y; exact (survives_iff hU hc Y).1
  · intro h T hT hTU
    have e : C \ (C \ T) = T := by rw [Set.sdiff_sdiff_cancel_left hT]
    obtain ⟨S, hS, hd⟩ := h (C \ T) (by rw [e]; exact hTU)
    refine ⟨S, fun x hx => ?_, hS.2⟩
    by_contra hxT
    exact Set.disjoint_left.1 hd hx ⟨hS.1 hx, hxT⟩

/-- **Single withdrawal.**  On a complete stock, the stock with `p` alone removed is not a member exactly
when `p` lies in every ground inside the stock. -/
theorem single_dies_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (p : α) :
    C \ {p} ∉ U ↔ ∀ S ∈ Grounds U C, p ∈ S := by
  rw [dies_iff hU hc]
  simp only [Set.inter_singleton_nonempty]

/-- Completeness passes to smaller stocks. -/
theorem MinComplete.mono {U : Set (Set α)} {C C' : Set α} (hc : MinComplete U C) (h : C' ⊆ C) :
    MinComplete U C' := fun T hT => hc T (hT.trans h)

/-! ## Where completeness comes from -/

theorem exists_ground_of_finset (U : Set (Set α)) (F : Finset α) (hF : (↑F : Set α) ∈ U) :
    ∃ S ⊆ (↑F : Set α), IsGround U S := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases hmin : ∀ T, T ⊂ (↑F : Set α) → T ∉ U
    · exact ⟨↑F, subset_rfl, hF, hmin⟩
    · push Not at hmin
      obtain ⟨T, hT, hTU⟩ := hmin
      have hfin : T.Finite := F.finite_toSet.subset hT.subset
      have e : (↑hfin.toFinset : Set α) = T := hfin.coe_toFinset
      obtain ⟨S, hS, hg⟩ := ih hfin.toFinset (by rw [← Finset.coe_ssubset, e]; exact hT) (by rw [e]; exact hTU)
      exact ⟨S, (e ▸ hS).trans hT.subset, hg⟩

/-- **A finite member contains a ground.** -/
theorem exists_ground_of_finite (U : Set (Set α)) {T : Set α} (hfin : T.Finite) (hT : T ∈ U) :
    ∃ S ⊆ T, IsGround U S := by
  have e : (↑hfin.toFinset : Set α) = T := hfin.coe_toFinset
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finset U hfin.toFinset (by rw [e]; exact hT)
  exact ⟨S, e ▸ hS, hg⟩

/-- **Finite stocks are complete.** -/
theorem minComplete_of_finite (U : Set (Set α)) {C : Set α} (hC : C.Finite) : MinComplete U C :=
  fun _ hT hTU => exists_ground_of_finite U (hC.subset hT) hTU

/-- **Compact families are complete on every stock.** -/
theorem minComplete_of_compact {U : Set (Set α)} (hU : Compact U) (C : Set α) : MinComplete U C := by
  intro T _ hTU
  obtain ⟨T₀, hT₀, hfin, hT₀U⟩ := hU T hTU
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finite U hfin hT₀U
  exact ⟨S, hS.trans hT₀, hg⟩

end Corpus.Withdrawal
