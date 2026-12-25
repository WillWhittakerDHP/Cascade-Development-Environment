import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card

/-!
# Withdrawal: the survival criterion for an upward-closed family

`U` is a family of sets of premises.  A **ground** is a minimal member; `Grounds U C` are the grounds inside a stock
`C`.  Withdrawing `Y` from `C` leaves `C \ Y`.

* The grounds left after a withdrawal are those that avoid it, for every `U` (`grounds_sdiff`).
* For an upward-closed `U` and a stock in which every member contains a ground (`MinComplete`), membership survives a
  withdrawal exactly when some ground avoids it (`survives_iff`).  This holds for every withdrawal only for such stocks
  (`minComplete_iff_survives`).  Finite stocks are complete (`minComplete_of_finite`), and every stock is when
  membership is finitely witnessed (`minComplete_of_compact`).
* On a complete stock an element lies in some ground of an upward-closed `U` exactly when adding it to some part of the
  stock without it leads into `U` (`mem_ground_iff_insert`).
* Two stocks have the same future when every restriction leaves both in `U` or both outside.  This is the coarsest
  relation that preserves membership and is stable under restriction (`le_sameFuture`).  For an upward-closed `U` and
  complete stocks it is having the same grounds (`sameFuture_iff_grounds_eq`), and a stock is complete exactly when the
  grounds determine the futures of its parts (`minComplete_iff_grounds_determine_future`).
* Two stocks, each with its own family, have the same grounds as soon as they agree after every restriction, whatever
  the families (`grounds_eq_of_future_iff`).  For upward-closed families and complete stocks the converse holds
  (`future_iff_grounds_eq`).
-/

namespace Cascade.Withdrawal

variable {α : Type}

/-- A **ground** of `U`: a member no proper subset of which is a member.  The grounds are the minimal members of `U`
for inclusion (`Inquiry.RestrictionFutures.MeetFutures.isGround_iff_minimal`), that is, the elements of
`Family.UpperSets.Boundary.minimals U`. -/
def IsGround (U : Set (Set α)) (S : Set α) : Prop := S ∈ U ∧ ∀ T, T ⊂ S → T ∉ U

/-- The grounds of `U` that lie inside the stock `C`. -/
def Grounds (U : Set (Set α)) (C : Set α) : Set (Set α) := {S | S ⊆ C ∧ IsGround U S}

/-- **Minimal-ground completeness** on `C`: every member of `U` inside `C` contains a ground. -/
def MinComplete (U : Set (Set α)) (C : Set α) : Prop := ∀ T ⊆ C, T ∈ U → ∃ S ⊆ T, IsGround U S

/-- Membership in `U` is finitely witnessed. -/
def Compact (U : Set (Set α)) : Prop := ∀ T ∈ U, ∃ T₀ ⊆ T, T₀.Finite ∧ T₀ ∈ U

/-! ## What survives needs no hypothesis -/

theorem grounds_sdiff (U : Set (Set α)) (C Y : Set α) :
    Grounds U (C \ Y) = {S | S ∈ Grounds U C ∧ Disjoint S Y} := by
  ext S
  simp only [Grounds, Set.mem_ofPred_eq, Set.subset_sdiff]
  tauto

theorem grounds_inter (U : Set (Set α)) (C E : Set α) : Grounds U (C ∩ E) = Grounds U C ∩ {S | S ⊆ E} := by
  ext S
  simp only [Grounds, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_inter_iff]
  tauto

theorem survives_of_ground {U : Set (Set α)} (hU : IsUpperSet U) {C Y S : Set α}
    (hS : S ∈ Grounds U C) (hY : Disjoint S Y) : C \ Y ∈ U :=
  hU (Set.subset_sdiff.2 ⟨hS.1, hY⟩) hS.2.1

/-! ## The survival criterion and minimal-ground completeness -/

theorem mem_iff_ground_sub {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C)
    {T : Set α} (hT : T ⊆ C) : T ∈ U ↔ ∃ S ∈ Grounds U C, S ⊆ T := by
  constructor
  · intro h
    obtain ⟨S, hST, hS⟩ := hc T hT h
    exact ⟨S, ⟨hST.trans hT, hS⟩, hST⟩
  · rintro ⟨S, hS, hST⟩
    exact hU hST hS.2.1

theorem mem_ground_iff_insert {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) {p : α} :
    (∃ S ∈ Grounds U C, p ∈ S) ↔ ∃ B, insert p B ⊆ C ∧ p ∉ B ∧ insert p B ∈ U ∧ B ∉ U := by
  constructor
  · rintro ⟨S, ⟨hSC, hS⟩, hp⟩
    refine ⟨S \ {p}, ?_, fun h => h.2 rfl, ?_, hS.2 _ (Set.sdiff_singleton_ssubset.2 hp)⟩ <;>
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp]
    exacts [hSC, hS.1]
  · rintro ⟨B, hBC, -, hx, hB⟩
    obtain ⟨S, hS, hSB⟩ := (mem_iff_ground_sub hU hc hBC).1 hx
    exact ⟨S, hS, by_contra fun h => hB (hU ((Set.subset_insert_iff_of_notMem h).1 hSB) hS.2.1)⟩

theorem survives_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (Y : Set α) :
    C \ Y ∈ U ↔ ∃ S ∈ Grounds U C, Disjoint S Y := by
  rw [mem_iff_ground_sub hU hc Set.sdiff_subset]
  exact ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, (Set.subset_sdiff.1 h).2⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS, Set.subset_sdiff.2 ⟨hS.1, h⟩⟩⟩

theorem dies_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (Y : Set α) :
    C \ Y ∉ U ↔ ∀ S ∈ Grounds U C, (S ∩ Y).Nonempty := by
  rw [survives_iff hU hc]
  simp only [not_exists, not_and, Set.not_disjoint_iff_nonempty_inter]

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

theorem single_dies_iff {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} (hc : MinComplete U C) (p : α) :
    C \ {p} ∉ U ↔ ∀ S ∈ Grounds U C, p ∈ S := by
  rw [dies_iff hU hc]
  simp only [Set.inter_singleton_nonempty]

theorem MinComplete.mono {U : Set (Set α)} {C C' : Set α} (hc : MinComplete U C) (h : C' ⊆ C) :
    MinComplete U C' := fun T hT => hc T (hT.trans h)

/-! ## Stocks with the same future

Restricting a stock to `E` leaves `C ∩ E`; withdrawing `Y` leaves `C \ Y = C ∩ Yᶜ`.  Agreement after every restriction
and agreement after every withdrawal are one relation (`sameFuture_iff_sdiff`), the same for the family and for its
complement (`sameFuture_compl`). -/

/-- `Γ` and `Γ'` have the **same future** for `U`: every restriction leaves both in `U` or both outside. -/
def SameFuture (U : Set (Set α)) (Γ Γ' : Set α) : Prop := ∀ E : Set α, (Γ ∩ E ∈ U ↔ Γ' ∩ E ∈ U)

theorem sameFuture_equivalence (U : Set (Set α)) : Equivalence (SameFuture U) :=
  ⟨fun _ _ => Iff.rfl, fun h E => (h E).symm, fun h h' E => (h E).trans (h' E)⟩

theorem SameFuture.mem_iff {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ') : Γ ∈ U ↔ Γ' ∈ U := by
  simpa using h Set.univ

theorem SameFuture.inter {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ') (E : Set α) :
    SameFuture U (Γ ∩ E) (Γ' ∩ E) := by
  intro F
  simpa only [Set.inter_assoc] using h (E ∩ F)

theorem le_sameFuture {U : Set (Set α)} {R : Set α → Set α → Prop}
    (ha : ∀ Γ Γ', R Γ Γ' → (Γ ∈ U ↔ Γ' ∈ U))
    (hb : ∀ Γ Γ' E, R Γ Γ' → R (Γ ∩ E) (Γ' ∩ E)) :
    ∀ Γ Γ', R Γ Γ' → SameFuture U Γ Γ' :=
  fun _ _ h E => ha _ _ (hb _ _ E h)

theorem sameFuture_iff_sdiff {U : Set (Set α)} {Γ Γ' : Set α} :
    SameFuture U Γ Γ' ↔ ∀ Y, (Γ \ Y ∈ U ↔ Γ' \ Y ∈ U) :=
  ⟨fun h Y => by simpa only [Set.sdiff_eq] using h Yᶜ,
    fun h E => by simpa only [Set.sdiff_eq, compl_compl] using h Eᶜ⟩

theorem sameFuture_compl {U : Set (Set α)} {Γ Γ' : Set α} : SameFuture Uᶜ Γ Γ' ↔ SameFuture U Γ Γ' :=
  forall_congr' fun _ => not_iff_not

theorem grounds_eq_of_future_iff {U₁ U₂ : Set (Set α)} {C₁ C₂ : Set α}
    (h : ∀ E, C₁ ∩ E ∈ U₁ ↔ C₂ ∩ E ∈ U₂) : Grounds U₁ C₁ = Grounds U₂ C₂ := by
  have key {U₁ U₂ : Set (Set α)} {C₁ C₂ : Set α} (h : ∀ E, C₁ ∩ E ∈ U₁ ↔ C₂ ∩ E ∈ U₂) :
      Grounds U₁ C₁ ⊆ Grounds U₂ C₂ := by
    rintro S ⟨hSC, hS, hmin⟩
    have h₂ : C₂ ∩ S ∈ U₂ := (h S).1 (by rwa [Set.inter_eq_right.2 hSC])
    have hS₂ : S ⊆ C₂ := by
      by_contra hn
      refine hmin (C₂ ∩ S) ⟨Set.inter_subset_right, fun k => hn (k.trans Set.inter_subset_left)⟩ ?_
      rw [← Set.inter_eq_right.2 (Set.inter_subset_right.trans hSC : C₂ ∩ S ⊆ C₁), h]
      rwa [← Set.inter_assoc, Set.inter_self]
    refine ⟨hS₂, by rwa [← Set.inter_eq_right.2 hS₂], fun T hT hTU => hmin T hT ?_⟩
    rw [← Set.inter_eq_right.2 (hT.subset.trans hSC), h]
    rwa [Set.inter_eq_right.2 (hT.subset.trans hS₂)]
  exact (key h).antisymm (key fun E => (h E).symm)

theorem future_iff_grounds_eq {U₁ U₂ : Set (Set α)} {C₁ C₂ : Set α} (hU₁ : IsUpperSet U₁) (hU₂ : IsUpperSet U₂)
    (h₁ : MinComplete U₁ C₁) (h₂ : MinComplete U₂ C₂) :
    (∀ E, C₁ ∩ E ∈ U₁ ↔ C₂ ∩ E ∈ U₂) ↔ Grounds U₁ C₁ = Grounds U₂ C₂ := by
  refine ⟨grounds_eq_of_future_iff, fun h E => ?_⟩
  have key {U : Set (Set α)} {C : Set α} (hU : IsUpperSet U) (hc : MinComplete U C) :
      C ∩ E ∈ U ↔ ∃ S ∈ Grounds U C, S ⊆ E := by
    rw [mem_iff_ground_sub hU hc Set.inter_subset_left]
    exact exists_congr fun S => and_congr_right fun hS => by simp [hS.1]
  rw [key hU₁ h₁, key hU₂ h₂, h]

theorem grounds_subset_of_future {U : Set (Set α)} {Γ Γ' : Set α}
    (h : ∀ E, Γ ∩ E ∈ U → Γ' ∩ E ∈ U) : Grounds U Γ ⊆ Grounds U Γ' := by
  rintro S ⟨hSΓ, hS⟩
  have h1 : Γ' ∩ S ∈ U := h S (by rw [Set.inter_eq_right.2 hSΓ]; exact hS.1)
  refine ⟨?_, hS⟩
  by_contra hsub
  exact hS.2 _ ⟨Set.inter_subset_right, fun k => hsub (k.trans Set.inter_subset_left)⟩ h1

theorem SameFuture.grounds_eq {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ') :
    Grounds U Γ = Grounds U Γ' :=
  grounds_eq_of_future_iff h

theorem future_le_iff_grounds_subset {U : Set (Set α)} (hU : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) : (∀ E, Γ ∩ E ∈ U → Γ' ∩ E ∈ U) ↔ Grounds U Γ ⊆ Grounds U Γ' := by
  refine ⟨grounds_subset_of_future, fun h E hE => ?_⟩
  obtain ⟨S, hS, hg⟩ := hc _ Set.inter_subset_left hE
  exact hU (Set.subset_inter (h ⟨hS.trans Set.inter_subset_left, hg⟩).1 (hS.trans Set.inter_subset_right)) hg.1

theorem sameFuture_iff_grounds_eq {U : Set (Set α)} (hU : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) (hc' : MinComplete U Γ') : SameFuture U Γ Γ' ↔ Grounds U Γ = Grounds U Γ' :=
  future_iff_grounds_eq hU hU hc hc'

theorem SameFuture.minComplete {U : Set (Set α)} {Γ Γ' : Set α} (h : SameFuture U Γ Γ')
    (hc : MinComplete U Γ) : MinComplete U Γ' := by
  intro T hT hTU
  obtain ⟨S, hS, hg⟩ := hc (Γ ∩ T) Set.inter_subset_left ((h T).2 (by rwa [Set.inter_eq_right.2 hT]))
  exact ⟨S, hS.trans Set.inter_subset_right, hg⟩

theorem sameFuture_iff_of_left_complete {U : Set (Set α)} (hU : IsUpperSet U) {Γ Γ' : Set α}
    (hc : MinComplete U Γ) : SameFuture U Γ Γ' ↔ Grounds U Γ = Grounds U Γ' ∧ MinComplete U Γ' :=
  ⟨fun h => ⟨h.grounds_eq, h.minComplete hc⟩, fun h => (sameFuture_iff_grounds_eq hU hc h.2).2 h.1⟩

theorem minComplete_iff_grounds_determine_future {U : Set (Set α)} (hU : IsUpperSet U) {C : Set α} :
    MinComplete U C ↔ ∀ Γ ⊆ C, ∀ Γ' ⊆ C, Grounds U Γ = Grounds U Γ' → SameFuture U Γ Γ' := by
  constructor
  · intro hc Γ h Γ' h'
    exact (sameFuture_iff_grounds_eq hU (hc.mono h) (hc.mono h')).2
  · intro h T hT hTU
    by_contra hn
    push Not at hn
    have hG : Grounds U T = Grounds U ∅ := by
      ext S
      exact ⟨fun hS => absurd hS.2 (hn S hS.1), fun hS => ⟨hS.1.trans (Set.empty_subset _), hS.2⟩⟩
    exact hn ∅ (Set.empty_subset _) ⟨(h T hT ∅ (Set.empty_subset _) hG).mem_iff.1 hTU,
      fun V hV => absurd (Set.empty_subset V) hV.2⟩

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

theorem exists_ground_of_finite (U : Set (Set α)) {T : Set α} (hfin : T.Finite) (hT : T ∈ U) :
    ∃ S ⊆ T, IsGround U S := by
  have e : (↑hfin.toFinset : Set α) = T := hfin.coe_toFinset
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finset U hfin.toFinset (by rw [e]; exact hT)
  exact ⟨S, e ▸ hS, hg⟩

theorem minComplete_of_finite (U : Set (Set α)) {C : Set α} (hC : C.Finite) : MinComplete U C :=
  fun _ hT hTU => exists_ground_of_finite U (hC.subset hT) hTU

theorem minComplete_of_compact {U : Set (Set α)} (hU : Compact U) (C : Set α) : MinComplete U C := by
  intro T _ hTU
  obtain ⟨T₀, hT₀, hfin, hT₀U⟩ := hU T hTU
  obtain ⟨S, hS, hg⟩ := exists_ground_of_finite U hfin hT₀U
  exact ⟨S, hS.trans hT₀, hg⟩

end Cascade.Withdrawal
