import Cascade.Support
import Cascade.Language.Explain
import Cascade.Family.Hull
import Mathlib.Data.Set.Finite.Basic

namespace CE22
open Cascade.Support

section Abstract
variable {P : Type} (Φ : Set P → Prop)

def UpClosed : Prop := ∀ S T : Set P, S ⊆ T → Φ S → Φ T

def IsMin (C S : Set P) : Prop := S ⊆ C ∧ Φ S ∧ ∀ T, T ⊂ S → ¬ Φ T

def CompactIn (C : Set P) : Prop := ∀ S, S ⊆ C → Φ S → ∃ T : Finset P, (↑T : Set P) ⊆ S ∧ Φ ↑T

variable {Φ}

theorem upClosed_iff_monoQ : UpClosed Φ ↔ Cascade.Family.MonoQ Φ := Iff.rfl

theorem isMin_iff_single (hΦ : UpClosed Φ) {C S : Set P} (hSC : S ⊆ C) (hx : Φ S) :
    IsMin Φ C S ↔ ∀ p ∈ S, ¬ Φ (S \ {p}) := by
  constructor
  · intro h p hp hx'
    exact h.2.2 (S \ {p}) (Set.sdiff_singleton_ssubset.2 hp) hx'
  · intro h
    refine ⟨hSC, hx, fun T hT hxT => ?_⟩
    obtain ⟨p, hpS, hpT⟩ := Set.exists_of_ssubset hT
    exact h p hpS (hΦ _ _ (fun r hr => ⟨hT.1 hr, fun e => hpT (e ▸ hr)⟩) hxT)

theorem exists_min [DecidableEq P] (hΦ : UpClosed Φ) {C : Set P} (T : Finset P)
    (hTC : (↑T : Set P) ⊆ C) (hx : Φ ↑T) : ∃ S : Finset P, S ⊆ T ∧ IsMin Φ C ↑S := by
  revert hTC hx
  refine Finset.strongInductionOn T ?_
  intro T ih hTC hx
  by_cases hmin : ∀ p ∈ T, ¬ Φ ((↑T : Set P) \ {p})
  · exact ⟨T, subset_rfl, (isMin_iff_single hΦ hTC hx).2 fun p hp => hmin p hp⟩
  · obtain ⟨p, hp, hx'⟩ : ∃ p ∈ T, Φ ((↑T : Set P) \ {p}) := by
      by_contra hc; exact hmin fun p hp h => hc ⟨p, hp, h⟩
    have e : ((↑T : Set P) \ {p}) = ↑(T.erase p) := by
      ext r; simp [and_comm]
    rw [e] at hx'
    obtain ⟨S, hS, hsup⟩ := ih (T.erase p) (Finset.erase_ssubset hp)
      (fun r hr => hTC (Finset.mem_of_mem_erase hr)) hx'
    exact ⟨S, hS.trans (Finset.erase_subset p T), hsup⟩

theorem essential_iff_forall_min_of_compact [DecidableEq P] (hΦ : UpClosed Φ) {C : Set P}
    (hc : CompactIn Φ C) {p : P} :
    ¬ Φ (C \ {p}) ↔ ∀ S, IsMin Φ C S → p ∈ S := by
  constructor
  · intro he S hS
    by_contra hpS
    exact he (hΦ _ _ (fun r hr => ⟨hS.1 hr, fun e => hpS (e ▸ hr)⟩) hS.2.1)
  · intro hall hx'
    obtain ⟨T, hTS, hT⟩ := hc (C \ {p}) Set.sdiff_subset hx'
    obtain ⟨S, hS, hmin⟩ := exists_min hΦ T (hTS.trans Set.sdiff_subset) hT
    have hpS : p ∈ (↑S : Set P) := hall _ hmin
    have hpT : p ∈ (↑T : Set P) := Finset.mem_coe.2 (hS (Finset.mem_coe.1 hpS))
    exact (hTS hpT).2 (Set.mem_singleton p)

theorem relevant_suffice_of_compact [DecidableEq P] (hΦ : UpClosed Φ) {C : Set P}
    (hc : CompactIn Φ C) (hx : Φ C) : Φ {p | ∃ S, IsMin Φ C S ∧ p ∈ S} := by
  obtain ⟨T, hTC, hT⟩ := hc C subset_rfl hx
  obtain ⟨S, -, hS⟩ := exists_min hΦ T hTC hT
  exact hΦ _ _ (fun p hp => ⟨↑S, hS, hp⟩) hS.2.1

theorem compactIn_of_finite (C : Set P) (hC : C.Finite) : CompactIn Φ C := by
  intro S hS hx
  exact ⟨(hC.subset hS).toFinset, by simp, by simpa using hx⟩

theorem represent (hΦ : UpClosed Φ) (S : Set P) :
    Excludes {T : Set P | ¬ Φ T} (fun p T => p ∈ T) (fun _ => ()) Set.univ S ↔ Φ S := by
  constructor
  · intro h
    by_contra hS
    exact h S ⟨hS, fun p hp => hp⟩ trivial
  · intro hS T hT _
    exact (show ¬ Φ T from hT.1) (hΦ S T (fun p hp => hT.2 p hp) hS)

end Abstract

section Instance
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

theorem upClosed_excludes : UpClosed (Excludes base prem q X) := fun _ _ h hx => hx.mono h

theorem monoQ_excludes : Cascade.Family.MonoQ (Excludes base prem q X) := fun _ _ h hx => hx.mono h

theorem isSupport_iff_isMin {C S : Set P} :
    IsSupport base prem q X C S ↔ IsMin (Excludes base prem q X) C S := Iff.rfl

theorem compactIn_of_finite_bad (hB : {m | m ∈ base ∧ q m ∈ X}.Finite) (C : Set P) :
    CompactIn (Excludes base prem q X) C := by
  classical
  intro S _ hx
  have hw : ∀ m ∈ hB.toFinset, ∃ p ∈ S, ¬ prem p m := by
    intro m hm
    rw [Set.Finite.mem_toFinset] at hm
    by_contra hc
    push_neg at hc
    exact hx m ⟨hm.1, hc⟩ hm.2
  choose f hfS hfn using hw
  refine ⟨hB.toFinset.attach.image (fun x => f x.1 x.2), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_image] at hp
    obtain ⟨x, -, rfl⟩ := hp
    exact hfS x.1 x.2
  · intro m hm hX
    have hmB : m ∈ hB.toFinset := by
      rw [Set.Finite.mem_toFinset]; exact ⟨hm.1, hX⟩
    apply hfn m hmB
    apply hm.2
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨m, hmB⟩, Finset.mem_attach _ _, rfl⟩

theorem essential_iff_forall_support_of_finite_bad [DecidableEq P]
    (hB : {m | m ∈ base ∧ q m ∈ X}.Finite) {C : Set P} (hx : Excludes base prem q X C) {p : P}
    (hp : p ∈ C) :
    Essential base prem q X C p ↔ ∀ S, IsSupport base prem q X C S → p ∈ S := by
  rw [show (∀ S, IsSupport base prem q X C S → p ∈ S) ↔ ∀ S, IsMin (Excludes base prem q X) C S → p ∈ S
    from Iff.rfl, ← essential_iff_forall_min_of_compact upClosed_excludes (compactIn_of_finite_bad hB C)]
  exact ⟨fun h => h.2.2, fun h => ⟨hp, hx, h⟩⟩

theorem excludes_relevant_of_finite_bad [DecidableEq P]
    (hB : {m | m ∈ base ∧ q m ∈ X}.Finite) {C : Set P} (hx : Excludes base prem q X C) :
    Excludes base prem q X {p | Relevant base prem q X C p} :=
  relevant_suffice_of_compact upClosed_excludes (compactIn_of_finite_bad hB C) hx

theorem relevant_iff_mem_hull {C : Set P} {p : P} :
    Relevant base prem q X C p ↔ p ∈ (Cascade.Family.hull {S | IsSupport base prem q X C S}).2 := by
  simp only [Cascade.Family.hull, Set.mem_sUnion, Set.mem_setOf_eq, Relevant]

theorem essential_iff_mem_hull [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) {p : P} :
    Essential base prem q X ↑C p ↔
      p ∈ C ∧ p ∈ OrderDual.ofDual (Cascade.Family.hull {S | IsSupport base prem q X ↑C S}).1 := by
  rw [essential_iff_forall_support C hx]
  simp only [Cascade.Family.hull, OrderDual.ofDual_toDual, Set.mem_sInter, Set.mem_setOf_eq]

end Instance

section Bridge
open Cascade.Language

theorem explain_determined_isSupport {σ : Signature} (L : Listed σ) (q : Question σ)
    {a : Cascade.Ans} {S : List ℕ} {W : Table σ} (h : L.explain q = .determined a S W) :
    IsSupport {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | b ≠ a} {i | i < L.constraints.length} {i | i ∈ S} := by
  have hs : Listed.Explanation.Sound L q (.determined a S W) := h ▸ L.explain_sound q
  obtain ⟨-, -, -, -, hlt, hex, hmin⟩ := hs
  have hx : Excludes {T | T ∈ L.tables} (fun i T => L.premise i T = true) (fun T => T.answer q)
      {b | b ≠ a} {i | i ∈ S} := by
    intro T hT hb
    exact hb (hex T hT.1 (List.all_eq_true.2 fun i hi => hT.2 i hi))
  refine (isSupport_iff_single (fun i hi => hlt i hi) hx).2 fun i hi hx' => ?_
  obtain ⟨T, hT, hadm, hne⟩ := hmin i hi
  refine hx' T ⟨hT, fun j hj => ?_⟩ hne
  exact List.all_eq_true.1 hadm j (List.mem_filter.2 ⟨hj.1, by simpa using hj.2⟩)

theorem explain_determined_field {σ : Signature} (L : Listed σ) (q : Question σ)
    {a : Cascade.Ans} {S : List ℕ} {W : Table σ} (h : L.explain q = .determined a S W) :
    Cascade.Answer.Field.Determined
      (fam {T | T ∈ L.tables} (fun i T => L.premise i T = true) {i | i ∈ S}) (fun T => T.answer q) a := by
  have hs : Listed.Explanation.Sound L q (.determined a S W) := h ▸ L.explain_sound q
  obtain ⟨-, hW, hWadm, -, -, -, -⟩ := hs
  have hsup := explain_determined_isSupport L q h
  refine (determined_of_support hsup.1 hsup.2.1 ⟨W, hW, fun i hi => ?_⟩).1
  have hr : L.admitsAt (List.range L.constraints.length) W = true := by
    rw [L.admitsAt_range]; exact hWadm
  exact List.all_eq_true.1 hr i (List.mem_range.2 hi)

end Bridge

end CE22
