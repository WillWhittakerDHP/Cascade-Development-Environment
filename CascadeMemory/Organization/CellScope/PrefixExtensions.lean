import CascadeMemory.Organization.CellScope.ExactMarker

/-!
# Prefix extensions, cell-preserving extensions, and the finite criterion on all of `S`'s blobs

`Spec.sigs` is `(S.bs.map S.sigOf).dedup`, and Mathlib's `List.dedup` keeps the last occurrence of
each element.  So appending bearers (a prefix extension) can renumber the cells: appending a
bearer whose signature equals that of an earlier, non-final listed bearer moves that signature to the
end (`Counterexamples.PrefixExtension.prefix_moves_cell`), and a question reading a cell blob about a listed candidate
need not be prefix-stable (`prefix_unstable`).

`CellPreserving S S'` is a listing extension with `S.sigs <+: S'.sigs`; `cellPreserving_append_iff`
(`CellPreservation.lean`) says which appended bearers give one, among them those with signatures not realized in `S`.
Under it, every atom at a key whose whole is a blob of `S` (`< S.n`) depends only on listing and the class vector
below `K` (`holds_congr_cp`), so the verdict is that over the canonical extension `extendCP`, which orders the new
bearers so that `S`'s cells keep their numbers (`cp_agree_canonical`, `verdict_extendCP`), and the finite criterion
extends to all of `S`'s blobs (`cpStable_iff_finite`).  With every candidate listed no condition on the keys is needed
(`cpStable_of_listed`, `CellPreservation.lean`).

On the class-blob fragment, a question is listing-stable iff the verdict is constant over all assignments
(`stable_iff_constant`).
-/

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- A listing extension that only appends bearers. -/
def PrefixExtension (S S' : Spec) : Prop := Spec.ListingExtension S S' ∧ ∃ new, S'.bs = S.bs ++ new

/-- Stability over prefix extensions. -/
def PrefixStable (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ S', PrefixExtension S S' →
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q

/-! ## Appending can renumber cells -/

namespace Counterexamples.PrefixExtension

/-- `10` gas, `11` in no class; the classification also puts `12` in gas. -/
def T : Spec := ⟨1, [0], [10, 11], fun k b => k == 0 && (b == 10 || b == 12)⟩
/-- Append `12`, with the same signature as `10`. -/
def T' : Spec := ⟨1, [0], [10, 11, 12], fun k b => k == 0 && (b == 10 || b == 12)⟩

theorem T'_prefix : PrefixExtension T T' := ⟨⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, [12], rfl⟩

theorem sigs_T : T.sigs = [[true], [false]] ∧ T'.sigs = [[false], [true]] := by decide

theorem cell3_T : T.org.atoms.constituent 3 10 :=
  ⟨by decide, (Cascade.Org.mem_constSet T.org T.acyclic ⟨3, by decide⟩ 10).1 (by decide)⟩

theorem cell3_T' : ¬ T'.org.atoms.constituent 3 10 := by
  rintro ⟨h, hc⟩
  have hn : 10 ∉ T'.org.constSet ⟨3, by decide⟩ := by decide
  exact hn ((Cascade.Org.mem_constSet T'.org T'.acyclic _ 10).2 hc)

theorem prefix_moves_cell :
    PrefixExtension T T' ∧ 10 ∈ T.bs ∧ 3 < T.n ∧
      T.org.atoms.holds (.constituent 3) 10 ∧ ¬ T'.org.atoms.holds (.constituent 3) 10 :=
  ⟨T'_prefix, by decide, by decide, cell3_T, cell3_T'⟩

theorem prefix_unstable : ¬ PrefixStable T Counterexamples.Ic Counterexamples.qCell := by
  intro h
  have no := (semanticAnswer_single T').trans (congrArg _ (if_neg cell3_T'))
  have yes := (semanticAnswer_single T).trans (congrArg _ (if_pos cell3_T))
  cases no.symm.trans ((h T' T'_prefix).trans yes)

end Counterexamples.PrefixExtension

/-! ## Cell-preserving extensions -/

/-- A listing extension in which `S`'s realized signatures keep their positions. -/
def CellPreserving (S S' : Spec) : Prop := Spec.ListingExtension S S' ∧ S.sigs <+: S'.sigs

theorem CellPreserving.refl (S : Spec) : CellPreserving S S := ⟨Spec.ListingExtension.refl S, List.prefix_refl _⟩

theorem prefix_getD {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {j : Nat} (hj : j < l₁.length) (d : α) :
    l₂.getD j d = l₁.getD j d := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem constituent_cell_iff (T : Spec) {j : Nat} (hj : j < T.nS) (b : Nat) :
    T.org.atoms.constituent (T.classBlobBound + j) b ↔ b ∈ T.bs ∧ T.sigOf b = T.sigs.getD j [] := by
  have hX : T.classBlobBound + j = T.cellB j := by unfold Spec.classBlobBound Spec.cellB; omega
  rw [hX]
  constructor
  · rintro ⟨h, a, ha, hat, hb⟩
    have he : (⟨T.cellB j, h⟩ : Fin T.org.n) = T.cellF hj := rfl
    rw [he] at ha
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨c, hc, -⟩
    · have hb' : b ∈ T.μN (T.cellB j) := hb
      rw [T.μN_cell, List.mem_filter, beq_iff_eq] at hb'
      exact hb'
    · have hc' : c ∈ T.H.sub (T.cellF hj) := hc
      rw [T.sub_cell_nil hj] at hc'; exact absurd hc' List.not_mem_nil
  · rintro ⟨hb, hs⟩
    refine ⟨T.cellB_lt hj, T.cellF hj, Relation.ReflTransGen.refl, T.sub_cell_nil hj, ?_⟩
    show b ∈ T.μN (T.cellB j)
    rw [T.μN_cell, List.mem_filter, beq_iff_eq]; exact ⟨hb, hs⟩

/-- `P` at keys other than component keys, `False` at component keys. -/
def keyShape (k : Key) (P : Prop) : Prop :=
  match k with
  | .inComponent _ _ => False
  | _ => P

theorem keyShape_congr (k : Key) {P Q : Prop} (h : P ↔ Q) : keyShape k P ↔ keyShape k Q := by
  cases k <;> simp only [keyShape] <;> first | exact h | exact Iff.rfl

theorem holds_cell_iff (T : Spec) {k : Key} (hlo : T.classBlobBound ≤ k.whole) (hhi : k.whole < T.n)
    (b : Nat) : T.org.atoms.holds k b ↔
      keyShape k (b ∈ T.bs ∧ T.sigOf b = T.sigs.getD (k.whole - T.classBlobBound) []) := by
  have hj : k.whole - T.classBlobBound < T.nS := by
    unfold Spec.n at hhi; unfold Spec.classBlobBound at hlo ⊢; omega
  have hX : k.whole = T.classBlobBound + (k.whole - T.classBlobBound) := by omega
  cases k with
  | constituent X =>
    simp only [Key.whole] at hX hj ⊢
    show T.org.atoms.constituent X b ↔ _
    have := constituent_cell_iff T hj b
    rw [← hX] at this; exact this
  | member X =>
    simp only [Key.whole] at hX hj ⊢
    refine (T.member_iff_constituent X b).trans ?_
    have := constituent_cell_iff T hj b
    rw [← hX] at this; exact this
  | reaches Y ℓ =>
    simp only [Key.whole] at hX hj ⊢
    refine (T.reaches_iff_constituent b Y ℓ).trans ?_
    have := constituent_cell_iff T hj b
    rw [← hX] at this; exact this
  | inComponent X c => exact iff_of_false (T.not_inComponent X c b) (fun h => h)

theorem sigOf_congr {T1 T2 : Spec} (hK : T2.K = T1.K) {b : Nat} (hc : ∀ j < T1.K, T2.cls j b = T1.cls j b) :
    T2.sigOf b = T1.sigOf b := by
  unfold Spec.sigOf; rw [hK]
  exact List.map_congr_left (fun j hj => hc j (List.mem_range.1 hj))

theorem holds_congr_cp {S T1 T2 : Spec} (h1 : CellPreserving S T1) (h2 : CellPreserving S T2) {k : Key}
    (hk : k.whole < S.n) {b : Nat} (hmem : b ∈ T2.bs ↔ b ∈ T1.bs)
    (hc : b ∈ T1.bs → ∀ j < S.K, T2.cls j b = T1.cls j b) :
    T2.org.atoms.holds k b ↔ T1.org.atoms.holds k b := by
  have hK1 : T1.K = S.K := by simp [Spec.K, h1.1.ks_eq]
  have hK2 : T2.K = S.K := by simp [Spec.K, h2.1.ks_eq]
  have hnp : T2.np = T1.np := h2.1.np_eq.trans h1.1.np_eq.symm
  have hks : T2.ks = T1.ks := h2.1.ks_eq.trans h1.1.ks_eq.symm
  have hB1 : T1.classBlobBound = S.classBlobBound := by unfold Spec.classBlobBound; rw [h1.1.np_eq, hK1]
  have hB2 : T2.classBlobBound = S.classBlobBound := by unfold Spec.classBlobBound; rw [h2.1.np_eq, hK2]
  by_cases hcb : k.whole < S.classBlobBound
  · exact holds_congr (S1 := T1) (S2 := T2) hnp hks (hB1 ▸ hcb) hmem (fun hb j hj => hc hb j (hK1 ▸ hj))
  · have hlen1 := h1.2.length_le
    have hlen2 := h2.2.length_le
    have hj : k.whole - S.classBlobBound < S.nS := by
      unfold Spec.n at hk; unfold Spec.classBlobBound at hcb ⊢; omega
    have hn1 : k.whole < T1.n := by
      unfold Spec.n Spec.nS at *; unfold Spec.classBlobBound at hB1; omega
    have hn2 : k.whole < T2.n := by
      unfold Spec.n Spec.nS at *; unfold Spec.classBlobBound at hB2; omega
    rw [holds_cell_iff T1 (by omega) hn1, holds_cell_iff T2 (by omega) hn2, hB1, hB2,
      prefix_getD h1.2 hj, prefix_getD h2.2 hj]
    have key : (b ∈ T2.bs ∧ T2.sigOf b = S.sigs.getD (k.whole - S.classBlobBound) []) ↔
        (b ∈ T1.bs ∧ T1.sigOf b = S.sigs.getD (k.whole - S.classBlobBound) []) := by
      constructor
      · rintro ⟨hb, hs⟩
        have hb1 := hmem.1 hb
        exact ⟨hb1, by rw [← sigOf_congr (hK2.trans hK1.symm) (fun j hj => hc hb1 j (hK1 ▸ hj)), hs]⟩
      · rintro ⟨hb, hs⟩
        exact ⟨hmem.2 hb, by rw [sigOf_congr (hK2.trans hK1.symm) (fun j hj => hc hb j (hK1 ▸ hj)), hs]⟩
    exact keyShape_congr k key

/-- Stability over cell-preserving extensions. -/
def CPStable (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ S', CellPreserving S S' →
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q

/-! ## `dedup` of a concatenation -/

theorem dedup_three {α : Type} [DecidableEq α] (l₁ l₂ l₃ : List α) (h₁ : ∀ x ∈ l₁, x ∈ l₂)
    (h₃ : ∀ x ∈ l₃, x ∉ l₂) : (l₁ ++ l₂ ++ l₃).dedup = l₂.dedup ++ l₃.dedup := by
  rw [List.append_assoc, List.dedup_append, List.dedup_append,
    List.Disjoint.union_eq (xs := l₂) (ys := l₃.dedup) (fun x hx hx3 => h₃ x (List.mem_dedup.1 hx3) hx),
    List.Subset.union_eq_right (xs := l₁) (fun x hx => List.mem_append_left _ (List.mem_dedup.2 (h₁ x hx)))]

theorem sigOf_of_ext {S S' : Spec} (h : Spec.ListingExtension S S') {b : Nat} (hb : b ∈ S.bs) :
    S'.sigOf b = S.sigOf b :=
  sigOf_congr (by simp [Spec.K, h.ks_eq]) (fun j _ => h.cls_eq j b hb)

/-! ## The canonical cell-preserving extension -/

/-- The signature an assigned class vector gives. -/
def sigV (S : Spec) (v : Nat → Bool) : List Bool := (List.range S.K).map v

/-- An assigned bearer whose signature is already realized in `S`. -/
def isOld (S : Spec) (α : Assign) (b : Nat) : Bool :=
  match α b with
  | some v => decide (sigV S v ∈ S.sigs)
  | none => false

/-- The unlisted bearers of `U` that `α` lists. -/
def assigned (S : Spec) (U : List Nat) (α : Assign) : List Nat :=
  U.filter (fun b => !S.bs.contains b && (α b).isSome)

/-- The canonical cell-preserving extension: assigned bearers with old signatures first, then `S`'s
bearers, then those with fresh signatures. -/
def extendCP (S : Spec) (U : List Nat) (α : Assign) : Spec where
  np := S.np
  ks := S.ks
  bs := (assigned S U α).filter (isOld S α) ++ S.bs ++ (assigned S U α).filter (fun b => !isOld S α b)
  cls k b := if S.bs.contains b then S.cls k b else
    match α b with
    | some v => v k
    | none => false

theorem mem_extendCP {S : Spec} {U : List Nat} {α : Assign} {b : Nat} :
    b ∈ (extendCP S U α).bs ↔ b ∈ S.bs ∨ b ∈ assigned S U α := by
  simp only [extendCP, List.mem_append, List.mem_filter]
  by_cases ho : isOld S α b = true <;> simp [ho] <;> tauto

theorem extendCP_sigOf_assigned {S : Spec} {U : List Nat} {α : Assign} {b : Nat}
    (hb : b ∈ assigned S U α) : ∃ v, α b = some v ∧ (extendCP S U α).sigOf b = sigV S v := by
  simp only [assigned, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨-, hnot, hs⟩ := hb
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
  have hbS : b ∉ S.bs := by simpa using hnot
  refine ⟨v, hv, ?_⟩
  unfold Spec.sigOf sigV
  have hK : (extendCP S U α).K = S.K := rfl
  rw [hK]
  refine List.map_congr_left (fun j _ => ?_)
  simp [extendCP, hbS, hv]

theorem extendCP_cp (S : Spec) (U : List Nat) (α : Assign) : CellPreserving S (extendCP S U α) := by
  have hext : Spec.ListingExtension S (extendCP S U α) :=
    ⟨rfl, rfl, fun b hb => mem_extendCP.2 (Or.inl hb), fun k b hb => by simp [extendCP, hb]⟩
  refine ⟨hext, ?_⟩
  have e : (extendCP S U α).sigs =
      S.sigs ++ (((assigned S U α).filter (fun b => !isOld S α b)).map (extendCP S U α).sigOf).dedup := by
    unfold Spec.sigs
    have hb : (extendCP S U α).bs = (assigned S U α).filter (isOld S α) ++ S.bs ++
        (assigned S U α).filter (fun b => !isOld S α b) := rfl
    rw [hb, List.map_append, List.map_append,
      List.map_congr_left (l := S.bs) (fun b hb => sigOf_of_ext hext hb)]
    refine dedup_three _ _ _ ?_ ?_
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hba, ho⟩ := List.mem_filter.1 hb
      obtain ⟨v, hv, hs⟩ := extendCP_sigOf_assigned hba
      rw [hs]
      have : sigV S v ∈ S.sigs := by simpa [isOld, hv] using ho
      exact (List.mem_dedup.1 this)
    · intro x hx hx2
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hba, ho⟩ := List.mem_filter.1 hb
      obtain ⟨v, hv, hs⟩ := extendCP_sigOf_assigned hba
      rw [hs] at hx2
      have : sigV S v ∉ S.sigs := by simpa [isOld, hv] using ho
      exact this (List.mem_dedup.2 hx2)
  rw [e]; exact List.prefix_append _ _

theorem cp_agree_canonical {S S' : Spec} (h : CellPreserving S S') (I : Input) {k : Key}
    (hk : k.whole < S.n) {b : Nat} (hb : b ∈ I.toA.candBearers) {β : Assign}
    (hab : AgreeOn S.K (unlistedCands S I) (assignOf S') β) :
    (extendCP S (unlistedCands S I) β).org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  refine holds_congr_cp h (extendCP_cp S _ β) hk ?_ fun hb' j hj => ?_
  · rw [mem_extendCP]
    by_cases hbS : b ∈ S.bs
    · simp [hbS, h.1.listed b hbS]
    · have := (hab b (mem_unlistedCands.2 ⟨hb, hbS⟩)).1
      by_cases hb' : b ∈ S'.bs <;> simp_all [assigned, assignOf, mem_unlistedCands]
  · by_cases hbS : b ∈ S.bs
    · simp [extendCP, hbS, h.1.cls_eq j b hbS]
    · have hU := hab b (mem_unlistedCands.2 ⟨hb, hbS⟩)
      simp only [assignOf, if_pos hb', Option.isSome_some] at hU
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hU.1.symm
      simp [extendCP, hbS, hw, hU.2 _ w rfl hw j hj]

theorem verdict_extendCP {S S' : Spec} {I : Input} {q : Question}
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.n) (h : CellPreserving S S') {β : Assign}
    (hab : AgreeOn S.K (unlistedCands S I) (assignOf S') β) :
    semanticAnswer { I with org := (extendCP S (unlistedCands S I) β).org } q =
      semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congrC fun k hk' b hb => cp_agree_canonical h I (hk k hk') hb hab

theorem cpStable_iff_finite (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.n) :
    CPStable S I q ↔ ∀ β ∈ assigns (unlistedCands S I) S.K,
      semanticAnswer { I with org := (extendCP S (unlistedCands S I) β).org } q =
        semanticAnswer { I with org := S.org } q :=
  ⟨fun h β _ => h _ (extendCP_cp S _ β), fun h S' hS =>
    let ⟨β, hβ, hab⟩ := cover_assigns S.K (assignOf S') (unlistedCands S I)
    (verdict_extendCP hk hS hab).symm.trans (h β hβ)⟩

/-! ## Constant over assignments -/

theorem stable_iff_constant (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    ListingStable S I q ↔ ∀ α β : Assign,
      semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q =
        semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q :=
  ⟨fun h α β => (h _ (extend_ext S _ α)).trans (h _ (extend_ext S _ β)).symm, fun h =>
    (stable_iff_finite S I q hk).2 fun β _ => (h β (assignOf S)).trans (verdict_extend hk (.refl S)
      fun _ _ => ⟨rfl, fun v w e e' j _ => by rw [e] at e'; cases e'; rfl⟩)⟩

end Cascade.Organization.CellScope.Listing
