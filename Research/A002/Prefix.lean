import Research.A002.Exact

/-!
# A002 follow-up — prefix extensions, cell-preserving extensions, and the exact criterion on all of S's blobs

`Spec.sigs` is `(S.bs.map S.sigOf).dedup`, and Mathlib's `List.dedup` keeps the **last** occurrence of
each element.  So appending bearers (a prefix extension) can still renumber the cells: appending a
bearer whose signature equals that of an earlier, non-final listed bearer moves that signature to the
end (`A002.Pre.prefix_moves_cell`).  Target 1 as posed is false.

What does preserve the numbering is the condition on signatures itself:
`CellPreserving S S'` — a listing extension with `S.sigs <+: S'.sigs`.  Appending only bearers with
signatures not realized in `S` gives one (`prefix_fresh_cellPreserving`).  Under it, every atom at a
key whose whole is a blob of `S` (`< S.n`) depends only on listing and the class vector below `K`
(`holds_congr_cp`); hence the marker `cpListed` is sound (`cpListed_sound`) and the exact criterion
extends to all of `S`'s blobs (`cpStable_iff_canonical`, `cpStable_iff_finite`), with the canonical
extension `extendCP` ordering the new bearers so that `S`'s cells keep their numbers.

Also (wording of C4): `constant_iff_eq_S` — on the class-blob fragment, the verdict is constant over
all assignments iff it equals the verdict over `S`.
-/

namespace A002
open Cascade Cascade.Reference Organization.CellGen

/-- A listing extension that only appends bearers. -/
def PrefixExtension (S S' : Spec) : Prop := Spec.ListingExtension S S' ∧ ∃ new, S'.bs = S.bs ++ new

/-- Stability over prefix extensions. -/
def PrefixStable (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ S', PrefixExtension S S' →
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q

/-! ## Target 1 refuted: appending can renumber cells -/

namespace Pre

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

/-- **Appending renumbers a cell**: a prefix extension, a listed bearer `10`, a blob `3 < T.n` of `T`;
the atom holds in `T` and fails in `T'`. -/
theorem prefix_moves_cell :
    PrefixExtension T T' ∧ 10 ∈ T.bs ∧ 3 < T.n ∧
      T.org.atoms.holds (.constituent 3) 10 ∧ ¬ T'.org.atoms.holds (.constituent 3) 10 :=
  ⟨T'_prefix, by decide, by decide, cell3_T, cell3_T'⟩

/-- So a question reading a cell blob of `T` about a listed candidate is not prefix-stable. -/
theorem prefix_unstable : ¬ PrefixStable T Conv.Ic Conv.qCell := by
  intro h
  have := h T' T'_prefix
  rw [Conv.cell_verdict_no T' cell3_T', Conv.cell_verdict T cell3_T] at this
  cases this

end Pre

/-! ## Cell-preserving extensions -/

/-- **Cell-preserving**: a listing extension in which `S`'s realized signatures keep their positions. -/
def CellPreserving (S S' : Spec) : Prop := Spec.ListingExtension S S' ∧ S.sigs <+: S'.sigs

theorem CellPreserving.refl (S : Spec) : CellPreserving S S := ⟨Spec.ListingExtension.refl S, List.prefix_refl _⟩

theorem prefix_getD {α : Type} {l₁ l₂ : List α} (h : l₁ <+: l₂) {j : Nat} (hj : j < l₁.length) (d : α) :
    l₂.getD j d = l₁.getD j d := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- Constituency of a cell blob: listed, with the cell's signature. -/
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

/-- **What a structural atom says at a cell blob.** -/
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

/-- **On a cell-preserving extension, an atom at any blob of `S` depends only on listing and the class
vector below `K`.** -/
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

/-! ## The marker for cell-preserving extensions -/

/-- Stability over cell-preserving extensions. -/
def CPStable (S : Spec) (I : Input) (q : Question) : Prop :=
  ∀ S', CellPreserving S S' →
    semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q

/-- **A marker**: every candidate listed, and every call-closed key names a blob of `S` (cells
included).  Out-of-range numbers are still refused: a new cell may occupy them. -/
def cpListed (S : Spec) (I : Input) (q : Question) : Bool :=
  I.toA.candBearers.all (fun b => S.bs.contains b) &&
    (relevantKeysC I.toA q).all (fun k => decide (k.whole < S.n))

theorem cpListed_sound {S : Spec} {I : Input} {q : Question} (h : cpListed S I q = true) :
    CPStable S I q := by
  intro S' hS'
  simp only [cpListed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at h
  obtain ⟨hb, hk⟩ := h
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congrC fun k hk' b hb' => ?_
  have hbS : b ∈ S.bs := by simpa using hb b hb'
  exact holds_congr_cp (CellPreserving.refl S) hS' (hk k hk')
    ⟨fun _ => hbS, fun _ => hS'.1.listed b hbS⟩ (fun _ j _ => hS'.1.cls_eq j b hbS)

/-- The cell question of the control, unstable over listing extensions (`Conv.cell_unstable`), is
stable over cell-preserving ones and so marked. -/
theorem cell_cpListed : cpListed Conv.S Conv.Ic Conv.qCell = true := by
  have : relevantKeysC Conv.Ic.toA Conv.qCell = [.constituent 3] := by
    simp [relevantKeysC, ckeys, Conv.qCell, Conv.Ic, Input.toA]
  unfold cpListed; rw [this]; decide

theorem cell_cpStable : CPStable Conv.S Conv.Ic Conv.qCell ∧ ¬ ListingStable Conv.S Conv.Ic Conv.qCell :=
  ⟨cpListed_sound cell_cpListed, Conv.cell_unstable⟩

/-! ## Dedup bookkeeping (Mathlib's `dedup` keeps last occurrences) -/

theorem union_eq_dedup_append {α : Type} [DecidableEq α] :
    ∀ (l m : List α), (∀ x ∈ l, x ∉ m) → l ∪ m = l.dedup ++ m
  | [], m, _ => by simp
  | a :: l, m, h => by
    rw [List.cons_union, union_eq_dedup_append l m (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    by_cases ha : a ∈ l
    · rw [List.insert_of_mem (List.mem_append_left _ (List.mem_dedup.2 ha)), List.dedup_cons_of_mem ha]
    · rw [List.insert_of_not_mem (by simp [List.mem_dedup, ha, h a List.mem_cons_self]),
        List.dedup_cons_of_notMem ha]
      rfl

theorem union_eq_right_of_sub {α : Type} [DecidableEq α] :
    ∀ (l m : List α), (∀ x ∈ l, x ∈ m) → l ∪ m = m
  | [], m, _ => by simp
  | a :: l, m, h => by
    rw [List.cons_union, union_eq_right_of_sub l m (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      List.insert_of_mem (h a List.mem_cons_self)]

/-- Bearers listed before `S`'s with old signatures, then `S`'s, then fresh signatures:
`S`'s realized signatures come first, in order. -/
theorem dedup_three {α : Type} [DecidableEq α] (l₁ l₂ l₃ : List α) (h₁ : ∀ x ∈ l₁, x ∈ l₂)
    (h₃ : ∀ x ∈ l₃, x ∉ l₂) : (l₁ ++ l₂ ++ l₃).dedup = l₂.dedup ++ l₃.dedup := by
  rw [List.append_assoc, List.dedup_append, List.dedup_append,
    union_eq_dedup_append l₂ l₃.dedup (fun x hx hx3 => h₃ x (List.mem_dedup.1 hx3) hx),
    union_eq_right_of_sub _ _ (fun x hx => List.mem_append_left _ (List.mem_dedup.2 (h₁ x hx)))]

theorem sigOf_of_ext {S S' : Spec} (h : Spec.ListingExtension S S') {b : Nat} (hb : b ∈ S.bs) :
    S'.sigOf b = S.sigOf b :=
  sigOf_congr (by simp [Spec.K, h.ks_eq]) (fun j _ => h.cls_eq j b hb)

/-- **Appending only fresh signatures preserves the cells.** -/
theorem prefix_fresh_cellPreserving {S S' : Spec} (h : Spec.ListingExtension S S') {new : List Nat}
    (hbs : S'.bs = S.bs ++ new) (hfresh : ∀ b ∈ new, S'.sigOf b ∉ S.sigs) : CellPreserving S S' := by
  refine ⟨h, ?_⟩
  have e : S'.sigs = S.sigs ++ (new.map S'.sigOf).dedup := by
    unfold Spec.sigs
    rw [hbs, List.map_append,
      List.map_congr_left (fun b hb => sigOf_of_ext h hb), List.dedup_append,
      union_eq_dedup_append]
    intro x hx hx'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hx')
    exact hfresh b hb (List.mem_dedup.2 hx)
  rw [e]; exact List.prefix_append _ _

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

/-- **The canonical cell-preserving extension**: assigned bearers with old signatures first, then `S`'s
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

/-- A cell-preserving extension agrees with its canonical cell-preserving extension at every blob of
`S`, at every candidate bearer. -/
theorem cp_agree_canonical {S S' : Spec} (h : CellPreserving S S') (I : Input) {k : Key}
    (hk : k.whole < S.n) {b : Nat} (hb : b ∈ I.toA.candBearers) :
    (extendCP S (unlistedCands S I) (assignOf S')).org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  refine holds_congr_cp h (extendCP_cp S _ _) hk ?_ ?_
  · rw [mem_extendCP]
    by_cases hbS : b ∈ S.bs
    · exact ⟨fun _ => h.1.listed b hbS, fun _ => Or.inl hbS⟩
    · have hU : b ∈ unlistedCands S I := mem_unlistedCands.2 ⟨hb, hbS⟩
      simp only [assigned, List.mem_filter, hU, true_and, hbS, false_or, assignOf]
      by_cases hb' : b ∈ S'.bs <;> simp [hb', hbS]
  · intro hb' j _
    by_cases hbS : b ∈ S.bs
    · simp [extendCP, hbS, h.1.cls_eq j b hbS]
    · simp [extendCP, hbS, assignOf, hb']

/-- **Exactness over cell-preserving extensions, on all of `S`'s blobs.** -/
theorem cpStable_iff_canonical (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.n) :
    CPStable S I q ↔ ∀ α : Assign,
      semanticAnswer { I with org := (extendCP S (unlistedCands S I) α).org } q =
        semanticAnswer { I with org := S.org } q := by
  constructor
  · intro h α; exact h _ (extendCP_cp S _ α)
  · intro h S' hS'
    rw [← h (assignOf S')]
    rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
    exact semanticAnswerA_congrC fun k hk' b hb => (cp_agree_canonical hS' I (hk k hk') hb).symm

theorem verdict_agree_cp (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.n) {α β : Assign}
    (hab : AgreeOn S.K (unlistedCands S I) α β) :
    semanticAnswer { I with org := (extendCP S (unlistedCands S I) α).org } q =
      semanticAnswer { I with org := (extendCP S (unlistedCands S I) β).org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congrC fun k hk' b hb => ?_
  refine (holds_congr_cp (extendCP_cp S _ α) (extendCP_cp S _ β) (hk k hk') ?_ ?_).symm
  · rw [mem_extendCP, mem_extendCP]
    by_cases hbS : b ∈ S.bs
    · simp [hbS]
    · have hU : b ∈ unlistedCands S I := mem_unlistedCands.2 ⟨hb, hbS⟩
      simp only [assigned, List.mem_filter, hU, true_and, hbS, false_or]
      rw [(hab b hU).1]
  · intro hbα j hj
    by_cases hbS : b ∈ S.bs
    · simp [extendCP, hbS]
    · have hU : b ∈ unlistedCands S I := mem_unlistedCands.2 ⟨hb, hbS⟩
      have hsome : (α b).isSome = true := by
        rw [mem_extendCP] at hbα
        rcases hbα with h | h
        · exact absurd h hbS
        · simp only [assigned, List.mem_filter, Bool.and_eq_true] at h; exact h.2.2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hab b hU).1 ▸ hsome)
      have := (hab b hU).2 v w hv hw j hj
      simp [extendCP, hbS, hv, hw, this]

/-- **Exactness over cell-preserving extensions, finitely**: on keys naming blobs of `S`, stability over
cell-preserving extensions is the equality of `S`'s verdict with the verdict over each of the finitely
many canonical extensions `extendCP S U β`, `β ∈ assigns U K`. -/
theorem cpStable_iff_finite (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.n) :
    CPStable S I q ↔ ∀ β ∈ assigns (unlistedCands S I) S.K,
      semanticAnswer { I with org := (extendCP S (unlistedCands S I) β).org } q =
        semanticAnswer { I with org := S.org } q := by
  rw [cpStable_iff_canonical S I q hk]
  constructor
  · intro h β _; exact h β
  · intro h α
    obtain ⟨β, hβ, hab⟩ := cover_assigns S.K α (unlistedCands S I)
    rw [verdict_agree_cp S I q hk hab]; exact h β hβ

/-! ## C4 wording: constant over assignments ⟺ equal to the verdict over `S` -/

/-- The all-unlisted assignment gives `S`'s verdict (class-blob fragment). -/
theorem verdict_none (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := (extend S (unlistedCands S I) (fun _ => none)).org } q =
      semanticAnswer { I with org := S.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congrC fun k hk' b _ => ?_
  exact holds_congr (S1 := S) (S2 := extend S (unlistedCands S I) (fun _ => none)) rfl rfl (hk k hk')
    (by simp [extend])
    (fun hb j _ => by simp [extend, hb])

/-- **C4, as "constant over assignments"**: equivalent to "equal to the verdict over `S`". -/
theorem constant_iff_eq_S (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    (∀ α β : Assign,
      semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q =
        semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q) ↔
    (∀ α : Assign,
      semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q =
        semanticAnswer { I with org := S.org } q) := by
  constructor
  · intro h α; rw [h α (fun _ => none), verdict_none S I q hk]
  · intro h α β; rw [h α, h β]

/-- **C4 restated**: listing-stable ⟺ constant over all assignments (class-blob fragment). -/
theorem stable_iff_constant (S : Spec) (I : Input) (q : Question)
    (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) :
    ListingStable S I q ↔ ∀ α β : Assign,
      semanticAnswer { I with org := (extend S (unlistedCands S I) α).org } q =
        semanticAnswer { I with org := (extend S (unlistedCands S I) β).org } q := by
  rw [constant_iff_eq_S S I q hk]; exact stable_iff_canonical S I q hk

end A002
