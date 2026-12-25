import CascadeMemory.Form.Glue.Windows.AcyclicWindows
import CascadeMemory.Histories.JointReturns.OrderedCuts

/-!
# Data on sets of places that can be joined two at a time

`LocalData P` is any kind of data given on sets of places and restricted to smaller sets, such that two pieces that
agree on the common places have a common extension.  Then finitely many pieces that agree in pairs have a common
extension as soon as their sets of places have running intersection (`LocalData.exists_extension`).

If data can be joined, so can sets of data restricted elementwise (`LocalData.sets`), and so can finitely supported
weights on data with their marginals, when the monoid of weights transports (`LocalData.weights`).  Words over a set of
letters, restricted by deleting letters, can be joined (`LocalData.words`).  Hence weights on what each observer may
have recorded come from weights on common records, whenever they agree in pairs on the letters watched by both and the
sets of letters watched have running intersection (`exists_weights_on_words`).

For sets and weights of values at places the corresponding statements are `JoinDependency.realized_canon_univ` and
`AcyclicWindows.Transports.weightsGlue`, and for sets of words `PossibleRecords.possiblePairsSuffice_iff`.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows

open Set JoinDependency AcyclicWindows Histories.JointReturns Histories.JointReturns.OrderedCuts

universe u

/-- Data on sets of places with restriction to smaller sets, in which two pieces that agree on the common places have a
common extension. -/
structure LocalData (P : Type) where
  /-- The data on a set of places. -/
  D : Set P → Type u
  /-- Restriction. -/
  res : ∀ {A B : Set P}, A ⊆ B → D B → D A
  res_res : ∀ {A B C : Set P} (h : A ⊆ B) (h' : B ⊆ C) (x : D C), res h (res h' x) = res (h.trans h') x
  res_self : ∀ {A : Set P} (x : D A), res Subset.rfl x = x
  empty : Nonempty (D ∅)
  join : ∀ {A B : Set P} (x : D A) (y : D B), res (inter_subset_left (t := B)) x = res (inter_subset_right (s := A)) y →
    ∃ z : D (A ∪ B), res subset_union_left z = x ∧ res subset_union_right z = y

namespace LocalData

variable {P : Type}

theorem exists_extension (F : LocalData.{u} P) {n : ℕ} {U : Fin n → Set P} (hU : RunningIntersection U)
    (x : ∀ i, F.D (U i))
    (hx : ∀ i j, F.res (inter_subset_left (t := U j)) (x i) = F.res (inter_subset_right (s := U i)) (x j)) :
    ∃ z : F.D (⋃ i, U i), ∀ i, F.res (subset_iUnion U i) z = x i := by
  induction n with
  | zero => exact F.empty.elim fun z => ⟨F.res (by simp) z, fun i => i.elim0⟩
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have one (i : Fin (0 + 1)) : i = 0 := Fin.ext (by omega)
      refine ⟨F.res (iUnion_subset fun i => by rw [one i]) (x 0), fun i => ?_⟩
      obtain rfl := one i
      rw [F.res_res, F.res_self]
    obtain ⟨z, hz⟩ := ih (U := fun i => U i.castSucc) (fun k hk => by
      obtain ⟨m, hm, h⟩ := hU k.castSucc hk
      exact ⟨⟨m, hm.trans k.isLt⟩, hm, fun p hp ⟨j, hj, hpj⟩ => h p hp ⟨j.castSucc, hj, hpj⟩⟩)
      (fun i => x i.castSucc) fun i j => hx _ _
    have agree : F.res (inter_subset_left (t := U (Fin.last n))) z =
        F.res (inter_subset_right (s := ⋃ i : Fin n, U i.castSucc)) (x (Fin.last n)) := by
      obtain ⟨m, hm, h⟩ := hU (Fin.last n) hn
      have hs : (⋃ i : Fin n, U i.castSucc) ∩ U (Fin.last n) ⊆ U (Fin.castSucc ⟨m, hm⟩) := fun p ⟨hp, hl⟩ => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        exact h p hl ⟨j.castSucc, j.isLt, hj⟩
      have h1 := congrArg (F.res hs) (hz ⟨m, hm⟩)
      have h2 := congrArg (F.res (subset_inter hs inter_subset_right)) (hx (Fin.castSucc ⟨m, hm⟩) (Fin.last n))
      rw [F.res_res] at h1 h2
      rw [F.res_res] at h2
      exact h1.trans h2
    obtain ⟨w, h1, h2⟩ := F.join z (x (Fin.last n)) agree
    refine ⟨F.res (iUnion_subset fun i => ?_) w, fun i => ?_⟩
    · cases i using Fin.lastCases with
      | last => exact subset_union_right
      | cast i => exact (subset_iUnion (fun i : Fin n => U i.castSucc) i).trans subset_union_left
    · rw [F.res_res]
      cases i using Fin.lastCases with
      | last => exact h2
      | cast i =>
        have := congrArg (F.res (subset_iUnion (fun i : Fin n => U i.castSucc) i)) h1
        rw [F.res_res, hz] at this
        exact this

/-- Sets of data, restricted elementwise. -/
def sets (F : LocalData.{u} P) : LocalData.{u} P where
  D A := Set (F.D A)
  res h X := F.res h '' X
  res_res h h' X := by rw [image_image]; exact image_congr fun x _ => F.res_res h h' x
  res_self X := by simp [F.res_self]
  empty := ⟨∅⟩
  join {A B} X Y h := by
    refine ⟨{z | F.res subset_union_left z ∈ X ∧ F.res subset_union_right z ∈ Y}, ?_, ?_⟩
    · refine Subset.antisymm (image_subset_iff.2 fun z hz => hz.1) fun x hx => ?_
      obtain ⟨y, hy, e⟩ := h.subset ⟨x, hx, rfl⟩
      obtain ⟨z, h1, h2⟩ := F.join x y e.symm
      exact ⟨z, ⟨h1 ▸ hx, h2 ▸ hy⟩, h1⟩
    · refine Subset.antisymm (image_subset_iff.2 fun z hz => hz.2) fun y hy => ?_
      obtain ⟨x, hx, e⟩ := h.superset ⟨y, hy, rfl⟩
      obtain ⟨z, h1, h2⟩ := F.join x y e
      exact ⟨z, ⟨h1 ▸ hx, h2 ▸ hy⟩, h2⟩

/-- Finitely supported weights on data, restricted to their marginals. -/
noncomputable def weights {M : Type} [AddCommMonoid M] [Subsingleton (AddUnits M)] (F : LocalData.{0} P)
    (h : Transports M) : LocalData.{0} P where
  D A := F.D A →₀ M
  res hAB w := w.mapDomain (F.res hAB)
  res_res h h' w := by rw [← Finsupp.mapDomain_comp]; exact Finsupp.mapDomain_congr fun x _ => F.res_res h h' x
  res_self w := (Finsupp.mapDomain_congr fun x _ => F.res_self x).trans Finsupp.mapDomain_id
  empty := ⟨0⟩
  join {A B} u v e := by
    classical
    obtain ⟨T, h1, h2, hT⟩ := h.exists_coupling _ _ u v e
    rcases T.support.eq_empty_or_nonempty with h0 | ⟨r₀, hr₀⟩
    · obtain rfl := Finsupp.support_eq_empty.1 h0
      exact ⟨0, by simpa using h1, by simpa using h2⟩
    have J (r : F.D A × F.D B) : ∃ z : F.D (A ∪ B), r ∈ T.support →
        F.res subset_union_left z = r.1 ∧ F.res subset_union_right z = r.2 := by
      by_cases hr : r ∈ T.support
      · exact (F.join r.1 r.2 (hT r hr)).imp fun _ h _ => h
      · exact (F.join r₀.1 r₀.2 (hT r₀ hr₀)).imp fun _ _ h => (hr h).elim
    choose f hf using J
    refine ⟨T.mapDomain f, ?_, ?_⟩
    · rw [← Finsupp.mapDomain_comp]
      exact (Finsupp.mapDomain_congr fun r hr => (hf r hr).1).trans h1
    · rw [← Finsupp.mapDomain_comp]
      exact (Finsupp.mapDomain_congr fun r hr => (hf r hr).2).trans h2

end LocalData

/-- Keep the letters in `A`. -/
noncomputable def keep {L : Type} (A : Set L) (w : List L) : List L := @proj L (· ∈ A) (Classical.decPred _) w

private theorem mem_keep {L : Type} {A : Set L} {w : List L} {x : L} (h : x ∈ keep A w) : x ∈ A :=
  ((@OrderedCuts.mem_proj L (· ∈ A) (Classical.decPred _) _ _).1 h).2

private theorem keep_congr {L : Type} {A B : Set L} {w : List L} (h : ∀ x ∈ w, x ∈ A ↔ x ∈ B) : keep A w = keep B w :=
  @OrderedCuts.proj_congr L _ _ (Classical.decPred _) (Classical.decPred _) _ h

private theorem keep_keep {L : Type} {A B : Set L} (h : A ⊆ B) (w : List L) : keep A (keep B w) = keep A w :=
  @OrderedCuts.proj_proj_of_imp L _ _ (Classical.decPred _) (Classical.decPred _) _ fun _ _ hx => h hx

/-- Words over a set of letters, restricted by deleting letters. -/
noncomputable def LocalData.words (L : Type) : LocalData.{0} L where
  D A := {w : List L // ∀ x ∈ w, x ∈ A}
  res {A _} _ w := ⟨keep A w.1, fun _ => mem_keep⟩
  res_res h _ w := Subtype.ext (keep_keep h _)
  res_self w := Subtype.ext (@proj_of_all _ _ (Classical.decPred _) _ w.2)
  empty := ⟨⟨[], by simp⟩⟩
  join {A B} u v h := by
    have hu : keep B u.1 = keep (A ∩ B) u.1 := keep_congr fun x hx => ⟨fun h => ⟨u.2 x hx, h⟩, And.right⟩
    have hv : keep A v.1 = keep (A ∩ B) v.1 := keep_congr fun x hx => ⟨fun h => ⟨h, v.2 x hx⟩, And.left⟩
    have h' : keep (A ∩ B) u.1 = keep (A ∩ B) v.1 := congrArg Subtype.val h
    obtain ⟨w, h1, h2⟩ :=
      (@exists_merge_iff L (· ∈ A) (· ∈ B) (Classical.decPred _) (Classical.decPred _) u.1 v.1 u.2 v.2).2
      (hu.trans (h'.trans hv.symm))
    exact ⟨⟨keep (A ∪ B) w, fun _ => mem_keep⟩, Subtype.ext ((keep_keep subset_union_left w).trans h1),
      Subtype.ext ((keep_keep subset_union_right w).trans h2)⟩

theorem exists_weights_on_words {L M : Type} [AddCommMonoid M] [Subsingleton (AddUnits M)] (h : Transports M) {n : ℕ}
    {U : Fin n → Set L} (hU : RunningIntersection U) (w : ∀ i, {u : List L // ∀ x ∈ u, x ∈ U i} →₀ M)
    (hw : ∀ i j, (w i).mapDomain ((LocalData.words L).res (inter_subset_left (t := U j))) =
      (w j).mapDomain ((LocalData.words L).res (inter_subset_right (s := U i)))) :
    ∃ W : {u : List L // ∀ x ∈ u, x ∈ ⋃ i, U i} →₀ M,
      ∀ i, W.mapDomain ((LocalData.words L).res (subset_iUnion U i)) = w i :=
  ((LocalData.words L).weights h).exists_extension hU w hw

end Cascade.Form.Glue.Windows
